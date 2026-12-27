import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 125356540198966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575585) (lf 981883682330198068) (lf 12953575585) (lf 12953575585)) (node (lf 6510223393) (lf 7969786154746709934100) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 17046683734) (lf 95119232770189) (lf 95119232770189)) (node (lf 927851487757353094) (lf 9150593972437638709312) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16644866248) (lf 6493992588950267789338) (lf 16644866248) (lf 16644866248))) (node (node (lf 12013723795) (lf 102263909990440) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 1008892085954936860) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 114362968211596) (lf 1117015860944175200) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147479) (lf 7969759141945038684196) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 136352328261812) (lf 1117021358502264872) (lf 136352328261812) (lf 136352328261812)) (node (lf 118761551708356) (lf 8781478918390379118604) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211543) (lf 7674737340853250474026) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 136351925076026) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15235326147) (lf 900819986804178998) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 9060024331) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 15435956326) (lf 7449468967) (lf 7449468967)) (node (lf 12101460473106039095364) (lf 9150593976835685220424) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929895) (lf 7674674281662374150170) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954862087519248530) (lf 1116987274916986924) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638441930775) (lf 1144008871808172072) (lf 34638441930775) (lf 34638441930775)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (node (lf 136905708208312) (lf 8781505953182282924068) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 53330676293661) (lf 13422362664) (lf 53330676293661) (lf 53330676293661)) (node (lf 1532061) (lf 7084387488397454164012) (lf 1532061) (lf 1532061)) (node (lf 66526963769431) (lf 6051225691885624573972) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 8781623053369664536624) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 3825541157) (lf 119860189937736) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 864793390553235514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 12886040640) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 85769423487004) (lf 62126769446957) (lf 62126769446957)) (node (lf 58829979623499) (lf 1008922872280514644) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485263) (lf 6789149504627947126816) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 50031738740763) (lf 112159515082828) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669463) (lf 102262098051112) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 7231817308207136849932) (lf 114912724066449) (lf 114912724066449)) (node (lf 794689) (lf 7674638259462424887334) (lf 794689) (lf 794689))) (node (node (lf 1008911880453079184) (lf 109962706092076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96111964126363120197550110) (lf 9371900847131911159852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123159866671304) (lf 7231844334202947633172) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195179) (lf 8781532989073698357310) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989886728896516) (lf 3506533) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 8633859947400709554314) (lf 14227783764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377182341) (lf 1035930176393625658) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 7305793441184017317910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 15436177510) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 9371783744745506291740) (lf 3691421747) (lf 3691421747)) (node (lf 44535388921925) (lf 123152819290198) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7969876233336327274528) (lf 974931) (lf 974931))) (node (node (lf 1279039888305635348) (lf 123154631360608) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 31339772813353) (lf 954875276826345512) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295916739) (lf 7969732107153134878732) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (node (lf 140200551833775) (lf 7527109350565335220276) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101288655) (lf 7010510426915794632724) (lf 15101288655) (lf 15101288655)) (lf 3506485)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 136351656640566) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953526449) (lf 9150593965840568942644) (lf 12953526449) (lf 12953526449)) (node (lf 123709622460577) (lf 7674674278363839266836) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 14630649946) (lf 11879686285) (lf 11879686285)) (node (lf 1035941177349128326) (lf 1144019866925006912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 6272640667264605274138) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7748434236364146507923) (lf 9060401192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 1116978477548830748) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7449747535) (lf 9150639028225121796196) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 7305703376888051138596) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 7084360466799689891884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 118761551593620) (lf 7305793435686459179020) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326231) (lf 7674674293757002055728) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 954863184077553718) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 8781623037976501747732) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 1105960) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (node (lf 119311039013063) (lf 9150639012831959007304) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856897103) (lf 7305793443383040573466) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 47830836371475) (lf 98965375549492) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 918833285130780712) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750395977) (lf 7674512144379207122956) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783935) (lf 7674737337554715590692) (lf 17114783935) (lf 17114783935))) (node (node (lf 10625756967207516225552) (lf 14630469672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1482925) (lf 8043645201829859950636) (lf 1482925) (lf 1482925)) (node (lf 66526426865737) (lf 6789095454835348815892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309861) (lf 7305793459875714990136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 25841543503907) (lf 128656283091016) (lf 25841543503907) (lf 25841543503907)) (node (lf 125907571876035) (lf 9150485882748046737466) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238163494748198) (lf 6789149499130388987926) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 139277) (lf 13691347020) (lf 139277) (lf 139277)) (node (lf 91882494582086001678942224) (lf 8412490002516081475612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 99740291233317385788735498) (lf 9371972926716181774420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144045712696983758) (lf 7305676353091263610912) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 120407060603027) (lf 1008922874092453972) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 105558888153128) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 6051252709085342334988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227907) (lf 7305739406784581795878) (lf 3227907) (lf 3227907))) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 8412724198492798189612) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1117015867454554312) (lf 8781370836397368541204) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 7969930293024530235454) (lf 3375405) (lf 3375405)))) (node (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 900825486107148352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 7969930271034297679894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 936845490254913676) (lf 16644104312) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550840499) (lf 9371846795140289593372) (lf 12550840499) (lf 12550840499)) (node (lf 1495239061920104516) (lf 126451354222678) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 7969930276531855818784) (lf 679987) (lf 679987))) (node (node (lf 88521223397517) (lf 1144040757645852683) (lf 88521223397517) (lf 88521223397517)) (node (lf 66524279136297) (lf 1053958868151468072) (lf 66524279136297) (lf 66524279136297)) (node (lf 981901281160872082) (lf 6789167508031340363788) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588751548574) (lf 9150422829054728552500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114603679) (lf 6494019607249497178132) (lf 17114603679) (lf 17114603679)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 112162668904506) (lf 56628003282983) (lf 56628003282983)) (node (lf 869299194036617376) (lf 1144013269855240244) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 8781505944386189901844) (lf 7181475939) (lf 7181475939))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 4899528773) (lf 954873079682203720) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 7969741122048971030554) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182981046450943836164) (lf 126453166161960) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 864785690750451752) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448523) (lf 5534689831825006821388) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 7010591500505180471332) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319071) (lf 10469900316) (lf 1319071) (lf 1319071)) (node (lf 12550758555) (lf 8264952087519248678956) (lf 12550758555) (lf 12550758555)) (node (lf 12618104419557713788998) (lf 7969930265536739541004) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277083) (lf 8781505959779352690736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336097181763) (lf 1008906379606097974) (lf 42336097181763) (lf 42336097181763)) (node (lf 1603336999258325028) (lf 6272586621870053474326) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 11543863340) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (node (lf 14027399365) (lf 954875278705459276) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332567834702) (lf 7969885237237047148570) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1252047979033116695) (lf 1053944576715079738) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 93696104703966975552176150) (lf 98963563118632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 101553310987325458780586000) (lf 6272568601973985820684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040497) (lf 6789167522324991524902) (lf 1040497) (lf 1040497))) (node (node (lf 106113677893777) (lf 15704342568) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457864) (lf 7674539170375017906196) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260711) (lf 7674737348549831868472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117111747322053) (lf 954865381355978810) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007335) (lf 7453250300183650320406) (lf 15504007335) (lf 15504007335))) (node (node (lf 270353) (lf 1138774) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 7822230220953321111580) (lf 106114751766673) (lf 106114751766673)) (node (lf 129206375243971) (lf 9371999948313946046548) (lf 129206375243971) (lf 129206375243971)) (node (lf 1144045712428351662) (lf 7231952427191074488352) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 8043618172539944263818) (lf 9060614230) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7010591510958326464662) (lf 105560632983592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229187940496) (lf 7010483400919983849484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 8781478932684030279718) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372703) (lf 8634103141776224976940) (lf 106115691372703) (lf 106115691372703)) (node (lf 190221619183642) (lf 6789140490831622602772) (lf 190221619183642) (lf 190221619183642)) (node (lf 3178801) (lf 7969885260326791331908) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 47833655337027) (lf 954868681635692608) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504023753) (lf 6789122479731647971354) (lf 15504023753) (lf 15504023753))) (node (node (lf 3422724115) (lf 85771235803164) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 8634031075386093895708) (lf 12282388643) (lf 12282388643)) (node (lf 114912724082885) (lf 1026940569324912730) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7010510435711887654948) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 1144050654123114616) (lf 10537361549) (lf 10537361549)) (node (lf 66524816023593) (lf 123151745466408) (lf 66524816023593) (lf 66524816023593)) (node (lf 1531272257522516036) (lf 7305703363693911605260) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260687) (lf 7305739408983605051434) (lf 3260687) (lf 3260687))) (node (node (lf 55528357404677) (lf 102266795671606) (lf 55528357404677) (lf 55528357404677)) (node (lf 1581121) (lf 8412580087702768582708) (lf 1581121) (lf 1581121)) (node (lf 123159933730974) (lf 7674611227969055965204) (lf 123159933730974) (lf 123159933730974)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 10846928735012546469922) (lf 123157785346106) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 7969876226739257507860) (lf 15772459235) (lf 15772459235))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (node (lf 48933703852101) (lf 1117002666804428872) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857655943338) (lf 7305703371390492999706) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283283) (lf 864785695515344940) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 1008900880973791272) (lf 12148056213) (lf 12148056213)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264353848) (lf 7969822192339821985828) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12819095703) (lf 12080021544) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 6863008545114027376684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287348821) (lf 6051207677487115059220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 7674737344151785357360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3473749) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 139650862661696) (lf 31339370061863) (lf 31339370061863)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 7010483406417541988374) (lf 15369789605) (lf 15369789605))) (node (node (lf 1302663) (lf 12214951990) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 954848888546983964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 1008918474234003532) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 6493992592248802672672) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091751) (lf 100063074762792) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 6125012663782550487052) (lf 114912858317001) (lf 114912858317001)) (node (lf 991329) (lf 6789194543922755797030) (lf 991329) (lf 991329))) (node (node (lf 864779649745649808) (lf 98967589650476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 69823350956087) (lf 954857684774584364) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 6125039689778361270292) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408169) (lf 7969903268128231079992) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 126457528238156) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 1026922976333447226) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 7674674279463350894614) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436088337) (lf 15033524320) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8264961085922410414108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8634058124478226456714) (lf 119854284357718) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 7305766425083811184672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 119856096477274) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 1035937872303685672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107619411) (lf 7969714092754625363980) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 819754093999734836) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698569883) (lf 7969732111551181389844) (lf 14698569883) (lf 14698569883)) (node (lf 3375413) (lf 7969930297422576746566) (lf 3375413) (lf 3375413)))) (node (node (node (lf 24740957888517) (lf 3285391) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390292645) (lf 15435874390) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736546106405347394) (lf 105560633163840) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16644882660) (lf 7674566195271317061658) (lf 16644882660) (lf 16644882660))) (node (node (lf 10403094675) (lf 98965106622504) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 85769423863836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114362968260804) (lf 1035951067114553440) (lf 114362968260804) (lf 114362968260804)) (node (lf 135255098540210) (lf 6494019616045590200356) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312397) (lf 100066027552796) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184565) (lf 1053965465221333032) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311307530437) (lf 7305739392490930634764) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 7969849217236121141290) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436579) (lf 116560447045686) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592289) (lf 918833287546896436) (lf 4362592289) (lf 4362592289)) (node (lf 139652608147614) (lf 7010555462912068419604) (lf 139652608147614) (lf 139652608147614)) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 9150566944242804670516) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272273) (lf 8781442893991406600212) (lf 15101272273) (lf 15101272273))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234445) (lf 123159932829786) (lf 11611234445) (lf 11611234445)) (node (lf 8486430125394151096454) (lf 9371954901322555981888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 6789140494130157486106) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 105562176487464) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1026906484464451612) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1695823) (lf 1144037459111051360) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 6789194542823244169252) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 139646433361960) (lf 1531963) (lf 1531963)) (node (lf 118761551708308) (lf 7231979437793722482700) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227927) (lf 7010591507102250238000) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 900819988549009462) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7969903248337021779988) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 112159246352395) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (node (lf 114912455614661) (lf 8634112164368642523208) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 7969822186842263846938) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087049461892) (lf 1026919680415924276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 819754091852234792) (lf 31339772698647) (lf 31339772698647)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095)) (node (lf 2089087) (lf 7305793448880598712356) (lf 2089087) (lf 2089087))) (node (node (lf 10625612834976808796176) (lf 13690830888) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581237) (lf 7822257251347178405932) (lf 1581237) (lf 1581237)) (node (lf 66526426882121) (lf 6125012668180596998164) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293473) (lf 7305766438277950718008) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 4630618117) (lf 4630618117)) (node (lf 3825606697) (lf 123158724870216) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 7822320309438543102010) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808365639) (lf 7305649325995941199894) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 6641602571436743295004) (lf 62126769446953) (lf 62126769446953)) (node (lf 99739700883462732043010058) (lf 9150593983432754987092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485231) (lf 7305658338692754096160) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 1144016568389681192) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 7305604284502109274124) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 7969786164642314584102) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453062800) (lf 116559775957036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96114251527134608856891422) (lf 1008900880974135340) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 136354476007636) (lf 7305631310497920057364) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 7674737351848366751806) (lf 3244331) (lf 3244331)))) (node (node (node (lf 145140367032324) (lf 3539301) (lf 145140367032324) (lf 145140367032324)) (node (lf 8633913991695816810634) (lf 119860995244116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8412670172896167502018) (lf 1144016568390123578) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 7969876227838769135638) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 15704612970) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8043645193033766928412) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921869) (lf 1117015860944044118) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 7453376406470775062560) (lf 974899) (lf 974899))) (node (node (lf 1279038238836817932) (lf 1117015862219309152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524279136309) (lf 116554004594728) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295916691) (lf 6789149493632830849036) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7969930279830390702118) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833759) (lf 8043618184630142189620) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603739) (lf 7305658332095684329492) (lf 17114603739) (lf 17114603739)) (lf 3522869)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 1026919678603984948) (lf 12953526433) (lf 12953526433)) (node (lf 123709555343520) (lf 7969822183543728963604) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185293) (lf 136354072559706) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 9372062987713613070400) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 6789149501329412243482) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220629) (lf 123154362794024) (lf 1220629) (lf 1220629)) (node (lf 12416622771) (lf 1144000075715706908) (lf 12416622771) (lf 12416622771)) (node (lf 5302214727) (lf 1144039658134306916) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7453277329477995986980) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829787) (lf 125354795368476) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 7527082324569524437036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106488855) (lf 7674737324360576057356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 7969822198936891752496) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 12885606464) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15235375299) (lf 1053942375477067830) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 327691) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (node (lf 14027399367) (lf 9371999941716876279880) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 7969876230037792391194) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47832447049751) (lf 981884783653765174) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161703) (lf 98961818288168) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843418185) (lf 7969660049559096819724) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718399) (lf 7969885242734605287460) (lf 17114718399) (lf 17114718399))) (node (node (lf 10625756967207516209168) (lf 15033172008) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1482909) (lf 8412580083304722071596) (lf 1482909) (lf 1482909)) (node (lf 66526963769417) (lf 7010456383720266088468) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 7453367412465659838520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 13422690376) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111747289283) (lf 9371846811632964010042) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012120989734) (lf 7305658333195195957270) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 2214731789) (lf 14228185172) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 8633850931400998748188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 113813212455107) (lf 8634112170965712289876) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144045712696983726) (lf 6789194540624220913696) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 120409073868947) (lf 116557561593940) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322663) (lf 981890277923356712) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 6125039685380314759180) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3252619) (lf 7453313359374526644262) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 8486511174787770613804) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 6125057704176870785044) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 8781623061066245931070) (lf 3440941) (lf 3440941)))) (node (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 128657088397396) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 9371846814931498893376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 6051252716781923729434) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 7822338307344378200092) (lf 12148170915) (lf 12148170915)) (node (lf 1495239061920104460) (lf 128650377510998) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 6272640672762163413028) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805813403) (lf 128652189499498) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 116555749425192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 7010528436916257636364) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7969786166841337839658) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 12080513076) (lf 55528357437477) (lf 55528357437477)) (node (lf 9371810785588751483038) (lf 9371783757939645825076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114554575) (lf 6789167512429386874900) (lf 17114554575) (lf 17114554575)) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3408201) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 116560715481146) (lf 56628540153895) (lf 56628540153895)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7305793440084505690132) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (node (lf 48933703852103) (lf 1008916274136924232) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 6789167515727921758234) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981059645083369476) (lf 128652189450280) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622757) (lf 900814488306286632) (lf 12416622757) (lf 12416622757)) (node (lf 14027448519) (lf 5682263784414951669772) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 7231952429390097743908) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 810742498443296812) (lf 105015911276715) (lf 105015911276715)) (node (lf 12617969311018801217558) (lf 8781623033578455236620) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3293467) (lf 7305793455477668479024) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 126456722931776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734143692867) (lf 9150593966940080570422) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 7010456384819777716246) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302667) (lf 12080701492) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 774704900767809564) (lf 12819226791) (lf 12819226791)) (node (lf 14564270277) (lf 1008918473160179788) (lf 14564270277) (lf 14564270277)) (node (lf 110620845065368920025317422) (lf 8781541976481743814682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777044239291965458) (lf 102263910432826) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015777091763) (lf 1144013269854748712) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901283135817486237712) (lf 7305586270103599759372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040481) (lf 7010528451209908797478) (lf 1040481) (lf 1040481))) (node (node (lf 123705863938193) (lf 917544) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356244535) (lf 7822320301741961707564) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987498056) (lf 7969687075554907602964) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3309863) (lf 7969885253729721565240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696851353733) (lf 3490139) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90068884532267569981440010) (lf 13690912844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125907840344261) (lf 8412670162993851039802) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 7305703369191469744150) (lf 16577847527) (lf 16577847527))) (node (node (lf 401425) (lf 14630838362) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 8412526031313100505116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 129207314784459) (lf 1117009263874408532) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372022478413690945710) (lf 7305739403486046912544) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8043618171440365453450) (lf 9329049686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1144019866924613672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 7231844329804901122060) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7305766428382346068006) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117047) (lf 1026915280557473836) (lf 140200686117047) (lf 140200686117047)) (node (lf 190221619118106) (lf 7305649324896429572116) (lf 190221619118106) (lf 190221619118106)) (node (lf 3244337) (lf 7969930296323065118788) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1400971) (lf 3506539) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 14630469718) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 47834058006599) (lf 9371900858127027437632) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711999689) (lf 7010483408616565243930) (lf 16711999689) (lf 16711999689))) (node (node (lf 5570207763) (lf 85771236016156) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 954848890426392604) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 8634103170363527299168) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 10469310492) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288719541) (lf 139646433148968) (lf 106115288719541) (lf 106115288719541)) (node (lf 1531272257522515988) (lf 7969786150348663422988) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 7674674290458467172394) (lf 3293455) (lf 3293455))) (node (node (lf 88255274378863047984037892) (lf 105565330604086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356228145) (lf 900818887292551220) (lf 35738356228145) (lf 35738356228145)) (node (lf 139653010899102) (lf 7969759133148945661972) (lf 139653010899102) (lf 139653010899102)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 125356808634426) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13356277955) (lf 8043645207327418089526) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7453376399873705295892) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 15301738596) (lf 4228243499) (lf 4228243499)) (node (lf 5436416069) (lf 1144024264971305032) (lf 5436416069) (lf 5436416069)) (node (lf 129207784521898) (lf 7969786158045244817434) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117110136283269) (lf 1035922479140667403) (lf 117110136283269) (lf 117110136283269)) (node (lf 828761849185206420) (lf 1053936877918584872) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1695947) (lf 6272559594774731063308) (lf 1695947) (lf 1695947)) (node (lf 16712130777) (lf 8781478931584518651940) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302679) (lf 12214255656) (lf 1302679) (lf 1302679)) (node (lf 1581243) (lf 7084369473998944649260) (lf 1581243) (lf 1581243)) (node (lf 48934106603593) (lf 7305586274501646270484) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 7969885249331675054128) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3490133) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 112163608428616) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 7822284280641524072506) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 7305631311597431685142) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1008892084880736284) (lf 1450033) (lf 1450033)) (node (lf 50033081294923) (lf 1026932872743518284) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773485287) (lf 7305649331493499338784) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 819742003734659206) (lf 981894678989979720) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 864793387331960872) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (node (lf 991297) (lf 7231916401692590342182) (lf 991297) (lf 991297))) (node (node (lf 1008894837821505680) (lf 100067101294636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638576148527) (lf 8412670155297269645356) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 6272613642368306118676) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457321) (lf 7969930289725995352120) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4899282961) (lf 3375461) (lf 4899282961) (lf 4899282961)) (node (lf 129205167055019) (lf 13691125836) (lf 129205167055019) (lf 129205167055019)) (node (lf 125907571875973) (lf 102262098280506) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 7969822184643240591382) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 819740901605031964) (lf 105564995960976) (lf 105564995960976)) (node (lf 8634058123378647646346) (lf 1144034160575987798) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7583965233) (lf 7969849211738563002400) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236557) (lf 1117012563684425818) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 1053952271081603112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151171) (lf 6125057699778824273932) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 8264961099116549947444) (lf 105015911309471) (lf 105015911309471)) (node (lf 14698504347) (lf 8781388850795878055956) (lf 14698504347) (lf 14698504347)) (node (lf 3391797) (lf 8781587036667273412678) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686315) (lf 15704342614) (lf 11879686315) (lf 11879686315)) (node (lf 12027736550504451858498) (lf 1144019866924793920) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15436906696) (lf 7969714100451206758426) (lf 15436906696) (lf 15436906696))) (node (node (lf 12013707411) (lf 98965375057960) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8412724189696705167388) (lf 1482805) (lf 1482805)) (node (lf 936861435992506508) (lf 9371981940512506298464) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 6789167521225479897124) (lf 2023543) (lf 2023543))) (node (node (lf 720662262378037388) (lf 102265050841116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565532897460) (lf 1144039658134208552) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311307530389) (lf 7453313345080875483148) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227925) (lf 8781505956480817807402) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565637) (lf 12214517814) (lf 125905692565637) (lf 125905692565637)) (node (lf 35737953509409) (lf 954862084565925940) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843297) (lf 7305703368091958116372) (lf 1843297) (lf 1843297)) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 128655075131446) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691389089) (lf 8412724202890844700724) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101272225) (lf 7231952420594004721684) (lf 15101272225) (lf 15101272225))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (node (lf 1035937878814244998) (lf 1053947873438023744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 7305649328194964455450) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 109960223064104) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 9371972895929856196636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7010555471708161441828) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 10469687324) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 6715425585324827770924) (lf 34638576050203) (lf 34638576050203)) (node (lf 972894631594852500) (lf 7305766414088694906892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277079) (lf 7231952435987167510576) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 109964048269376) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 9371846809433940754486) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 7969930269934786052116) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 10470088732) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (node (lf 119310502125765) (lf 1035937872975020104) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929871) (lf 7305766421785276301338) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957683957892) (lf 1035926877187244043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 837768490630152232) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (node (lf 17114783983) (lf 7674728330355460833316) (lf 17114783983) (lf 17114783983))) (node (node (lf 10625756950164884652048) (lf 14227767336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581229) (lf 8412553061706957799468) (lf 1581229) (lf 1581229)) (node (lf 53332287332425) (lf 6272586620770541846548) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 7969849224932702535736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3227993) (lf 4630683653) (lf 4630683653)) (node (lf 10920724719606218145828) (lf 125357748158536) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 112713432342723) (lf 900822185827434554) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 7822194192156302082076) (lf 62125695639569) (lf 62125695639569)) (node (lf 99740291179273090748661770) (lf 9371954912317672259668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 7674593220167616217120) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85232590831888008332066826) (lf 1144026464867303500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 900825483422728232) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 7674539165976971395084) (lf 123709085524113) (lf 123709085524113)) (node (lf 3187075) (lf 7010591501604692099110) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 11543429164) (lf 1335331) (lf 1335331)) (node (lf 96114251527134608856825886) (lf 94565516886060) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136354006204616) (lf 7674566191972782178324) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 7969885257028256448574) (lf 3260715) (lf 3260715)))) (node (node (node (lf 145140367032336) (lf 3359079) (lf 145140367032336) (lf 145140367032336)) (node (lf 8633913990596238000266) (lf 123159530176596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 7674737329858134196246) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 1106032) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9150449837458353291292) (lf 3959873587) (lf 3959873587)) (node (lf 42336231399437) (lf 125351842578518) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7674737335355692335136) (lf 811091) (lf 811091))) (node (node (lf 1279039888305586188) (lf 1117018061242564708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953558569) (lf 981901273039798312) (lf 35737953558569) (lf 35737953558569)) (node (lf 14698569923) (lf 7305658327697637818380) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 8781623047872106397734) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 7084410014100092207262) (lf 8633913994989921583156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101288607) (lf 7674593213570546450452) (lf 15101288607) (lf 15101288607)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 105565599039546) (lf 30239321546787) (lf 30239321546787)) (node (lf 12953460897) (lf 9371972909123995729972) (lf 12953460897) (lf 12953460897)) (node (lf 1859683) (lf 7674701299961603538964) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 139652607492186) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535120453701) (lf 9150503904843137646664) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7231871359099246788634) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 125353386082344) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 819749693805658152) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449731147) (lf 1144040757645934694) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7674638258362913259556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 12819325099) (lf 810742496698466348) (lf 12819325099) (lf 12819325099)) (node (lf 47834326425623) (lf 7969885229540465754124) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 8781478938181588418608) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 119859653066816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8338874188302428700867) (lf 100063075024950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 6051225692985136201750) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1302673) (lf 1138728) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 16643981424) (lf 11745452199) (lf 11745452199)) (node (lf 14564270279) (lf 1144024264971518024) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324327) (lf 7453376403172240179226) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1252030385236402194) (lf 100064887177270) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 93696104730989123407855654) (lf 981883680853491752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 8781316788803793485836) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204243271870) (lf 7969930278730879074340) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123705863954589) (lf 15301640232) (lf 123705863954589) (lf 123705863954589)) (node (lf 1417373) (lf 8633941012189639344172) (lf 1417373) (lf 1417373)) (node (lf 103972048137830297584173128) (lf 7231817312605183361044) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211559) (lf 7674728341350577111096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840311491) (lf 7822338323837052616762) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 7969741119849947774998) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 774704905331245084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 129206509478091) (lf 1035944470044786772) (lf 129206509478091) (lf 129206509478091)) (node (lf 1076488969238724782) (lf 7305703374689027883040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6862900449933387776138) (lf 1117009265149542484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 1026926274868150312) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008921229322190992) (lf 6272613637970259607564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 7674674288259443916838) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 11543642156) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117051) (lf 8634085127377715462188) (lf 140200686117051) (lf 140200686117051)) (node (lf 50033349713947) (lf 6272631656766815633428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 7453376426261984362564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 14227996756) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172896167501956) (lf 954868679890862144) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 6125039693076896153626) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 954848888681562140) (lf 12148170899) (lf 12148170899)) (node (lf 1495237412451287052) (lf 139646433362006) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 6494001601647080685604) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 1117021359777448042) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524816023605) (lf 1144030862041055272) (lf 66524816023605) (lf 66524816023605)) (node (lf 48933972369429) (lf 7453250294686092181516) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 7010591503803715354666) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 136351522422836) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588483047582) (lf 8043645206227906461748) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114554527) (lf 7305676346494193844244) (lf 17114554527) (lf 17114554527)) (lf 3440955)))) (node (node (node (node (lf 9518817198302440800260) (lf 3424585) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 30239724199971) (lf 12482953274) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 7379535399074901999670) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 7453367392674450538516) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 15033303136) (lf 4228259887) (lf 4228259887)) (node (lf 5436416071) (lf 1035937872303800392) (lf 5436416071) (lf 5436416071)) (node (lf 130857656139978) (lf 7305676349792728727578) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10182981059645553156100) (lf 9060614184) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416622741) (lf 954857684640038952) (lf 12416622741) (lf 12416622741)) (node (lf 1712335) (lf 5903624713299868942348) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 7305739405685070168100) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 139648446742556) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 9150395803058917769260) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104419557713788950) (lf 5682272796012252938260) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3375389) (lf 7674728336952530599984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 12885819456) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9150639002936354357302) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848296484) (lf 7305604289999667413014) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433739) (lf 12080734260) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 810733698323644444) (lf 16040452263) (lf 16040452263)) (node (lf 14564335817) (lf 112157702930508) (lf 14564335817) (lf 14564335817)) (node (lf 110621361578709332567638062) (lf 7969930273233320935450) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 819742003734659206) (lf 900825483422728203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1026920777309929512) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461298454544) (lf 7969669056758351577100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1040449) (lf 7453250308979743342630) (lf 1040449) (lf 1040449))) (node (node (lf 123708011454621) (lf 16643981352) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244511) (lf 900814489246040108) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449987481672) (lf 8781343814799604269076) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326247) (lf 8781541992974418231352) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 123158993305676) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713432342661) (lf 954865383100809274) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 7969786155846221561878) (lf 16040911047) (lf 16040911047))) (node (node (lf 663569) (lf 14630871130) (lf 663569) (lf 663569)) (node (lf 105564995961004) (lf 810733702350274588) (lf 105564995961004) (lf 105564995961004)) (node (lf 8043708269824413548682) (lf 1144030862041284692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211025) (lf 7674674284960909033504) (lf 7584211025) (lf 7584211025))) (node (node (lf 8043618172539877081226) (lf 136348770959446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 954873077803057192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 7305631306099873546252) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 7969849215037097885734) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117039) (lf 1053936878321745964) (lf 140200686117039) (lf 140200686117039)) (node (lf 1558295504352788506) (lf 7453223277486374420500) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 8781623064364780814404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 15033172054) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 56630687899719) (lf 981890277923536960) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711983305) (lf 7231844337501482516506) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 981870486714236956) (lf 12550824099) (lf 12550824099)) (node (lf 112713566560397) (lf 1026943867859796064) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7453232293481722200100) (lf 1859763) (lf 1859763))) (node (node (lf 10805813397) (lf 94568469331996) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 1026943867054456872) (lf 136901614297269) (lf 136901614297269)) (node (lf 1531270608053633044) (lf 7010591487311040937996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 8781478934883053535274) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414891845003001860) (lf 109963377180726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356228129) (lf 900818889037381684) (lf 35738356228129) (lf 35738356228129)) (node (lf 1144037465285836958) (lf 8781415872393642328084) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764834) (lf 126456320278586) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13624713411) (lf 8265006136212335362102) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 7674737328758622568468) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 5973286981) (lf 981894677446475848) (lf 5973286981) (lf 5973286981)) (node (lf 1071985919098699946) (lf 7305739400187512029210) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 810733704834072708) (lf 94567060602924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 94565516541992) (lf 1499191) (lf 1499191)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (node (lf 16712130745) (lf 7305766427282834440228) (lf 16712130745) (lf 16712130745))) (node (node (lf 1564831) (lf 12482723880) (lf 1564831) (lf 1564831)) (node (lf 1532085) (lf 819749697698054188) (lf 1532085) (lf 1532085)) (node (lf 66526426882133) (lf 7674521155976508391444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 8781541988576371720240) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3539285) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 116561655005256) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904130) (lf 8043645209526441345082) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 6125057705276382412822) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695879) (lf 12483387450) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 1026906483658653724) (lf 35737416605737) (lf 35737416605737)) (node (lf 58829174317131) (lf 1008922871206690900) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411994831) (lf 7969732118148251156512) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 109960223391816) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 954865381221548072) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573321) (lf 6789095450437302304780) (lf 123709085573321) (lf 123709085573321)) (node (lf 925793) (lf 7305703377987562766374) (lf 925793) (lf 925793))) (node (node (lf 1008911880453079196) (lf 102266124582956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 34638576148511) (lf 8634031084182186917932) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904298930377) (lf 6789122476433113088020) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522857) (lf 7305793463174249873470) (lf 3522857) (lf 3522857)))) (node (node (node (lf 145138219352068) (lf 3391845) (lf 145138219352068) (lf 145138219352068)) (node (lf 129205167022243) (lf 136353133035596) (lf 129205167022243) (lf 129205167022243)) (node (lf 125908377247941) (lf 1008908578629353530) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 7305766419586253045782) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715085) (lf 15301959780) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 8412553052910864777244) (lf 105564995944592) (lf 105564995944592)) (node (lf 8634058124478159274122) (lf 1026943867054456918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 7305793446681575456800) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15944730714125) (lf 1144034161448697946) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 109958679560232) (lf 1515577) (lf 1515577)) (node (lf 5839151123) (lf 7231862344203410636812) (lf 5839151123) (lf 5839151123)) (node (lf 3326217) (lf 7453376409769309945894) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (node (lf 140200551866551) (lf 819754095744565300) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410684874907) (lf 6494001592850987663380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 8781623065464292442182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 917590) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736550504854519879) (lf 8634085138372831739968) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136354878750920) (lf 6125057707475405668378) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 14161191059) (lf 100064618266664) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 8486511165991677591580) (lf 31339638579237) (lf 31339638579237)) (node (lf 114362968260748) (lf 1053965465624068192) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523817079) (lf 7010528450110397169700) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 136351858475188) (lf 126451354222632) (lf 136351858475188) (lf 136351858475188)) (node (lf 117112149942421) (lf 7674674273965792755724) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326229) (lf 7305793452179133595690) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436549) (lf 119858981978166) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 98963563397172) (lf 12953575609) (lf 12953575609)) (node (lf 53332287299617) (lf 7453277320681902964756) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 12214730806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 1008905280094470196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 7305739396888977145876) (lf 15101206689) (lf 15101206689))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035941177416278150) (lf 1116998268758130752) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630363545429098570) (lf 7969732114849716273178) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 109960491499560) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 9150638988642703196188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5436465223) (lf 1053967664647323748) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7231916400593078714404) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 6862999537914772619308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 117112082825364) (lf 7969849200743446724620) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293463) (lf 7305739412282139934768) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235342531) (lf 918834387058524214) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8781587009179482718228) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105864873607178) (lf 10470121500) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11879702695) (lf 15704391786) (lf 11879702695) (lf 11879702695)) (node (lf 13490512069) (lf 9371981927318366765128) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 7969849208440028119066) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248516) (lf 98963563118603) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 864790088797028392) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535523156041) (lf 7453151215494289850380) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204310388927) (lf 8781532974780047196196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87046201075363972919820304) (lf 704552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581213) (lf 9371783753541599313964) (lf 1581213) (lf 1581213)) (node (lf 66526963769429) (lf 6493947549655459119124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 8781505964177399201848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 117111478853827) (lf 900822187572265018) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219110) (lf 6494001593950499291158) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 8264916049926136627228) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 99740291233317385855918090) (lf 1026937270790029396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 7969741125347505913888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957989897410068490) (lf 116557561380948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 954868679756480552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322191048) (lf 7969687071156861091852) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195139) (lf 7231952430489609371686) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608588390430) (lf 981879284283686956) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136354476007624) (lf 7969714097152671875092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 7969903271426765963326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 125358553464916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412634141899923931268) (lf 900825484362317888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 7969885235038023893014) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 1138800) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 900805694897848348) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 1053968763756265558) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7969885240535582031904) (lf 811059) (lf 811059))) (node (node (lf 88521223397525) (lf 126451354222603) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524816023607) (lf 1026937269984591912) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698569875) (lf 7969741114352389636108) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 6789194546121779052586) (lf 3293453) (lf 3293453))) (node (node (lf 55528357404707) (lf 126455917625396) (lf 55528357404707) (lf 55528357404707)) (node (lf 9371810785588751548590) (lf 837768494254080052) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114603727) (lf 7969741118750436147220) (lf 17114603727) (lf 17114603727)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115288670369) (lf 1116991671688364084) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 7969849205141493235732) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 7305658335394219212826) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182836931262867980292) (lf 125353654517800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 837764092583575592) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449731143) (lf 1144050653250650224) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7969786163542802956324) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819112095) (lf 128653330300956) (lf 12819112095) (lf 12819112095)) (node (lf 12819325083) (lf 8043591158634331406380) (lf 12819325083) (lf 12819325083)) (node (lf 65426780905495) (lf 7969903243938975268876) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 123158187999296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 8634085132875273601078) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 6125012669280108625942) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1433745) (lf 11543830572) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 17046683760) (lf 12819226795) (lf 12819226795)) (node (lf 119311039013061) (lf 8043735291414593568844) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438291535) (lf 7674737332057157451802) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1252047977422446610) (lf 1035930175722176523) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 93696104730989123407855638) (lf 1008905279020367912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 5682272791614206427148) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040505) (lf 8781623046772594769956) (lf 1040505) (lf 1040505))) (node (node (lf 123708011454623) (lf 15435874344) (lf 123708011454623) (lf 123708011454623)) (node (lf 864793395117523100) (lf 864785693971841068) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 12691792317210438565960) (lf 7305604288900155785236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227943) (lf 7969876246530466807864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182403) (lf 918836586081779770) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 7010528442413815775254) (lf 15504007367) (lf 15504007367))) (node (node (lf 5435957261) (lf 1106006) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410282221763) (lf 1053958868554301524) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144045712696787118) (lf 7969786161343779700768) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043492070650799079562) (lf 123154631229526) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135801968320663) (lf 1053947873035026472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008921229322158224) (lf 6789122472035066576908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 7969822193439333613606) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 136350985551916) (lf 6644097059) (lf 6644097059)) (node (lf 106115691372719) (lf 1008900882047959084) (lf 106115691372719) (lf 106115691372719)) (node (lf 190221619183690) (lf 6493992585651732906004) (lf 190221619183690) (lf 190221619183690)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 8043735284817523802176) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 6272613645666841002010) (lf 16711999717) (lf 16711999717))) (node (node (lf 1812111379) (lf 17046790270) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8043735265026314502172) (lf 12550856883) (lf 12550856883)) (node (lf 1495239061920055308) (lf 1008926170815397978) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 6789149506826970382372) (lf 2023635) (lf 2023635))) (node (node (lf 10537361557) (lf 136348770959472) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 119852807929896) (lf 66524279119913) (lf 66524279119913)) (node (lf 48933972254741) (lf 7969759128750899150860) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7231952432688632627242) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371806279240076607646) (lf 8265006135112823734324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139653010899150) (lf 7453250299084138692628) (lf 139653010899150) (lf 139653010899150)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730115) (lf 837769593765707830) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7674728321559367811092) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (node (lf 5973286983) (lf 109958679674952) (lf 5973286983) (lf 5973286983)) (node (lf 130857656139946) (lf 7969759136447480545306) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108525670547) (lf 9329049640) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 981879282806915112) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730831) (lf 6051198665889813790732) (lf 16040730831) (lf 16040730831)) (node (lf 8120901689) (lf 7674674287159932289060) (lf 8120901689) (lf 8120901689))) (node (node (lf 1302683) (lf 11543085096) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 9371756731943835041836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 5903633724897170210836) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7969876242132420296752) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3424597) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 136352327729216) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 1144014369366868022) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 7969687076654419230742) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695883) (lf 12214919222) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 864776894657396764) (lf 16040583343) (lf 16040583343)) (node (lf 972891882211819716) (lf 8412724216084984234060) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110621361578709332299202606) (lf 6125057710773940551712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86871553228934) (lf 1035933474257109003) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107957911) (lf 1053942375476805672) (lf 101717107957911) (lf 101717107957911)) (node (lf 101553901350691461164236816) (lf 6051225687487578062860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 991345) (lf 7969759143044550311974) (lf 991345) (lf 991345))) (node (node (lf 123708011454609) (lf 17046683688) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956091) (lf 918828889500385324) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622493385) (lf 6051252713483388846100) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375401) (lf 7674755362948341383224) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 125358016593996) (lf 129204227498147) (lf 129204227498147)) (node (lf 125908377215173) (lf 9371900854828492554298) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 7305739397988488773654) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 9150395794262824747036) (lf 97318457409680) (lf 97318457409680)) (node (lf 8634004080183119200394) (lf 9372062998708729348180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210993) (lf 7969822190140798730272) (lf 7584210993) (lf 7584210993))) (node (node (lf 1286173) (lf 1035947767908483083) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 109956934729768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107603027) (lf 7674566187574735667212) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 105565196386356) (lf 15235063971) (lf 15235063971)) (node (lf 140200686117023) (lf 1144008871808729132) (lf 140200686117023) (lf 140200686117023)) (node (lf 14698569931) (lf 7674584206371291693076) (lf 14698569931) (lf 14698569931)) (node (lf 3326257) (lf 7969903275824812474438) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 15301640278) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12027664488512367419458) (lf 1053947873035206720) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136354878750920) (lf 7305631313796454940698) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10134659219) (lf 94567060045864) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1053928081825906716) (lf 12550824083) (lf 12550824083)) (node (lf 114912724033677) (lf 9371972933313251541088) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7969741127546529169444) (lf 1728691) (lf 1728691))) (node (node (lf 10805813389) (lf 98966515908636) (lf 10805813389) (lf 10805813389)) (node (lf 136902151184567) (lf 1035951066443415592) (lf 136902151184567) (lf 136902151184567)) (node (lf 1531272257522401300) (lf 7231952416195958210572) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178773) (lf 7453340383171314171946) (lf 3178773) (lf 3178773))) (node (node (lf 125905692565667) (lf 112162400469046) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 9371846808334429126708) (lf 35738356162593) (lf 35738356162593)) (node (lf 139653010800798) (lf 6789194534027151147028) (lf 139653010800798) (lf 139653010800798)) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109426215) (lf 12483166266) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14161584323) (lf 864791191529979958) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7969885233938512265236) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 1105931) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 5973352521) (lf 9150566955237920948296) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 7453313352777456877594) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 94567329038380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930791) (lf 1116987273641295912) (lf 34638441930791) (lf 34638441930791)) (node (lf 1695943) (lf 6789068428839538032652) (lf 1695943) (lf 1695943)) (node (lf 16711884985) (lf 7969849213937586257956) (lf 16711884985) (lf 16711884985))) (node (node (lf 1318945) (lf 12885426216) (lf 1318945) (lf 1318945)) (node (lf 1532077) (lf 9371765739143089799212) (lf 1532077) (lf 1532077)) (node (lf 53332287348809) (lf 7969669061156398088212) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 7969930285327948841008) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 13422477384) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 8265006138411358617658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909249589412) (lf 6272631657866327261206) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 1053928081825529884) (lf 62125695672361) (lf 62125695672361)) (node (lf 50032947060803) (lf 116555749441620) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994799) (lf 6494001599448057430048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738724379) (lf 1144024265575612488) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 1053944574500093992) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 7010456379322219577356) (lf 123709085556937) (lf 123709085556937)) (node (lf 925761) (lf 7453277330577507614758) (lf 925761) (lf 925761))) (node (node (lf 8265006124671624773776) (lf 105564659515436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216705591) (lf 954857686519414828) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454554312) (lf 7010483405318030360596) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162411) (lf 7969876249829001691198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 145140366835716) (lf 3457381) (lf 145140366835716) (lf 145140366835716)) (node (lf 6862972516324592599178) (lf 139651667968076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125907840311429) (lf 1026922977138868282) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7969849206241004863510) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 837755300114546716) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1053965465221333078) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7674728328156437577760) (lf 974947) (lf 974947))) (node (node (lf 18143888187405) (lf 1035951066443415563) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953558581) (lf 1144024264971190312) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698586323) (lf 7453223273088327909388) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7674737338654227218470) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 12080300084) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 7084387492795500675124) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410617757850) (lf 6789149498030877360148) (lf 120410617757850) (lf 120410617757850)) (lf 3473717))) (node (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 16643981398) (lf 11611234469) (lf 11611234469)) (node (lf 12027736550504854511682) (lf 1008911877164236864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16644882632) (lf 6272631660065350516762) (lf 16644882632) (lf 16644882632))) (node (node (lf 10403111059) (lf 100059182333963) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 8634085118581622439964) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713499443340) (lf 9150639026026098540640) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 7305676355290286866468) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (node (lf 136352328261814) (lf 128650377510952) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311307415701) (lf 7969822179145682452492) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 7969876238833885413418) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 123157516910646) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575601) (lf 8412697181293080428596) (lf 12953575601) (lf 12953575601)) (node (lf 6510288929) (lf 7674638249566820237332) (lf 6510288929) (lf 6510288929)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p38293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a3a6c06d0e9a44ba890c057095644828a8c4df0a95453e4428866a29b106488c47ab8f56029a8a5c29920ed4526404881b9132206a8a3c073054a031226cc07509b11dae053876b112e1d4c03080051135451607181baa287103c0dc50ab814e42ac097514180be44fe003847696ff037c89e44dd80ea13725becb7d16fe1ab45c1513d80ae0a9c062513b893614c289ac18700d244d289cc0b101860b5a89bc3290f6544d607a91338652431a894d12909b944c601b8080a25f141420c912d892a11e2892d125014d44ae4158532a2530094062507da0fa029a893c2b10d9d44963b791238eae0182890c65d090d447e304854e8eeb1dd4053511d84d20b5a88dc0ad017e0b5a88cc6850991445e3ab882ea22b1dac053489ba0f2086a442c89b110a1baa889c4a90a9d40560269014a22308dc01d805ca21f0e141e0510d8eae1f4a885d07300c94426068823b05261eca844c74103491ece85888570f6608640078005211142c63ad878721611eae3d5821e8ff321e43fc510784d20b4a882c0f5030a01ac1c28329028643ac856878e8f8f215c3e351038186153a880c055033604da401c88b100520463fe8810a1ff100c16d50fda0b2435287dc049050243e60e981fe8edb1db40535091870a029c8488142a1ef00e4068815900be1de408750f5a192068a84fc1d1213d43ce09f8a84a1e301340e881fea1df032403e805f21db1d5c3b150eb81ea04b2126c385049941ae02b906aa1d301ac12650e781c6103c8704aab8e5e2aaa3f5c89b0fd543960688181034604b4856879ea1c7038c16d50e1854e0b6a85fc06f01be0a1c85f50df93d24376535810d131d436e153822aa1b31f7c3ddc8810f7541ae153906aa0a30b8c0f49050909b226c42650d78956152a3b9c773014d20d644d8834a05b0b8c18147bf8f7e40b416350d585c60c02838c0dd20e11de63bc88990ea9434e29186cea1a3145c062508f85c64142357c7710f62029c35782208f83029c84787c0a19f225c3df50cd8396191411050cb91161eba864c79f0eaf222c3ab50978476425a863c0a7215604ca828c30120a20e223f4c89d0fd1431607286090381430e06083ee8ec322643b050c18c5e41fe375907f10b542fe024808ea17701ac0e590b3049e1eb4854c8990f811eae85487ae8e9f05fc0ad80a700fe1dac44b875e8e9b2044053874f0ee91d163d587b30e8a1d343a9880f217542f63b780a6a177429403050b9882a029c23c876f1017222c40550b78f66215c40750b58a3617e2859c1cb04351d2e0698243014e1dac3b787450e961d4c3c190b180ba000c09642cb8596029a857c0750a220312853d0a7014d42b64458782a1571e0c854c88b0edd429e3b8902502590b2e3b982cb0fab1d343ea50a5800e11e2838c06f02e641c23bfc8970efd428e01d80d121430174839c0a720e61d4a84fc2b300ae0ce4115479190f21e4284ec2ff1331426e115831d0259421684287aaa133061409650978072017284ac8970f551e3644c878ca12706741f54807912e201a848c78d211f22643b6508d8f36069283ed07d0ee5422e0d180a720e61e6a0a8c07102a11e163c288790f614226096805d210f1dfc842c8970ea5420e3ce908191321de283fc89d110508260398208a03301d480c507d843241ee3a687b290df226c43750798f66029c3a6877284130abc131420184020074104415580e2055283bc1cb0431055607f8154a0eb0b1c3e8c0a70fa241ce44b876aa0e3011c047506f815e0fba836c057056641ae0e8822aa0d32c743988b20a0cf015c15981d104590fa602c841b07d1419600f803103fd418e0388154a0c31cbc39b8bd687d3147c24143e787d202fc1f3505f88a21602828d0510fd141760ed81dd0df1416e0438500a0b3223c3edc89b0fb5415e38683770e41415680e8032a0a7012410147e5913a1f92828c89d0fb1413e2ab8572910f1a9c23a8fda9097221c3754837912220da3cac84b113a1e52826c7090e591d463a8884b0b9d412e42988590fe1412644e884aa08f1bac4278891110d41162c88833107f227441f47dd91221f72821c5590ba118a6016802f0c514106157825ea07f0ab4130455188ba13e22a3c5470162154281ec59b207715542b85039803600bc232503783a609fc12f5035862203ec08e4ffb88463fea819c0750a32108c26e503181ee0472817c11d005a0812816c8970fa140ae28f819b0be11fd644b87f4a05302c406081ba890301642405027800e000c28384930b1611dc097880d204b21e43c250238906408632786590df1407e05b80bd006540760ea81d70df1406e02c85190901406628d84dca02f1c242f75015862e0472809c5230189404607e8568a01f1454806c1910be1402e07b811e838702ac05c81be837b070c05681bca0131c2439050078c0e401628a854ea0071a0433d90018e161c827ffc0e3081e0b6a7fec2ab0da13fee03a851909a93fde03a841d1fed17ce28980590946106c24145ef8be603042f74ff98322181c28a85f49fef13c428884d49feb0ac41314ff383b2097a42ec89b10b93fc626085d49fdf19a47f24fed8a7a15140624feb820e053a7f4cfe9198216746704fe98b42169c65f4fe78ac2158c0194fe583b20ab41194fe38ab2173a7efc59f0a523f7a7f0c36706e22ce27efc4750941) (ReplayFast.packedGroup 6 0x532923c5d91fd54916190812ca4870624194812ca48318f4233846b0966160a91fc0f90316059c0a6523d8756080291dc41b23b948e616b92378186152a83ec069053e061c83e4289851241c291ac4b506b148ce07382d6a317189c8c54665805e03ec07e84890cbf197c33286f8a4631c8c2fc522f85120b62916c427084a1be2848c06b05364242915c3ab023d1f06035829b070a1f02842d085043548a63048546a44f0aa4201921aa44b144c24152238952121a910c4072435450e0719142a43f0aac396521d838e44448428218a437039c16d52198a3e122290bc0270275485602a81990189484e016811ca42303dc880520f806e126c273920d80be482e876807ea28706348a1508d8efe4232904c1990552100c19d83e4a40f0e841f551a98532072c03590bd0ee6432c3e391a8a40b0aac169520385560b5a8b2c05522c9480605f81b88f5f0c7c3d751ff81ce152a8fec29d217947ee30381bea1ff0aa487f51f9833a0f928fbc385030e050a8fac40705b547ce154819d22b9404e0ce9012a3e317f429851ef882a11da8f6c7fd0f6947ae07b813aa3d3014423251e78ec21e728f2d12d08d1478e1919098a363148c8d85013856e404a8f0c6190d35477e86481a4a3bb147c24051b18e5646c28edc78b028945be3ab877b215a45bc02f51d9806e01728ebc2e3070d4756273807ea3a71d040d151d18e3e0dfa8e7c607038147360188204a397144c2405089a112068a8e4c5fd0349471e2538480861b0c3410251c5825e1e1411051c381ba06e28e0c63d0e3e1a028dfc72b0da146f60188466a27f21643ba8753102244fa8ddc49f00c946e680e8202a27f44fc03051b7a11e043a8dac77f0eed46ce42c908ca257216489551b1856e1b428d7c56f022146b620d8488a357072c84a90cf23530864129831d07060f928d3c64109114456069849f2229469620a8478a34707fc0eb869aa343012406e828b233f05dc047519d8e560adc1f648418c7a11a2375c8410dd5466e1c183f107c946663ab8064a32f038427b8092a32b106c23451938f8e093a3dfc06b04d607243df516f8222166c097515f85921cfc163514d84da0a4416390ef0fa544ee18e9118a26b01f4898d0ef0ec544b6210841f0df1446602e90872131445636c85090a6544263f287d8a1ef03942a443598e3e19fa1a8c3510de20d6285bd0b708f143be3ab805c8edf015c3b747bf85221efa357c2a10d5d1d3e065874ea0470164811474d8a161d32851c18121450936035824ca177035489d502f80da446244ec06d2299226614f9134912f03bc87b489180ce43ba445c04d205d22260c0916e910701648af4881830204ba43ec181221121ee283912c90f3019c8984875853242ea0a1c069028502060338080849f01ac127414580d205120a3c069028d01f6033807c898b01b426244c380da130a263c06d098d01fe033807e84a701ac12944c980da1322128c06b04a1212e448884a90d3224443448159122205200ac88b0029211644588448f4f222c3d3477b91161dea42cc89722291d0e44b87429033225c43a47ff912e20623f9c7ff0fe51f8e3ff87e28f9f1ffc3e747bd8ffe1ef2429c85910a5210642c88409077216441d482990b220a240bc859102d1e6642c879890e32204438486b910221aa413c881104d217e440885e8e9322743a4486d913a21b2432c89d10c91ff63fe887c90931ff442448318ffa20c2402c7fd1009215e42b887a8f53215c3d4484790f2211a3d0c8790f411d1e44c87469003226440047a591321e92375c8890dd51d2644186ea802b1d2400a47478e8e00523a1c743002943d606890f4a3230e140c3829b0781426607a9098a31f013408e518d82fe4632890c5132241436e02b90daa07f01cc81f504180e6410281ac04d206940de0399036a00f039480344d580ea135204bc06f012d024e03780929fdf015c7f7422b80ae08aa26bc07509ad136e03a84da8467015c119422f80ae08ba116c057045908c602b823084cf01cc133425f80e6097a130c07304c1098e03982629fe701cc7f9426580e60992241c059090504e602a81388277015409d409180de0242047c06f011d02560378094826f015409b4feb80e23faa0a7c071029d0536038814c82a701c40a9448580b21212243c059090d406e211901a9fcb015c7f247bf8f7e093a87ad0f500b9463603480ef02b2050a8c5c625006504d602a8134a31313dc2a551878fbe1f3644087cc826b066c09a509781a6425a8c2c3a503712f9686e8be4a30701540c68134a3030a5406b83f7058d43ae0c3832921d5403e303900ea2ff1cf40d4517d8c7a119a8bdc609037945e60c886050375443e30281bc891301642445077847641da3fdc8570ff541de06987b28f5f0a7c0c3910f0f5e41da8bbc3230f6545d614f8187070a41dc1e487af8f5e222c3fb51738652034c0c487b290431ff4410478b912e1e2a8b8c067019a09c4020807ca2df03b4096516d805e11aa8b5c071032e45728b4c1d122cf0ad48abc05722ad45960c680c4a2c700c4235516183a2080a3e0c7c104a53fd60398ff48ee317ec0d440a78ee2029a8afc0e70a2603128aec0e721a71454062509b85560b6a3c1c2b721a51dbe053876f11161e0c84d515b8db214ca8acc3f70345455e32b822ca2ab01ac8635153900e)) (q (ReplayFast.packedGroup 6 0x4c1c9828323121e365271fc213229d25760138019124624b61d1811c925302d4014822a922f245c39b892c922f23849868917074e38fc7bb83a326361cdc4ae807500de0064039807112b224a44b5813f06c6468c69e826f1d05257639b807300e2257298dc73700e601c4125895d92520d8c749813f12b1245e98683a71c7e258439788e1242e245c4a2c5e311dd245e3978917263a25744a2813f2635245e39b807300e236ac4ac896b027e092c7498369122d4c7639b80b500ea01bc039802900e225044ac807b027e34ec98b824b046625ac35d8698a63702d4037802900e201ec98d494b8e6e252a98dc22b262d4c6629f860a9b5701d403991e100de00ac00c8daa9ef70efc7bd53179a7a34bc1918d38a62b20ec2b8530b8da21a726decdbd1b52056c68f48e191c24c2c475530d8e6e247a6d5c4ff09fa14fc23449239a9a36ac1c28922a6171cdc4734efd8b6e1602778c62f1dd7217c3ef4e7f85c20c0a6ddcdb702b6345a491c06f00e24c2c6d5490f82be38aa47dc8fb03d207bc48748fb91f607ac4914da583d64bfa6a6c0731b4a35340ad815d1b7535366d2806f00e6346c0ac8d4c9c7f1cdc4794e2f83d638ba470c3a711c138be0398e7f1c5e0e14778823b1e0938be77e8e3f06523baa716c61104961a2246cc8d90e7a239a6f0c4c10b9d238605a80290456485c6f088a711723ddc013801906f20474054835d016622d445e88ad11aa04fc46888e1262a4c342dc81bb260d23864568019005201c47178213046e2384716866f04094c561ae80b7016600ac038930d1d224c1c2c584051d1e17e4244865520994c361948237211d3dde03a8071261937861bc8df91bc222e26fcc8a7116a04344664de1919a229c45e802700320de408e80b5005208ac1ae92171bc237e26cbcd951a22056c6cb4f358956120a6fcc2e500e222d446a8303027e1f646ca8da30fd20ca41c44de1804e00641bc811d016a00a411580b31e6a178c1f788ad11de0efc6f08dab0476103c6fc4f3585ca0d7446c88b506061f8441d928f11a1394612584c11eee39441948f34a62715cc988c303261f1f8c41e4e7f80de01cc0388d371cfe09b4740530d8abe177a985d30706523654715815f1a5d485e0599216a613193437c530780de01c47368da302be34e23f7c8710fdd39be0f592909b4b01bc03980711a7639bc0af8da4925725741df892aa5ff18443174dbf816a02a416b4dab80de01c46a8cd511b55258639c873712c1354697f8dbf02ba35423f3c7eb0fcd36ae6d58e72a60b01bc0388e711a7a057c6d453039cf6057c6a35301806e017c8768878865f1c0c1728363060644241974d4582be05646a24dab9b56057c69f52ff82b2056c69052fd82ba356297dc2ad03b208b297cd08702594bde15392eca5eb012c04952f38dbe1b942c852f183be078437c52ef80d60a443b952ed83a208b2975d28525d30eb404852e78a16106423f914909914b9630285f6a5c7071c3a152e18a1a1064322847ea5bf037c13e8092a5bb06541ca814ca5b7038c0c780c4a5b3103c16a52d781c64b560c880c4a5a7148424352d1854a0b5a967c5130a954b3615282792597074c12f52c9881e10147c752c7805e4a9c7f3811ea58b1cdc3978cac99174b0c64587310e6a321a645cd0f0e7e322a961c7370e5e1cec64452c180a2479295fc4e309c2348a929d25308ed4af607280dd1a514aee01b84e300fd4ae60c280f502854ade136909721da01f28d7c045235d4ad603982af01891de624e856f0ef2017a959c0ed01ea344a3bcc77902214ac60829062a55f1d1c3aa52ad84da072c87452ab80a200ca954c1c904de43a2953c621254b1c4c37c52a3816202bc39586cea5430a440e4826b049d4a7e36c82cca53b064c07f813aa537147c243446d8a3211b294cc195072a0abc1f25297872a410294ac70d06ea1c8216ec0df01250b5616e80af05a93dee12586a31ef54a4e7a783211c994a46307862ea51f15542cc8572a51b219442d50c18c1e4302093c0f902990486093801b02414a2e2288588a0bf157c82f52898abe1602943c5b9250511b6211848288c7118c00f846ca50b03840494969809613d420e846492cf1f8c180427584ea25a43988966a507157c2c1527d8dce18b24abc55f0b0d24de22b8588925f0b9c18d492588ba18fa48dc6190d29215615783ea8fe7187430d803284eb259c4ab88550fe621443e6806900ce01ac492891b04ea0b044978936924b01a4035839f075224924afc1b3035a03124abd27d12be4a0c2f18956a50701a403685d2a503096434b4827904e2142497c39b07462496497892524ff0b8c1c5527d8e7a259a93dc1d304c149e629186cc8d17184434552778aae175293ac80f101641ec85e800b043549ce036850d10b149c603780dd018949be17c926d803607fa935c41b094a12028a7d14f0c8d479e0d191e700f949a6025809087930e141e4526789b2137420e8500a4cb0c5c0268204a3f703948fd526388f2454c03052618a3e062c92385d9036617c2869c19101ca434a92fc15f00f9497614a83f70781496e30f8694a4b30a541fb87730ff60f0292bc0cd09ca010c0405255807a124423c9253a2a6017a928d24f1f3612747c9524f8922125c7cb524d8556145c366524b80e2179c2f180c50042053a924c19301fe) (q (ReplayFast.packedGroup 6 0x46242488e270b7223a446787010e32223441f85910ab2234c2f1936e9c4f124424d842f0c06016402b80550042005c9b38f5f1cca1814091811f1dca0c5c0ab80d10302389c794518991ae07343018059255e46249a68faca55f073446b8021002e4ccc2dc88e9062a04741d3873b117d3b7e76e84951dbd46262bf93329c4f477c8884e138c063eb2706c05900ae3d84485c49f1ebd073e795849f1e5107360e68059039e387424f849b01aa4d2c245890b00b2387c703871f00ae378c47485c5113e117446788db0e021c64447888d10ba20fc97985910c62156c2ae803b038e4abc888490b80b24d2c02b8de30916009400b84670c7a4dd46e941cf80b2073424580bd01564dfc30186071c3e127470988cf0b46166c47488cb250e4d648c480591b5e370c0bd93851a4907369be848b039a4c4c24884951c2e073c6eb858f8c7a4c6a0e7c0571bca08dc48541cd8916124424b849526fa4c847048e250e3e18146e280d100ae379470480551b3a233c44f88e908ea16342c784730e3222340e681cf05420a7c713936d1c194c8605e80b900b2015c02a86031c32379c6cf9327268a4a0c2c185f90dde1bcc37b866d0e56383c1ad9320a7130e840a7534580ae21049a288a8a70f02f4055854aa70b056c45241cf8302029c3b987a120f60604110831d06fe0fc40d441cd839e07343a453838e321d244465381901a202c81290bd001204ba9bfc48b26254df62fd88d6a6f70e8c9bcc3a702394dde340867f0c2e18fa9bac23711511d3e034874e864f206c3d641f5838e0a4c01d80d110fa017419387530eaa0c0c84a87a503ea4d3c10d5373853e44da932c63d24c94dc6474936f8e5e23b29b6c72f0e5623b29b5c7db06114da605c80ab03814d9e7d8936589223eb2420c025002e2102992d32326493dc60bc808e9cef3dc41368f86841f019c01b807f0ec61d7c3ab90ad10b20174107812c9a87350c73b815d1aa9350e0af81591a854d8e3bf812ca6c3134c34a535f811a14029aec5790b7d4d6e20c84c2a6b302e4010814f0742418a9abc0bb01720ff41f6535583de18d29a9c013000a498a9a8c03d00be11044008754a69f183c316534d892a126c7d4534b80b24d2624a849b1c254d1e298873d0a654d166f382371bb14d0e8888753042e216271ec58b1c79495620a9254a683016402b933f9de608fc79e533d83da4cee46a9290a6730b840f6860f25221c1c83f5337a63e395299ac801087d4cce0108017023e4cc61d58122a65f07041d381baa65b0c0c180810b0b0e117446d81ef075a22ba995c8b321aa22ea994d30f20594c9e46f88c308ea233a992c0571e7208fc7775323847608dc7815321865222da98fc23b11514c7645b88a906c222ca46bc8e50e7a235a98dc0170046081498bc3a904054c4e05e80ab0a9d4c3602b805507a60d428a0c759101a12548a0525d83064972985c29311351d163a2821aa60f1bcc37b81e2a60b099c1cf8260a42f10542478476a347071c8b6c2a10435453e2c08122a24714c4845d123105d161600f8025005600c47f38584a10b200c40e501fa03e120a7bdc52109053db630f869c9e6719749764e93818202c40e04e8989ea393e20e84d49c63060c1fa908a9b331c443964d83852e033485e4d6b8bb2418a69fc18501ea04ca63cc42b0df1254e05580a9083a013c01949518bb63fea4a1c299044121ce230804d0c7d21c60b7812690a71474346842b09ad214643888508dff21b43ec46e18dfe1c0438186fb0dc21b7c39c87370e7635ac439885319c230b463c895112a633a41e985e30bd2179c3968cd90d8e1aec2e885cf018a33ac25c84c1196a250c57c813f1a7d35ae6168c7919d20f4c396869f0d7633ac34483a5178a092c69fc39b18b534c63f188950e3134be4f2898b021a299a4b8c8a511960434459496f9ba637642c58d9892db015409b80270189259e02b822d005203124b2c4390c2218b24aec6e10dc64c4a4adc4370c59063e0c792b4905320a443049458c22216c43686869287150c04384fc9257112422d80329253006c8b649218096025a48bcf4709223d22487cf311e961a147a848d98c2218bc46ac96710c5232684280608d9f22f445c88d90d9e22c41d388a711c224a41d39217016e02cc46a85cb027e232439087090bf12326038806f262e01ec01380190b72047c4878609119223d603a806f09f923564708929074e485c48b88f50496238c49087210b722352490c0b7016a01d403986ed0e161c2498548d5804e006408f88d5242e02d405985e307de18144914917877e25141d88929074e24ac384895d0c0a1c8247ac929242e02d4059807311ea0fbc2f188d491eb3ccc72783231ed91b3e46c83a71172245c4709217016e02d40598073124223d44a1896f12ca256c7bb85e31b560fbc4b886cf1ef625b24b2c921074e23d405a8073005201c409f896512da092c7498e31064608ac744496580ea01bc03991e109fa1a6c29f861f0ced250e90b80b5016601d40378073005201c44a1807b1a62092c4b691e112ca256c09f93171a7a34bc11983210c3e34fc34e86bb07dd25964b28943016a02cc037802b00323ddc2f1894d08d60fbc4b8843b077e360a698d217016a02cc037807300e235a469d8d31027e0c844ad8d6b0bc60fba741c1eb0c69243e038806f262e) (ReplayFast.packedGroup 6 0x164c24d8e611a863a3c7548091011e13d4141828b1d5a3a747318e951d0a01b42828e3523be0a64851459380b2362c72b8eae8b23361446b85fb02ea034401c805900aa22942c88fb11cca20fc0c08f7c8b2305d446b8d850c1622941d383ad07420eac10780390216122c0558017093639840bd80930b22164a41fc3a7075a02ec0558e5c8b27165c2fd80d1115e22cc45d88cb0b8a233c2aa8fa30bc6234c2b88833107a412441f87e30ba2164c995818503d23df27d1c8bf017602e402c920711da0edc38f8fa28b23165c2dc88b3117623a446782e30e021c64447888d0fb620fc99685530b21398602c93591cae178c6bc871f26e1083e6c288d70c1605d4085848b01720094010801700ee057c45283a102f6418c2f185db09fa48bc24d820f08ca16e49b8420f82be034402c805700aa3d5c7308fcd01da06042718505041d48be02b80591ebe02ec055802307420eb41d3825f1f0248bc1698f98a45f057c0688039256d3976169924b23bd395e05c80ab0042005c0b89385011d361624580bd017602e4055805900aa36140c0817f0306395c71a8e5d26b20ff41c783eb0bc6153a6c2c48b017a02ac6c2854ea3bf4e3402c9341227708dc7844d8582ea034401c8d850f3e1d5c02e91df2276229405d80ab00b2005c01183ad07560b5c0ff9272a3bf05d406880390f3e1d5c3ce8761091602f405591df245e454403f5273a71a4d048888f08a497005c011831303fd48be02c80bb00ae35e46b29097268a35c28efc0bb017202ac02c80570042055c0af8d431aca053484b839b073e477a6c2c5fb02ea034405d80b90156016401081a50352055c0af83f12276350c0a6839f071e36141fb91df85a635c289dc1570156005c04884f709e602ac0ab8017011e056406880390172016402b805500420a0c145839f029a3ab47428e951d523a3c71a8417222203b485987549fab057c7ea51318156005c140808ea16701ac0e587469fab032c03f4fbb807e05740884fb58de6161a7bfc32910f93df68ef805c9ee309c40404ee78e3e3aae474873711c9398e05d80ab081248ba72ac63d0405389e0e382189b1f20f43f183089b13182498949039c0e125470448f7892e12747d4439181a608ec149885921561d4c001805c85b301640e6c1cd092e12547dd41cd9f66127c7d84175839a05d405d80ab0042005c1c8937b05b10e46010801707524bca0fac0bb268a3eba0bac1f5092e12540e688d71c4e0e440ba8fba8723235c71381f5092e124405d80b900ae015430383911dc23ebc7318f5b249e03440c0887d04760a4c89b831d1f7e4d5c1fe83e50e560e3c1c68fd51d563dfc287864500d221c60e5889a8723073471381f5092e015c02a80230722396c72a8e4d062a499411d8e4526363dc469a827111ed0e460e688d71c4e07d424b860726fa122c05c8057004a005c01189031f163d0c767831524ca03440c08f0f007608dc0e391110ea61d543ac90cf0f4a1e840d281a907e20e44134839f03e621c43158e9b08ce056c27b8d728723055c02b8f431ee20ebc6b9838302b63a6c1c88f6b05324aa2481c1cd11ae389c0fa84970c0e4df402b802301a6240c7a78ec724ca060477b803b047e01743ac87a1034a06a41f883f71eaa36241cf838f1ee23a440ad8d669b1302ec05c805710e20f9489d8e90920707d424b8e27039a4dbc26f84f1120613dc1348ee71b1201b46c749039c4e07d411d936f092e07347b88f7d1f6a42cc4818d7f04e23c62859c01700460c641034fdd83de0c247ebceeb0c693ed60e6845d2665240e9a589029efb08ec47b4ee7852608ec24b802309be13c46c48d7f1ab2363c932850b214635826c4c23b01a600dc89841f5839a235c7138059004607d47068d89093a127c7e78fb124ca4dd47944d8980b205d47d94915853242ca0face2700b2245446b86071dce034402b8f611f664df405d81f51fa200f47be805d047636227bec05500b2399c3038ee70302034402b8f61017a02ec05c80ab004a1d4c3ac87a1034a06a40ab83f124363e6c149887d07ee0c747e283ed233a178c9258fdd1d6249cc0ad8fd71b1a13cc26a41f59c4e015402c89151cce235c0e686071dce060406880571ec23ecc292937d0176008c217926509423cac4098237222221743ed87590f4206a41f8921b03ea3e6a48ace27017a02ec02c891511ca233c2d188e90e421c2c38486d111be23b43538fb4923308dc90e4915893a235c0e68e270c0e02ec02c89151dba24646c4d34524a1246602c80551cc2015c7ab887d063a0ca47de83fd017602e41f28059073e0e347b889191efa09b46c449158156122c05e854b09be235c0e686070046499427b937926964e3499083ad11ee240e48a82c112054c860e6831526413bce9c680d300b2015c7798d65007609c4898d13110f14e3615d823b26814e2e22e8680a6f30c54010801726f2016402b91891e7a3b346b88f0901a200dc88887550ec221e403f826904de055c0ad8f69075e0e4474c41758c16008400b831502ea04729c2c39f02994dbe055848b017a152a7b8c0ab002e3dc29b6d0cb04354d2e18a8021002e4de29a2c40924354c9e11a930aa643008400b811c923b06040d44919923a1cfc48c531b8042005c979c3ad02394abe35d872ca31302ec05582da9c4f165c46b81cd26fa)))) (q (q (ReplayFast.packedGroup 6 0x2ad21a3c07500aa0d3c1a3905d0df210ac01946c98d92030c365483f8dda1bcc82e820f854e08b205ec04b011d02e6322916c804b01540128057017202f424b8e4d092a39a410793368f4f057c46347a58ec61e9c0f9459382d2024205cc0b9004b3b9c01245918aae15c22c7c1c7264d149e30184338b9617c216cc5db029d0a0e1c69036842b060406b90aa83eb0c7494c41758196479a05dc5690df102e646b80bd092a125c05c80250c1602ec2198f9e8177015c98f8f628173233c0ba80bd042a227c248849700ae11cc05c8f5b03ea3b8492780d103020a0a05cc0bd08e611d446b8175042a227c24b80bb00ae355416c88bf0172356476380c924363b3c84b823b05261d4c84a88590256087a05cc10b0bf600e429393592506178c47680b911760e841ce8970817304f40c080d1017200841c1814d02ae0eac1d68f7d116622bc1db90508a4f042c0bd88a508e3057c0ac8d4685b3042c05c802107460e6c1d3814d117622944b8928311a604fc98142158c0e235a02dc6ef0dee0d6a012c02500b622a2012c0bd092a016402b8025042a4d9c7a691110b1e3c5a10ac175004a02f424880bb0156015c10a8f47212e073c7c2421582ea00e4012805d041e163c992420f817602ac0e7d21b03870e9416b40258eaa083c10a847105b2149c3028175017a125402a8e5901da122c8408761007202e40128021002e073c23285930ad635f40888fbb02ae070a0e7c0b90042137c27a8d7d00fe055c0ae81c38386073c750452782ea02f424a80551cb203b402b8f4d0eaa42043a980390916009400b8fb700da106497190b31e2e3dcc420863d0ad6119c0888157226213f2238c20f107e08563a9877f0eaa05d401c80bd092e042c245805700aa227c23885271dae396c7a78e43111206040768fb90a16106410a447182ea015444f87530efe1d5405e84950072015c76a8e591e9a22240c080ed025e11c42398215842a1d1a293c60311ad085610a8858841f02f424a8491092e3ebc70980bd092212549bf8fac839f0e6c0a640bd841e02f430288d6817b016405e820f091607343039312817b083c0ba848b017a02ac02c84331146149c0e78f9b093e3e642c886070a91164602c8d551ae2032402b8f3d09be16443aa91110b1e3c222c8c0c900b2015472980ed00ae3cf401c80210ec2420403f80811c76055c0ae91df1e123a6413785911ed2487496e83291f1d073e293848b1146083c0ba803900b202ac01280171a6603b46c28d551c1a08ec14990970ea61d5484a90810f4a38ec0e781c70436190472584690c5607cc134919e9c97164c22e867a8b2702ac0128017012211940ab85929c87009400b84f11fee4a0c2324d859a6603b40698039091601648038e0d0476425c3a987550efe1d8484087a51c76073c6c28d8b093e36326c2c1c7004a005c6c2827109be07cc31584669b0b0164011807f010205747b8826904da361474292971dfd38ee00b8023108218f4102856b05f6044a699c0d300720164245805700aa005c0118e4b1cce08ec24f8e6500ba1d543b08d551a664e1c26f808104d209c472a8e429aab02ac00b84f725d5231e138807c8a4f05d410784330916016445191c123be00e402a8d5501aa01743a9877f0a4e4c7c72980ed24864b2471d4527891601648e084330072015c79e805500b2015c72580d5113e477c02e87531cae3d4c14a818910b2149c28288c71de613d47ae4e57880a38ee30293689b0b016402a8e431e3a03b49214d55841e122c02c8d890866015c7af931f1f31228e107848b00b220fc218871f0b8e0164107883f0c0a10c241fc60726fd1d9e142924a886702ec7ff44318862127c24e8fce88633f4424d8fd8841f05d402c820f1da610cc7668e6300b2015471d80ed00ae3b0c01c848b004a005c6aa806701921d9c41f876300fa01fc13484df11463aec88881c70eaa1d1c840843102223b742b584649147016402a8e3b00ae3b0c05d80ab002e008c0ff82d306e6100c45b83291db120fe3b380591aaa032402a8e3b01da015c761803909161d5c3bd90ad222204449218ebb0ad63b6442092271dba126c772476780b2355406480551c7603b402b8ec3007202ec05c80ab0042055c6a1814d070620fc76c8189053e0ca492191370f0e08dc3fd8ebb07820fc4169826904f21d9c764483f804202e40a68383017602ac02c840325ba3b24883876780ae016476181cb05320324033848b004a005c87487c30f8e1d5c00a8767222221e475d84df086245f476e443382ea016402a820f1c7603b402b8ec30172008484b82930ea6433c3bf92431db210cc0ab883f1aaa350c96e814d1d920e0c956483f82ea083c02c843302ae015c76190970eb61f54149823b01a602ac00b808f04d2457a219c05900aa38ec07680571d86425c3a987550f4a42043b080d30072122c088810f0ad60bec41f8ee51b0a3b7421a843300fe42cc6aa8ec921f63aec971806d114613cc7714d8580b2009400b846509be13dc03f8d54907f015c02c8ec30476034c24580bb0156009400b80230a4a126c76f884108ca11a475d84df0c56071c03f81f31aaa09a4135808f1d920e8412f45938ad604422c8c05900420a4c14f82991f1e4b747b44283a12e0a4c839420f9b0a05d402c80ab00ae015400b88d70c16083c2c8815702b2) (ReplayFast.packedGroup 6 0x7bc46c53b58c261c1c35093b38426191a9d8c52320994ebe28d85f0a75b147463c84dc8a8314e42a053ab90a21a1a9d4c0310ad14dc63849370a74f48b424453a5887616449d1d2070c6932860188ca0a7334e6451e539ba736290a9d0c0b10bed4e7e29185f0a73b41242e8539b8b3629d29ccc59f14c14bf617081e925f94e5e28d84d6a7231ce49c85353a6fe2a5a952c5570ba12fbe00e803108c92f6e30b92a486cf2fbc1b38bdaa1f70db41b7899e99870dac4da4cbd8a3617da619c0251185307660e8c32994300b42b49352991f323c87d85ab14dd323e64793971941323e65e8cc30b46323a9cbc59d0b52324a8b9ca4f0e5e2932671ce5b1e9e3e2c7d2829f22e53286650859b19c54e5609b8350a727146c26c53918e6e301a9c7c7030e022f622d5c5a10b5628fa9c6ca430b4629d217bc0b10be10bd617a82f700654e1e14f8918a70b27cc1b0899ea6ff1cf4556537d8e821cf451a537b94f613045294ed59daa13fa640c4ff01c2153a619cc3306be32029bcca9526eb1cfc517537186f61c829b7c73715294da606185f0a6cf044484181a4a6b3107426b535786c627fa9a9c2f50c3a1be29a5c73315294d060f48300983b0d8c1b68c1c910f14ac443533fa03a07fa99bc41d09b5235637188d4a667011c047529f83de4a7a996c02f003e0472995c713264f188c37c53258de61bbc9924b3586c60dbc59a4b1783de2c5a992c2270cd94c8e0278466a643157c98fc051009a161a3dcc7b904894c6e177870d0df12d9e0f781e916cd4c561778398a627217c737496588722594988d31510c14c0e0f781ed16214bf61b08300a5e7037404752eba62215da8bbd17710c14b960f68b20a5c71c341bb8352a5b710ec31652c98fbe217c94852b785c21c1c3a452ad85c20c02414c71306ad13b627688290c654aa6024809698f310a463c529f83da2c62169c0e705a549fe0248090a2130cb48848e7ea4e7218443187e310760c1c92fc6e90ae9493e0708090a2ef20ec2bb4dc98fb645da6dacdb51b92056c696524b83da4a42923c43b20754916385866ca48706845474ed589ba14442804d0f80ea00cc08e8ed49a0b03e408e4d0388a204742c34d01a0960e2a669c13f24fd3306660873d0e6e330a660ccc10e72334a66bccd70e621cbc6694cd799aa1cdc66b4cc5998a1cc43998cc0998b335439e8cc4990f321c68187310e5e3402681cc871a061cdc6824c878e661cf439c8d0e98ff31fc39f873b0e82340263fcc870e721cdc63f4c87990e1cf46405241805e007c091522f803e081290ec36b060115062a080c4a41f10ac26e5207907621828fdc71106a5479e387866ca3bf223c3ed883506061ba42b951d581ca153a8e0c6111d1d332e66786a71995467e35186ad199946760868994a2bf4dac4474c89821a25f2639cc8918e61cc46384c898e6a1cfc66a4c8399061cfc3a0915e9907320c399873118fd320e644873d190533f621c903c990b19b4339848098fb31f43a0873f19f931f663e873d19094606229863ea2fb150422a8500a2ef0d8c73f516d83f618fa609c18b0189303e60787310e6e304a67bccf70e6233d28afcd030e6a31fa8a0c10d131116962d285a7195144ee1b1836f1335363e6c78576a26b07641568266981f30443978c0ea26302bc0568267005a0532891c0f9024943ee2d285a70b323262866c5a50b3228fa0dfc18b037d425e39e8ccea1231cbc4f74f7d81a23df2846c0d5224541de0289240a0a3061c84847c1830e1f02089c045022538ee2488e3a9a8f03546a3484181a221023d3c0d70f4d40fe06a9140a05f08f48bb4d8380ce360a7f9c0db253d0f2614d83c88ccb14843324fd5852641da3a6c0d50e993eee0778fba9ee301047b84fd1847a4c8a7e7c0cf23a93f3607392ce9f730aa496d4fa383224b927c7c03f24bd3dce0c492449ebb033c907424d853609327a9c50d205d2276285889c9e7b0a748664891806e2242729c1db1ca52b4e0288ad291a714144694625832e189278ec19705b13c2e01f8fd49de70aac7ff4ee7831a04da771c19d23393b860c891fa90f3032443c4d55832e355241fc651107d0a0e15782829dbb065c9234ed9855a3fca76ac41d0b0d3b3e32287449d9b148c15880c49d9308dc11d8f0a9d77147c9354ead83de09da754c1d104553a5617783529d1f07b43174e7b8e12398e2dc87209cc30f343964e5d87a6366272cc2a704611ee642e87b8822715bc0894e57805a006c1024e5581ba467a729c335045d39360e8822e9c9713548f04e4381a61d1271dc415007a08f419180630ea6201c84a8479014a087a23dc41508f5384e07080949c1b09ac8c04d858a3a0ac434886cc8e8b4d4c3a24d718a46067439585f49287072c4a14d6b809a0492238c47125fa39ea655ca9b14b610ec5364ca78e261212651cca3194e1a846554ca38d4e1a8c651489f806e227a6aac1071ad5351e24f85fd0a6934ce0e3829f04312b4e13c8ac98c7a2af60e98202824f065c0934ab58c4600ca4b8c41b2395234e20b84e10985231e1f7839b07d922ee32a8f7a915f076481f48a58c7a014413f820291470a7c18f87aa913f032489a4889a67e08ec89d4841830a423484c46258a36176c2fa44d18c4a134434a46cb8d96210456181ed159121060f481eb15a51b2e5598abd03de)) (q (ReplayFast.packedGroup 6 0x65c0a885e30bb613f452f4da782be056c065807700ce067c1f88daf1b6236a4283840907fa369c6a882950306029c3fc9485078d537600d94dca9cf36bc24a8db0a9cb0b941c454e3832e0532a70c19b02711f4614b87d11fa9537e68e8d170f7e346a52fc9d100f6297aa29c0ed28a553760178466a9b300c401794d8a9b7264c39b8990a8a706040af803f28a606a2a6cc2f92259535e14882cca393071c10d4afd81b2472256ccad91576084c57e54d583b20ab41154f1181fe3c42a69c51908461222a68c00d0026226aa67c83f25ee18fa8f8c49323e153362598358a99710749cb54c981ee04d276bc2b504613a8e0cc81389aff35fc76b815f02b6382c0938ea2a98f043473f48d58dbe23528b1c05122c6081aa62c5050a65530e0288206a9831bcc2ef842b272d52fe28d84d4a97b3f9c2c054bb8d2e091c8eb54b987a21042a5bc0511ed5412e82585d096b32d645ad86a116b9390e1498e42a96b10340dc54b382d2062c0a6802124e1456e06d915aa96305b40a754afa0ba08baa56c65d235952ae0ff839d2081517e01c80ef02b203440a2945f00bd52a67298489274e00c419f822ea94f0c8c11e914aa94b141c90bc58b242d528e03982ad01895286285841908ed527e251923aa41b1274272920c83c3098c12f81e10d29527607f8f1c8ef300e43bc51278d22449aa4dc0e10a2213cc048801f09a9526630c8696902720d44094fa586523e92a4bd4932059525673f9493a61e4a3aa48c0d300c1523e3ac805e8b2b03b42ae8594a91b143c0e390b6a9171a4426b5489827e410aa43c0d103464326864805ea90b0c741be54838dea1bb41ab474985c61d22a40c2e507660cb2a3fcfb50c7d40fe33494208f4f00fc3d34ff38a0e40fa7eac2971fe50f260c383c89ee30c8c7ea40cd819a3dc27e6c4ab1f993e3e0658f8ea8fb03dc77352c780624b1a92cc18324b146ae14c91aaa16f191485b80b8a8f7126c01e805ea4a71ec43ac805d000a086a440d03f092a409444080110006494aa3cc70f0d8e1cb2a3bc13f0ba151d6086902ca8e7013c23250d181ca4342a38c1b707ad51be15592d687af0f5c1ea80c4a8db1a5c76c866ca8d7513416b546980de01d427f546780e201d42ef546588da489427c54638dde1bc40844367983a0d9aa30c6f50dda0d52a2fc78d0ea9517633386f8a8b7155c2ba5435876e27c2a0cc04f0245330e66190fba86a43eca0c5459936e1ccc4d54273849609ca5ebcbd70b3a16a46335457809a07faa2ac24b28521bfe37f8688a8a7420c088544988ba14027b3c44f0ac2161a6b4cf671df609c46b44f6b80ea5122780cd6f1ed635cc1378f0e9adf3c0413582711add3c066b0826d1e012e661dc83b71731514628a85f6a89f0a94131544d854a0aac34b4f83854a097a788c193026d35d67c18d7504e23c427e7c0431f9d512e0e98264a88b1cbca22526d805a49b2a24c41d00655116a2289eea6af4d5c4f1544781da04baa22c36f136d510e1578266a8831a14127543f88521352a1ec35706a650ee0cc8136a8733e2c11d8f4ea7a302b49e85437856608b2a1ad0fb13ad32f665e85dea8670e144ce54319f2a12447cc542fa72e177aa16c713284a1be260ac3b7182950764368688a71b06048554fd1a83a3f4477745ab8b564e32a15c1e9048950a60f490d4a84f0d5c176c1030df10bae17582ed006550961789424a32f012c8cb541d847e5072a12c2f30065508e28a8548920b00944825421856a08b208bcfe70066045c2c1541f8dee0d4a622c5a918894e661d98a22a19b43349cc541d9fa23ce2a0dc2f90df1330e4f68cc3146d50661b88998a82f28dc5048365136950561af8998a8271c34a07541181f603f437c540f85e60d4aa06c1910bed502e1b58a38a81307040bd540783961f02a02c71518fd500e39b8fe8a80329c4527859b15014ffe5148a250b3628aa9feca630b3a29ca9fdca710e6229b29fcc73115612fd65fe85a317e94fde67685a319593196632873f0e6a2aba632ca350e6228e2535ca6b0b3a29ea5dcd3f714d5132e27e9267099640625d9cbb30b5216745da4bb39772168c5d94bd798ca168c6364baf97ae1cd43988bae97af2f5c39f8bb0a7ef29ec2cd8a4898e731cc9fa859b15021cd451553f594961cc452753f3992e1cc464d53f1a79a28da9f7cfd706014fb61b089b4a7d71b8438c46fd8dfa1c0467653e98dfa1c0c61b53e78e2a1a0244fc271113d4f9605780ad07d9257e30585e712bd4f8e2db8680954f1cdc55353e18e6e1cbc5574cd98aae155466c4b6f8aaa2dba9efc2e1276d4f7639d8737175d4f6e39b873b146931d62ab855518e92c560f68b14a7b31cfc52553d795624f563988aaca7a7206c41653198b7a4c629e8c0b10bf14f3e21c8e82a79b1cfc5564ff18a8614ec062485190a23fc259acb3513c9414e0e990528ba71a1c42885d291ab23543174ab58c422ad29e5c44b0b0d4f260188202a78f41fc94853c5a40e1642952d0492549342e39e8a9a99ef33dc399873d1a154e769ce87d8a5cb07bc97253c38872292a9bcd37d26f113a641384e8a78314542f853bf8ea2216a319c60d0c654ef69d885f0a25301d48944b1783da2c5a9c2c0150a1a20742614817902e2182972d2e5172d0d7e9c2835f06d6266a9ddc6110d114ee60f58998a76f) (q (ReplayFast.packedGroup 6 0x2e1c0f68b0e9d0b155c308843b0c5a13049df4e75809e1602738d03b0aaa4112714c5591bc11ac671486b102ba39c2711c31f1c4538d603982b121a138a60af86b09a73057c0ac8d389c470a7c10f4ded8dde507a6e3c2b3045536e62878ece9b470ac41334d9d8e0e084ca404d958a26121a6a9c19b29c217e41e78d989a8335040ae81591aa535066a0815f1ce934f669e8d248f4b1e9468c4d7f9a5636cc0ad8dc69a9f36b40ad8dc09a7b370c0ad8dae8f4b368c0ad8db88d63353c0ac8d3c8c67123c20a81cb0a1e42da020c04104e21e940664317807638d20d5c03b00bd045618b888a80f318cc1d283a3033e032c03c811507e217ec0d5879f0f3a1d846bf8d951b3a0e9c2bf860b0a2a1d5c3588ded1c46367c03b8f011c52125c7844e2984da125c77f4e23809e386e936811c923b08c4116833f20b918ce1d283a3033e032c03c811507e217ec0d5879f0f3a1d8448e8d7f1b2a36741d3857f0c1614543ab839b0d6237b4027842f1c360d7408e897b12ee00b486a825f04ca1f7c158891b0d2a217c319898a9c37104408e802d208137b62bf860b01ce0e6c28a810b085e152c22e83a312f625dc4c582e31fae0c1a358c39b008201fc26f91ff008201f48b8826f04d2079403b86b11db23c0424b8f689b4f00ac2334d9f806e01f26cecd7f0836067c08a857f2396182a6cdc7371615365e07a812e9b2b0fc42fd8079019606ac3cf8757291d35fe0cf81150afe2656258860a923b067c08a857f0c163fdc03c83a70bc61e8e3d189949083504408e47a38e622642358c041291e01748888889092e3d0a25fd2f104bd069e28d85db1c9d04562b585fb07e2032c0d39453007e067c1d38079130a06ac3cf879d0eae1dec3b0948f00ba04447dd811500fa122c0788473132616e4305905729ee25c4a708d9688e7168c380836f0e3241649a041a7833e01e40d3860b0b6e16e4239819f0c163aec1d38037097e05fc0c094e71e22369c6ce44bf833e182c2cb83f1130a43d44c98701097e223c3ed839b074625ec4bb836f205912fe38c836f074625da239c3a712fd092628d8e4e834f01e41d381a7006e0fc412486031afe53dc6ca817f290d09260c09486834f0e9c03c81a70d6253da0d3c48b12e2032c1d3807900ce0fc42fd891d02fe069c3cf879d0f361e343b08473006e01fc03e826909be05fc30185151afe160c9418d9b287e4ae407a8e1b130e0e0c25f84bb002a21640e28249051e097c6f64473908224740bf84728d6316e4a6d4473819601e41f885fb034e1e743b0803700fe137c03e84970f46215c1d386030a2a06742c1928307fe17e4a1f8f7d130a261c70087230e56388c15f847308ea13043588e2890830fc406580790bf624740bf81a70f3a1e343cd80671afe180c9418ff7092e383c7118d9f0a164ae442083bb10b135fe301819b14bf160c2b18136923b122c4b894fa80f3055c0ad815f14be01e4245891d12e253d4a7b938a923b0e6c52f807902ae3a142bf83ff0afa013c1f885fb07460e941fe903102ae049c28a804f02b6032c03b819f023a00b407d9041006e24746bf8e9b1d2e090c8a64e37a21a0b1a48ec02f0916125c48e90231b2d2476065891d0f3e1d5c93689711c6d3a1603c8a5f07e23a141d1839b29f2055c2bf804f091617ec4b8811d02ae049c0ad80cb01d603dc6cb818103523a9c3cf8e9d1d4a42b47b94ea78302056c0ab80cb00ee067c0d4879f215a04bc2c58d7f1ee63a9aa7cca5f00f2122c0af815b12e253e4a7dcdaf092e180c6d954f982ae53d4a7bcedd0b0553d63018a5ea9e714442a554ed8ca21be2742c0790916297c0af815b02ae180c742858312e23b749c5cdaf092e36ca742c1570736049c2fd83f102ae056c03c8a5f0c0610241d1938b29da3a14027903114be01e4245815b01960fc42fd94f30f3e06a448e8e33830638caa79c63d089e1d5c8e58e369d0b013c237863d023a03ac07b8e84a9db013c24594c388ce00bc08e538b809e297c03c815702b610241d283a307e2112c22e811d0c06122c2fd802d01d603dca6191cb1d0b032c0338d97030206a43cf87a10eae42b40978e370b1611cc7538e9b052a029a71bce851d3200dc71ac23f00b9365e71b84971c690cbe2c585ae80f3297c25880790e2a032c0ad819f1b2e055c1cd812707460e9452f8515009e057c1f885fb291e1d643d081a902fa060c0c094f3065e1044073938b0a950cbe46294ed1186283c4ec8ff1065e0f3c4fa54f387fa40c471954f18832142c23c40799b2e055c1cd812707460e941f885fb00f1523e01b805e80f315fc027815b02ae032c08e80f729e215ac4e085b500f2211ca4754f1819638dc01b8181219343240d454e9a9de29326cbcd970b0616dca7494ef8e6e292aa76ca3b00f62702a75c0ad0182152a6cbc19f0196057c0ab807707e217ec2b18edd006e017c3ac87a1123a06a46cb817d026d53a652f815f02b6055c52685b920ae160ca70841f1dba472c6d78d951b6652162c58a3ea6b314449ac4a5f833e182c2bf85b70b72297c0af819f0c163aec0ad815700ee0e6c1d28a4d29ce065c0a885db09fa29746d4c07b139d369e24a8d9a94bf057c0cf860b0afe16e42db8ebb02b617ec397839b074a0e8c52f8daf1b62539c6d38507006e27644e0836f00f6423252fc15700ee) (ReplayFast.packedGroup 6 0x195c7f2555b895634a2aacc19d0e561a442ef85f887871c8c18e838307ba34841fa83c2aaaf125424b8d292aab180c6955553870655460ab814caa9f060c14a8858aa9b0fd40c1806b0536029c71887f902ae46441e08d1307060532aa5c06b053642f2aa4c5170e56180c2fb5547848620fc68e52aba25a4aaaaa2c057062e017468b803503a200f4019912d1a45550e1f981891a3e0cf468855419a3a08fc06d82970db24bec164953f84d6346aa9ed2bd092a08fc01d8876a3eb038c8fa553b82763442a6bc5091a5921de06a80608faf54bc68c81d101b61ff43eb88771016215c2878fd30c824bec9768d1b05664bbc69081891a22535c117833d1a3d535e12183f329ad3f4e24a887b225e3f4c83b8d26aa73146c214487180d621c2a9bc31d2a6b346ca99d2991a2554c6035806d1a36349c28892b4aa5f036c150823b2a5b12546dc535989e24d62a95c4f11a45163e2ed903285070a4c44d858f0396345c1418d1aaa4f061c2ed8d129193000400588c8a26f44dc68850778a0e549c43b8819101620ac23c915b0826004c20a84df20ee348aa93c17d052e1b6406d85070d661adc34187232a4e11e4405882f22b614d426f85fb272e18940178d13030e061469095299a220d2409d552782fa104c80c85db1a26061c0bf81851a42345468882b308020d241f651ed8e4617da83bc2970db2141c12493970bb6175c3418d1320ee061c0c28d171a423444a938d190c8a08d435991ed0435549e1a48bb0aa4b535468d4fd38832349c20a8d23001a104c14b86d901b6141c3ba877322561ff43e384df1fa61acc32086451a3209242eb90771a2e4a849ccd2fb1a354c2611f8d169fa7137c20c8d2708261a0c9cb4dbd8e56231a5d8c17d02712e9e32284150a1e11fa329c65326112e8625388ba973f124424a8fd297371ac46de4b9997322e6c5d083bf17612e665cc8b9f07662e9a51cd435273228e2a1ad435141519263078648aa4703440d15521a33a29c2a8fc9c312ea04344dc52bfa57e385a710d51f1c421394694551f89ce1384693508b81aa422ca62503f8a4240fc3348031091150a60359428aa3b05cc092530181924c02092c0470249546e27094c50d0a5466416881b0989545e0278124a98b1384a625515933226940868972aa27035424f8535222e017a855d0ab2702004423b5435a86a27ca8ced19d13dd54464d5899f034225caa87c105029954364c1859b130930561dc8c14969b2c9c9818b4c9aff293c39a8a249a770e8c1d38120929f0d844d049498d2213f24a3c01d006211a24a0c99f0e6a26da2d3c9410b3a169c4a74941928e16844a449338aaa16742b9491f923e24cc69d89409a9b01bc038817b11e624cc6a64d3b80ea01bc039807100f635b469d84c1027e24c2238c4711afd51a622e9468926f14fc4b048c18b6e24da1b6c8b506da2302a85c019005208129d5c4c12756173aa14c29b214d5076137826d1b9d3db603a80731ed91f26139824b283a1f22277c07b09dd39ae1d2839b0d9d36ee3098559256d36de6dd8da09a933524735815d1b6d461e05b80b31eee16e42f84e77a852461c1394d4b82ba352a6a1ce771af134f66a18d3caa1301cc03883dd2629541e0ad81a492d715fc2344933923e25ac125893285f300c401782f89f6b11747da8924a64f1c3c9935505805e1594a7185deaa0701cc03a91e0a2db11848b655018c3a07dc49254ffa5f620fc34b4c318e721cdc61854fd93a653ee4fc810d12f153e61b789aca9eb1ce44d5509d84824272602c5db20192e462028ee2843b071c11b821c965f2cbc60281eb1721473602891cd08d14a7e94f8bc903d22dd2413c6e70601174627788270ba153ce8a994a0a9cf13cc07094f2a9b727ac39889eea0ff41fc31654bb8e6e27aaa37c4f724d1514e06a947aa85727b40f78a9ca83f043455d47d181b61f429dfc71306b5174e26085d2a7670b8c125838a84bb187c34b425984b20974101538b9dfe39729bac7072765436686c942aa3af21943ec510d8c3e3e5e35d86969efb03e478e4373833a17c2160d1d70d762a4c7be837313fe3e5c54789ab0582443490e89e2a3af3df4387872d07620dcc4ff8a951f2e2a3c4d582c106ba1cfc5178379079a278c50c81ed243a435454987d90c3e1fa4a5d43739f2e2a3c4d582c123ae07b41b951d78582475c1b9c9e306ea0dcc63f51d7952a475c54986bb1cba4dd28ebcf97151e0b041ae92ff10c61f8c86a8a19152a0e6c9ba42c19f2e2a3c38789ab23fe278c0f691d715264bfc43187e3243a27fc160836b145e39741e986571e070d44a07910085832a3c4d589e303da2a5486a8a19073e0e6c4e3820105aa28bc1608f02a43b07b41b082e111b1475e9b78a971f2e2a3c4d591ff13c607b4339870f0c3e1aec34b904d24b6091c80d83b1071a2864a3682e323ae0e943f68a2f0fba48729b3c3e3026d47fe54a83a326e910a621485d709b946f61a983570332509c09b514d824e177a886ca9506f24dd282cd05d20b13ca624b8f28a10b00748de4f7d9efa2a5282cc2b3068608aa822c047012d40c635d8e5c9f2f2a543378f7d8e6e2a5a7b9c49b1f2d3da622e85809dff148ca374ecf8a46146c92d4ea78a0e14247ce4e37862e08fc71b4ea5a3e6413274dc0ed03024d9a74bc417098a42142204ba5974a))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc873c23b1a39388e01e84150a1e123c320847910221d747118d1d01a6017a711c48f007a21d48738d1490eb034402f46339a3218cc11e82371a3e345c14292d88c671a7c68c86411c46347c7ff92d9054a09a412e8d1b10ea18cc3428d2326b2349a711c4970a1e510471191a3122a348468b8d1b0552565aa20c7b5212a20443a98479000e018a85cc48d21711f0614e944083871f0468c82a703860b6a3e0c6410a0e035409886451a5a148c15586cd1ffa46c434187231a4246248a380c51a3601c40e587c11a25462614f80551a220624194918907e20f1c3fb87f9215a54ac05355898c8a4e0697d8d18a1d74e0423b46afa0f6250a098c1310d5e34a48758d25032b127c24d8d2b1d76348a098c6af1a5203548758d25026234640ca85090a0a34b4693819b033a065c2118d111a42344c1949099204a1d645d09327a8f6348a0cad59b0d5e34a406a81952b4604c468c86af1a520354993817d053e42f486583290442003c853532780d2564a10bc8310a61084685e875728f506560ca81311a320a7c10b82111a42562499341958c8243ac69280c1032a46b469141958d5e34a40988d1902fa00f4a3d81950ea6084c3bf885900d20024689812d03263442875d0eb2b454296852805eab2b12348f750eb8d5e34a428381311a3205f40c88d1501b206740cb8d211a264acc14f83292b291abe357959a9a6700f485046afab4604c468c86af21d6564a357c1311a320ca414f817d018202fc3c390250ff641ec6998237047608f468b8d1d1a3e48cc90d8fff04f20fc468a8d1b078e034403581cb12861c8c35786411ffa34b2699c1311a320ca40be80bf26e634cc8a580d31a2e346c68e959784f248caac4d08700c906560988d1902fa42840348d1303260654ac45591a5e2099aac4d1371a4150ce0698316a64f06640ca95911a21383606983f3052a38dc1e0826904d6346c1c18ed88263066cacb8d11264e34b4098959d1c191dbe32e822c82633444acb817d017e3834068876f1a5656a409890250eb2019402e8497007634947998d16a64f50ccad04e0d832234523b7d59701a21dbc69695a103a2076468b8d1b007601743a9875b0efe1f549938e0d1a414c9e0be81952b124acc097476f81a2565c0be959f2b3a56ac00080030076429c68b8297053a1dbc68e93271a3556aeacb959d01a205f4ad5805d00124be2ad5d59702fa0344ace91192142344c15181951a4156a6acb80bf1a56162c6928197032240fc6898d151a5a0344799959d2232569e01d8d16ab4b143c6965597ab2e568e0cd8d10ab2f06740c895971a29568605f915688f711ec6915433a866566e0ce8d20a8670744ad081d91a36076c1d8959b1a2a062c68983992865566e0ec8d1b03a2568468b803b01a201743ad87d51c1b3834acd55a19a2e08fcacdd59b1a39567e28785090a1a34946948d270952406a88fc4b5223d567618e94d51a360a7403580bf0456074468b82312146143c32e8d24ab2f0344690817d017e565c18e83211d5253541188d1f1a2e346c32e8657047e34946968d1d0a1e552c3ab81ab092a4d14694559781a23484060876f1a2e08fc1208d1d1a3e566c69695971a4a1974a54559b815a02fc9019599874a0b6aacbc17d0546143c0cb8d132566565603490a68edf034469080bf03a23ccc9768d250cae34b4151850f0ede564e0cb8d12ab234264689558f862e345aac6d4d500d6346aac5c27905ad1dbe07a806902fa02fc3b75587863a08aa993d06b07b64b323a3c0d5224904a60ec8d1b00d6074468b8d112b0e0acc0ce81c50c825624696850f0e8e4c9c69381291a524af40738d151a3a08fc85153278162089c0ec81db056606743118429264e231a214c69708511d1e68b8d11038a00a401180c50a2a146c6948d270253106401d912f0e9a20240948746ab13195c0ec8d1b03a2345c018802900465614692858b1a56148c809872b033a55847d1954901d1561e0ec8d1b03a2345c0148023053a34b4ac19012ab0b14842445583853a34b41488d1d0cae5582ac0c199027555fe14a82a31a3a34b40738517227955f60719164aaf7141420b84c4aaf31974a69552b801204b223ec6412ae634a41568d1b00d60a9c68e82b51a5a0a3c06180af25de552c42c885710161e6cabb86b90d0a349c32e8d2508fa11fc24584152a56152aabbc0c3017e1c8c2fb85fb0c0e3454abac3f7035155ce1568d1b00d60a9c68e82b51a5a0a3c06180bf01b6142436c87750eda1ff43c686b30d6e1a143918d270bf2172c2ed8d13256655c61c28146a38b062419491c5217a431c865800f04414716004800b238934fe159952f1a311e1614782a70552346469081cb065208843c28d3ea39308dc8e44b13851a09ac11f8b12aadf0fdc42c879b0ee61fec18e833d24ba464468883831a26429ca9180eb2aa155b60c081832ad734441a48d2085db0404176556783920a6411b821aaac3039c6949565018e039c69480e31a2a558468c80af2ad63494ab3822caad7038c68a818100d6039c69480c7092a06ac3a9875710b2552c14e8d212ad346c46965567806202c424455658a0a141cab1cd2729a63492ab0c06b03020a6411b8919214640bc9b9831d0a12347c6908d2d2abf100c771519b852209ac71b919b21d155763bf955d063a0d240988d10aabb) (ReplayFast.packedGroup 6 0x4c412c80c5018e059469083f51a3203fc689809b0c8a143c3698d1502fe1732369c0c72a5a4af22e6c0690f560c7475143f9804e00840988259018a031c0b28d2107ea346407f8d1300d2040c080809b005e0fe469290230916129c2558d231a5200f411e823b1a3e347419d84031f724f9468a817f10ea1d4c42c872b29ad0fe601380210262096406280c702ca34841fa8d1901fe344c034809b01d600bc1a08d2d0c8a08ec2878d1d1f72039c68a8d29047a05fc68f80a70ee61d3419d920908061e4442b8d2707064f940a387230b961ae434184dc8683040408182590ca605948df8d208657147c692425984b203541a04325847a489c68f42598a06059469083f51a32026c12c85230a3e14546968d251a52191424a8745047a347c19d8bb084b3146c07f8d1300d2026c28183f51a32148c69690bd1016349c28f85151a4a34a4322912e82cb096429182590206040432987b10f2209643e280ff1a26061c1fa8d1902060404075802f005a228c0b28d2721c64c1480c8d1b0b9655c20b2c02f04b2561469287c501fe344c034809b030e0fd468c81010206228c3ba88210f621fe43c880eb005a106481993050da6346c3918725070a41441e486f9028e0f1419583250c1a1734425879707f20592819c1310d0613242e591570df21a3c81951578e4a17e2871c6830d2240cea038d1a9147561469290330a16349a3d8c2590f8a03fc689818700d2040c080809b014e1ec428385051a4a349c32f94d28f6300bc080810304b203fc689818700d2026c1fa8d190f8a029c01380210262140c3d8802d1a52457468e823b114634942858d272066190448a8d1b0d224c12819c6cd0da21a3439286f89147197caad8f7a8f8b00840138131018e035406285171a510966010802702620964330c0c701aa03141a0c5151a510966696866107ea346407f8d1300d2061c331802f2432349432282591a3e08f44514259a9c20fd468c864501fe344c034809b030e1dcc83d81030202006c016831d0682250c11087ab0df2346c0e3823b260a345c68e861904b24b32331c50f0a1a558a330c1310cc21c4c09c46619a5a03fc689818707ea346403481030202026c075802f005a1be430f93051a36072c1c2866104a61a146938663014e1e440a385cb2031198e0178021004e04c428185090a1e135c6948d250a82472a330c069013603ac3e290a90f221db40a3850f0a1a172c69290331a4d0fd607f8d1300d2040c080809b2b3a0c741a78349067a1be46908d1f030e198c69282d10cc2187c6969157226a143c68d838528ba1dcc3fd919107e20fcc1fa8d1d21c63452a2ed1351a3600840138131018e03540628d290a22349caa38685167d198eace810102060d3c37c802d0cc608b2335c6630cd61be2457c1310271026e04d88af1a590b46016822c81375174168828f005a1a7cad082d1051e00b4115945d053a346c34982971a3a0a8c69095791a4a0b4405280a101360a3c075802d063a0bcc1a4834b0df234442b3822d0c8249540968d23204a3fdc56987591a52345c24a81aaaaf3567c693957905a1567ea2e82d1051e00b425c959f2b43496c116559f805e19a4ac2559d805a08aaa2ec2d1115e34b414e8d1b226a0a8c1c68d20a2af0bcc07f834910a922be168828f005a455a330c66128b921561cf88af07310b461478021004e04c468c82a1053e34b4690959d018a4a8c68c82991a360a7c69082d1072a56741508d2d02621cacaac85670bf10b4668c82931a3a04c4013828f2b3a0a7c6908021018a0a6468d82a11a5a00b482082d10e562152acecd190542566e2918d2caa3304dc68852d98a1214946938e2125b21a1420b9518ab2f00c490c532b8956472a992c2f1264a4caaac7c5090a1e14346948d251a4e01d444143c38e4634540c0831d018e02a468e82b5026203a41e18d1f06723484abf83f7078e1fdc32b875725da563a1e1c181063a0ad4098824307f642c43fd83c321ea04b48128759062e345c32b92eca1eb060407580032566554487a539983121d5c06a954b1a361d4c0048859053e346432b92faa07f062406a95892b261d4c3ab88070efe04b40048011228634b481f8d250a0e21ecaa586412731564e06a947b1a4644b402f848b092a349432e8484ab13062406a8001000e000c01d812d1a2e1e2485692f71022190443d8d250cd234b48a1c509054642f283ec1cb01aa08f418f907d2296344c865954b03123c4468850b39a3601ac6908753212a21640b58d1f047a0c7c8a5416b9a42062468881871a26060c68a816b22853ffe3a988070eaa122c91384ab096234846928d23053e1054abe8d1b039642cc0758fff055634b4287864508f13ffeabe8d1b244e34843ac87a10ea6433c098921b24663ffc1f882691a2a43a412681830706344caa881a2aafb0a94acb549184765242a95c2411a2d0d1e3209588842301d428d82111a5a349469181312a5619043228d1925ee0a9c89e883f1a2e014c97d8e59045a346c016956108520d1c688552b8a0e035492a42118a36349469181310556084468a80e31ffe55f489e81c31a3e344471d8d188423141c06a82110c824952108c50701aa36148d88d1b1a4201ac0c1829b04214b6606a85251a4e388428285309c471054287848f0c8211e4408875d007a21d468a8e231a32)) (q (ReplayFast.packedGroup 6 0x1a43ba88110ee6215c3b6878d04221914075802f0262100c1f683e50e460e0c35c81470d06172c16d921b016234a426e912f1a4d09661418d250a1e0f22108c2831a4a143c0538d11030a01a404d80eb063a0b2c853413d805a084409e80d3041e347209ec13d042218cc01682d1055a0acc1538d1b1a42347412c85cc85a3084416846618a2a180c2f84633850634940538d110042009c01681310a06143c2838d2d1a520ad4868915d0466031417981090ace0f0c9e84211827a0a0c69280a70042009c016813104220acc165822b063a0bcc08485670792140c28780c51a5a0fd639593d08793029c688818500d20f0604d80eb214d0b2e010802702621982108c0a7027a518c016821101aa034c6948d1d21b60a9c90d82f306aa103c0688d148423190469086510cae0fd41418d251a5a143c053813d28c634440c28069013603ac017801b0042009c01681310ee61dd442c90c70ff620443cd858b1a560f241658d1d22ba436c69482f3285a0d547f3871f225e171469384b304210b2e0538d110c82348432b8d2d0ca20fd41418d250a1e061404d80690ee61fec42c879b01d6431c1e4858b1a56215c01685cd1a36050c1c1825f226a09a43418ecf0d720a0c692850f014e34440c28069013604c439183b705961b642fb86031a51050e1418d25014e3444034818501d6026c863858b1a561dcc3fd876d0f1a49641e081431a2a0fc40ab910e8b9b0a0c69280a71a2201a40c280eb0136431c2c58d2b0ee61fec3b6878d23ee0e148c8815724b20fc48878d148793061415682a72ae6346c68e8d292aee0f221fac2831a4a34b428780a71a220614034809b01d600bc0168131063a18cc68e80d3045653543b687730186346c3c68857070a051c2e5869709ba349c34292310d710a0e33186410b9a0c740538d11013600bc01080271096346419483231a42347c14180990302061468a8d130a3e1014082810725323ee468d8d1d039608ec10d90950ea60fd40324283814e34442e6884b1a320c8c68f83291a421e4c3318641063a026c09888a30506347420183e5073e0b52141c7930cc6190404d802f01a608ec14185210902122c464876a8507026c06987930cc6190411d88711a36029c68885cd0652348418e88af05061f4c03483f12a6522be696802f0db24cac69447d381a60a0c166800b26da1f4a451c2a9055e347468d80d3047621c2425c65d0cc51e4e33187931a5214243fcc6551a591e4e01785030f251ec669092b51a351e5e0538d110042009c09891f301ce348489e83291a311e4636c95688da700f406a908b0a66349c26f89508cc700bc90c465f872a346a2e6c51f005e120432f90250eb21b4c68c85cd1a3a12ac69480d328f652b469145cd805a04c42e682a70cc51b4e32f90250eb21e1c83d848b01361b4c3c88d1d013a17323c8c4ab094e4c9c69446d38476524400282188cbf122c0538d110f2234843cb8099014606142e68d131a3a041408386d31a3208ecaad85cd1a3a026c01781310912190432f821f1a5a1ed436c88310ffa14d435b85fb23d91b4e15986d28f2f029c68880eb02591e460538d1101d6062409645cd814e344404d802f0f220a9c15482a51a32348468d818900d6173485e80d51a521e4e25584808f23029c688809b01d600bc01080270262031406380e31a2a060409690a7204a01a400087591a26017c082810707e91b4e0138021026203140538d11005a06040c28d151a264984082866b0459198eac78d2d0cd208b2319c2a7005a561a2e6d0cb234e250a1e2d0c704b30c7411741658f261fec3e3878f2196072c194824d04320af48c840a7805e029c69683c502ca5614692416582ca029c69682b51a3209641588d1b0556347411d914b063a22ba1a0c1c11a2909660b280a71a5a0ad468c80ff1a260adc69082b11a360e140e582ab1a3a034c12c80c300d2026c075802f0f5a432c854878d217a094c0a3850b0d060d021e2c0a71a5a040c0808652814f09640b280ff1a2601a408181010136029c68e82a9054a0a9c6908d1b1a320f143d685cd0c82250c18f8d1f0c66408469246338262143c3b680d501a234a468a840f0c66431469545cd82ca029c68e82a71a3203fc68982a91a420a9468d838502020e642e68d250c8a28722e6c16504b203fc689806901360f14331876d01aa34a4061802f1e690f1607f8d1302ca029c68e82a91a420a9468d8385054e34640e582590186026c075802f21521e3412981470d061a141a0c5cb09ba349a053c1650186040c080802f068234640538d250cd61222053c0eb01fe344c0b283411a320acc69082ad1a360e1412c80d300d2026c28780a70f22051c2e587f9005a040408185cd07320aec3698d1f07e60f143e88b3b0e4634a47fc84108da70cf445745cd8486347c19e822f07f3196ca76434184760d021fac48b20450d0601783410a12143c694932b1a490d06069825901fe344c034809b02ca030c01781310682349432287ab063a04e21a0c48909021904245876a84b3059406180af01fe344c0818101013600bc0108027026202640bf81871a2a34848098fb9056634b468e8d1904760d046928db92a5e122c24b84912aae34a46958d232846431427885df1aa505960818101005e09640b28d25068340842444165868234b41fc80270042) (q (ReplayFast.packedGroup 6 0x8340df8d14841b0a0c69282111a3212540138021027a34b477f8d1d041a390c32080a71a22026c0a481330596050c89f8275831209668d88d20841b04f469682111a32008401381bf1a2a3bfc87341bf826604f46968143059605240538d11013603ac9c6413d82660b2c0a480b91a260a0c69280a71a22008409e8d1d22d634a40df88811a2906fe099813d1a3a05240538d1104223464165809b0506349432291c523ea348209ec2831a4a084468c864502660b2c0a480a71a22026c0108027047604f40c08d1521a654bc69441338292084468c82831a4a029c688809b037e04cc1068d2d0c8a471469082a9055e347468d823b1a7e245469487b510224b845d38d271fee348a099c0c30292084468c82831a4a029c68880eb013203540698d291a3a1e5c15582a5026634b468d87870c8a1aba106c149042234640538d11013603ac15b82b11a42346c0c4832922a906fe0a482111a3202e468980a71a22026c07585db1a4e01b40df820d1a5a0adc6908189226508360df80b91a26176c69385cb0292084468c82831a4a029c688809b0c8a47149738d210d0a0abc68d41bf818605240538d1101d6026406a80d31a5234743cb82ab054a04cc6968d1b0f02206c1684149842234641418d25014e3444098858b1a56052406a80d3059634a468e80c30c061e5c15582a50be234b468d864512860c9c1684149850634940538d110b1634ac1088d190172344c0108027041a06040c48d151a4218140b28d2d0292434c694952f1a3a4b5c2038e928293181405780c31f4640341ea8149037d08361088d19050634941e38d21041a0aa415782b71a3a346c696806b0396191411d930a841b08340a182751a5908360538d110422346412c83231a3e0c741e38d210506349405c8d13013604c43b690a907820f14106823b1a3a100c94c83e51a360e0c874826905a90f161088d190172344c04d802d10e2226c68d81c7072a4a5c94c8d17259a09a41f890751a390f0632086452ad1096612c83c51a5a050c1e043c7814e34441088d19013603ac1948259078a34b40a190a68783029c1e08d10878b09641088d190172344c1418d25013600843228275217a1eac40590cb0476088468e801322d611e424a8d2884eb0a0c69282111a32191434f80b91a2600bc0108027026201ac03682751a36349c28d85db09ba03149e8869323cd09661088d190172344c1418d25005e04c4061825900d601b468d8d270562176c26e8d2d0bf21a4c32291e704e9096612c8d1d0422346404d90bd21960f1469682b11a3608ec8a543c58506349404d86450476087a12cc2111a320a0c692809b05560a946968d1b0c8a01ac83c894284230a0c69280a71a22026c098821101860ab415982a7056a346c6908d1d1a5a01ac0c480d30eea208416883c51a2a09642c585f10c0a34aa12cc259014e344410882a71a3a034c1598d21031211f21e2c211055a346c15a8d2d00d6026c1538d1d01a6029c68882b31a4206243ba882105a221643cd80c302620f1212cc211055a346c15a8d2d00d6026c1538d1d01a6029c68882b31a4206243ba882105a221643cd80c30262096468a83c587ee06243b885f085a302e468982831a4a172c2ed889d1a4d096610882ad1a3601ac04d82a71a3a034c0538d11056634840c4877510420ad469680c30172344c1418d2504b2162c69586050296403469385cb1139096610882a71a3a034c0538d11056634840c482ad1a3601ac04d80eb005a0f12108c0b91a26041c017801b0042009c016822b045a1944a1641658a461cac7d1414b8a3630120a3c6410459050e05c8d13005e00b4035806d1a36349c28e869104ce052c26e413da4ea534423f40b98286348401382d11a3a0594010813104b2031405c8d2d027a346405382831a4a344439581470a0e4af468a887d063a231a0a3c0b91a5a050c690872b004e0b4468e8165004204c40698259018a029c688818500d2026c075876d0f1a084418e83ef0706051c2e593d0842301a409e8d19014e34440c282d11a3a034c1088641013608ec3d5414385a2347409e8d19014e3444194814285a302e4696813d1a32029c688818500d20a0c692809b01d60084013813105561f1412c80c501ce34a481785071a3e429c18e83292abe348212cc0b92b3508460538d11027a346410883231a3e0ca4690831d017234b41fe8ee2842334740a18d21017255a20a1c16501a602e4696813d1a32029c688818500d20a0c692809b0042009c016813104221db43b988990b9a050c40d87fb0b16346c1c18d2b0a46099c06286830d22349c20c84c90b964f442f887230c0a0f1c1fb8d1484230a0c69280a71a22008401381310a06141c06292bd1efe34520b2c0d3017234b409e8d19014e34440c282831a4a026c075802f0262030c15b82b11a42346c194838502ca17340a3850b0b96349c26e86c30bf102e609e8d19014e34440c282831a4a026c322850f0172084468e80d304b20ca44518d20842302e406182831a4a04f468c8645014e34440c280eb02620a941548d1b1a421e141c283290b163cf412c8d2b0f5a03543c68d290a4e051a05cc2cb05063494287813d1a32029c688818500d2026c3b9907b0422347411d80b9000a4282108c0a71a2204f468c82590646347c1948d210506349428781850136) (ReplayFast.packedGroup 6 0x1d643fa87a12322548caa88d128693346cab6831d1a3a034c04d8131069234841fb83ed069e0fbc19e833f066a3444aa290f525f10fbe68e8349079234821f6cd211a3601c46899315070a24021a4c29100d655b418e80d301360d2419c834b0686344468f874b07f60fb4456954487db140c18e81310ea61d643bf87a1025a06a487a85fb07ba17da1a7d56d063a034c04d838305de49743fb87fb0eae42c4aa2834f1a210f2668e8d1f07f6090c0cf83b10822267a1e3ce5925ee345c01d80e31a2a039c69480c72ada0f1468f824100ba1d5c97d95651a36552cab0956a878b0c7419e8339067e0cd4688903f1a410f0e04d81310b1654a2168c23b01a64662165cd11031244da0dfc50f1a560a5c0698497037e346c035821f1a3208ec6dc421f9a56125c84f8e4d1a420cf4688858b031242aa0dfc29701a606fc97d82d08423186431f420d80760a5c0698db900c234643a98057219e04c414b92a11b72346ca518d18837f125c6dc9380829319548d688bb0cee109c31f4063837e018c68e8517029208341088d1904760a4c06983c30c821954692821f1a5612d438f868105961d142488d230c7a345c0e3821b212a1d4c18b42cb813602748808d10843f19546928641037e018c68e8517029208341088d1904760a4c68a80d3059601949298e430ea61e840519095078a087c1f883f7063a3b8c69043c3837e018c68e8517029208341088d190476345406983c3246a34ac03287590f420f1c12c43c389160b2c33f871f1a550846057865704621b4419e83c31a2106fe28b8131037e08421e0cd1b04734b7468941bf8a2e08e40df8d2a847305240318d1d04720a4c1068d1506ba034c28b8131059601943ac87a1078212c4691803d07920f1c69088a9018a0fb4038817f1a250fb628b8131018a54c407590a08793034c15b8d21078f060c1fb83c58bfe06a21e0c0d30a2e04c42a78907120a17ec06282b71a420d1e0c195748473145c098823885a308ec68c420d8a2e04c4072820d047308ec108c1431a3108361a38d2b01ca034c28b820d05a2346c3a990cf0422346415a8238868f039428b911e85a3145c03282cb893a125c6918d250caa46b2108c09b0262425448a914b0c820c748c18d110652348415b84050d9a1a0c8d5420d81ca0d7428b813100e60ac471a916500b200946888d25042234ac2c5806522a60832108c4b51b110836a508d271b0a1a44320935908f505260318d1d01a6145c0988d1f0292122c25584b5096234946958d23048601941658753219e201c84a820d01ca08e468c82d11a3601cc71a916504223444051921685a3026c09882d0847304c402b865729464bb43668d1b1a2e1a0c950420d9a3e018c28b83471a3208e410643479a2a347c03183471a3905260318d1d1a3e14940a492bd1a2a145c11c8d19068f0d1c1938d10868f0c8c43e432781364402168d14b294e0c74a9d42838d224a8a11ccd1d048634541fd80af01a6195c97686d10d9a345c341831729be1d4c7f287f5063a55b41e18e0d2ad5052668f8d1d0a2e04c40a48d2b05960a0c06280731a3608e468c86570da21b3480482d0850734ac02c8d25092e230a11ccd1f047234ac16585170506347c48a914b0c820c7c19186d10d9a34846889009242a0b46a818676850708e406982828597034c15b82b1056a348468d8d19063e08e48a58283a12a1d4c032849d092e348c692821588362e820a4c5170291084602a8f711a2108360988143856a195c4b340638a2e039c15581430c82195c32a8d191a4a08442a5854f268a347caaa823d092e083469184f11a4e142c20c84792882204448a875d1a36018cabe95a68423195469286571a32190424584b11a4600f41068d1f1de6489c68a8d2101a221d414f87531ffe42548e48d16841b00f420a8131047a38ec0318d110ea60154403810701d611e20a1c2ab02864d1468f41438a2e039c0a181bf896a0526301854e82870d7428b8ffd1a5640240a1871711d1050e1ae85171ffa40249268131020e540c33c4133854e04cc692822d0c8204c432b8d2d2b1e495406a80d11a52488468a4133854e1dba053c4190a1a201c23c86451a3219043ff90cf00da026c09880a71a36227434285cb02663474153822d038a094c1c18385027b418c6894133813604c4069885901730624a8c40a788321434403834708f1027668a809d0146029405380570172346468e902f1a3e04cc69083252abe0c743d94133813a029405180571a3240bc68f832912321d9c68b40a781d604c4053810785564572075c09b0052006401580751a4e142c69286550956407a05cc09d0146029409880571a3240bc43e8f7f0476009418e8d2100ca3b8c3ac83f10f4206a42fd80b8814f345468e80a70a0604c406280eb1a32041c09983c30cae1b42099cd2107ee029c04e80a51d52345c32b8e371fca54fa083cd1501d6346432b91b081d7029c098887d1efe0c746de8d2081731cac28185f6814f0ad415b80eb1a31026e0988027004200bc0538d110506349405c8d13020a041c04d85030a1e142c2838d2d1a4e34a42ed84dd09aa1a3437c87251ff2189468a8ff1056a0aac15b8d191a3a03ae7bf8d20813702e468980a71a22026c0758021004e04c40a48133027a34b40a18523018a06fc69492bd22d6345410a8d1c837f)))) (q (q (ReplayFast.packedGroup 6 0xa9c0b5c65d07f5050e0a18d291a3a008c02c8131054a05ac28485051a5a349c1558075018905ae0b582a5050a346c14c806b049a08f468f81431a52035468e802300b2070c09890bd2196250c18e83251a5a0aac84d80c507362382192cd1d03860a1468d8299028634a406a816b00d642f48658943063a0a940118059013604c41928d2700ea031415485278c663482192cd1d03860a1468d8299028634a406a816b00d642f486589430ee61f1c3ba87fd03960c9434282a90d72094c1df8d2082d7093411e8d1f1a3a43fc0b5432580d61dcc3e3911d0f810a161268237050a345a126cd1d00460164098824d0a3e451a126c24d1a3e050c6948d1d004601640e181311a3624548658527064a147c06243259a3601d448883251a4d149e68d806b01aa0aac1548d2d1a4205ac8a1424d828634a468e802300b204c41268d17050a346c15285271a4e01d406282ab055234b4690850920f9149e1268d17050a346c68e81c3054a050c694802300b204c425c850520fa348415480c512220c9632786550d3a34b43428912854b347428f8022850b191468e424d828634a468e802300b2070c098824d0ea64254ab391a31a3634b42909146849b035488841439a3a04c40118513028634641528059228e346c0e584ab00c634b40e182db05aa0aa41348d21050a1eb485487c1049a349c689846d04ba163a142c2d52ace0a120a1c2a70cba259a011c14300463464152c3a5074e0b5c1528d1b055234841f8809b026210241cd8d1f029a08f43d78d128047008c0318d2d0a4e04c402b82a712ce44f48a38f6d00ea346c693868511c5050e3b380230a4e34940a18d270d5e348c2488d250a4e008c0a18d270d5e348c20a80631a5a198c19246af896219de278854a8cc708dc16a8285850a345a0a1cd250046018c696850f0a4e070c20c814301a234540e78479101242a416d82d5054a09a468d81cb0f810c9628790b7291a072c68b957d1a35073e24584970a9e182469541438046018c69682a11a4a143c29381c302861d1424595570a9d050e036802300c634b41508d250a1e08f419282db05aa347c152826902d6346c3b986850396464a011c5271a4a070c0988d290046349c0a18d1b00e6451c89e8d190cc60154688912f10221d7424a80d5039e1d3414f8d210806347c11e8064839f06040c481ce828734940e18d290046349c897880f20f61abc0a18d190532250c33b874d063a2ec468841438d5e091c69281c31a52008c693912f1012206c2938131107e050c89e869d073634b4038829d0d0a2274689874d028224c2357c0231a4e349469486af0ecf438468c46af838644bc407907b101242a40e58299122a1d3411e909b1a3e34b40b587c10552441a011cd251a52141c24a80d50a4e070c04d813100ea44f468c80230cc6346c14c8745047a0b6c84d8d1f055234b4690816b2a96432c79e8693863a18ce194953a8047149c0988075227a3464692850701aa070c3198d2d0556031401180551a2219dc68d8691224e099c39183cd2312348233bc507092a035414c8745047a347c2018d2102d60ca4aa590cb128518ce283849501aa070c1508633046e08f468b8d1f081e100c68a8d210306191468d90b32a96202c8524645854a562a319c0d52a59149e06182d7018656621a0c49510ed073e2938d208387073c68c86410386426c69686451a4a0d0423686331a523f342f984fe8c67070c3198663854a0b6a319c1c3213634b40e78d190c8a3494320834108da349c68d86251a4646b406182da8c4b1a14292850d007a126c7108e970bff18ac33d43418916073c68c81c3213634b415084ab095a129c691851f026201648a38d1b007a34a406a8d2b039e3464284834100ea031415490b300bd0d06694813125b217ec2fe83408387073c68c86410386480c16b8d2d01860a3c15482a50c8a346c69291ad1a4600f42ff867f0cf6120c236904d23c2104c69386251a5213fc7e646258a1a035424d8ca32a3517fe68d8d21091612ac69480d50a1242cc83e88751a3e103c68a41c38c8204c416781c31a4a016428f80c5005612220e1c1cf1a320b3c2ff81c31a5107ce11b81c7007621dc0f987a90eb517fe320813100c634b43228d250a26220c255802b0905073e15385ff039e34a22ffc6410bfe070c69245ff854e0fea2e6d05d0459149e2038d14899309ac164447f852e42f21f7c3ef029911f628381810926162c23e800d215511f624981810b1643aa23dc507091a4692213cd251a3254bcacd43fbab2e1dba1a7c1310a3e0d3c15383c712cd0d3e28f8d1d069e12221e4c0d505660ab415a8d211a3634b40c4806b22850d3e1a78d2b093e035401884130836108c6918d270a0a4beca108d1b1a5a1b64a8d434f895a4a6a1a4c0d1063a026c09883491a3a0a9c1e48d1f2a9a563c1a78d2d1a52141c2828d251a4e19a4a6943ed8482345c32b92f687930d2468e82a72ada034418e8057067a0f146888d29069e50a48b592b2869f039c15381310a06563c89e80eb1a590d2614d824700d655b4068831d00ae026c09882bb069208fc1e48d172ade0744281834f084e017c1f68d2300a20fea213c50300ae026c01a803d1a460fee7b594ad1a4e142c692434f87ee1d4c1a787f507df0e0c92e43ed89161244692865d25350d3e04d81310ea6) (q (ReplayFast.packedGroup 6 0x18c69480eb00aa349401180611a320a4c11d80d3026201ac0e5887125de42f432087c710ae1d5c05c8d23083604f42368f7b0906349c69680c30d0a1b643e882530d6a0fc41db91a91a4104f601180611a32122c16840b9807a126c43b406380c60154692802300c2346411d80d3027a19042f98d23007a02e4877881c8173087c02a8d250a2604f43208483082608346938d2d0262016411280b9256a346c34280eb22a213120a0c1811a2904f61068d271a5a015469285130262016410f822501724ad468d868500c234640e580eb00460a4c11d809b122a1eb4854881b04a60e0c2a584df098e172c0a0813c844b0834693806d00aa349428980eb00b2008c0308d19052608ec069813104b221c411287b084b3008c0308d190526034c1068d2700da03ac02a8d25047619042f98d331a450896075802300c23464149823b01a6026c09886930f5502e669081830171087e02a8224841b01540e7c1cf1a4903ae10680eb1a51083601180611a320a4c069823b064e0b2c69080551a4a016428485051a5a349c03a901281d7015469280eb1a5a143469381cf8956406a075c02300c2346414980d304760c9c1658d2100aa349402c80eb202506fe32a92d28173401c68a405580aa34a405c816b80c634b205cc02300c2346402a8d29052608ec0698db90916125c69580a78c06401202ac46f0046018468c82930476034c098952f084e12542838d2d0e8a19040538d1b00e60ac406280551a2209d4450910a814f018468c802304760a4c28380d3092a1d14320952f1a5a09640308d19039601ac2838023052608ec069809b0262029c85e90cb0d260862053c09b026202e2030c02301a6026c02b816b016a0a3c15a82ad056634b468d8d2100d6018469485090db206fc6928495041a345c0e887d7014e190432d81cf0d66090c3428d1f1a4e070c83b90b91a45029e01180d302d60a3c15a8d2d055a346c1598d2100c234a40df8d25092a083468b80a70a1201ac05a809b05d23934691803d050a090c68f8359043d0a1624a850901a60aea0dfc0a700c234a40b582ad1a360ad469680c3295a1974691846d0c4a349a053c16b056a34b401180611a520ab468d806b0566348414780b501a6122c1068d17014e0a140df8d24850b122c28480d3039e1904726828505770d04892875b2a861f547ea428583a2015c04d8035007a00cc6918449049b45841d48204839f1b641268284814f008c069816b051e0ad469682ad1a360acc690848b041a345c0e880611a5202d402b809b0486347c0df8d25014e0b2432d81c2837f19741a740a79a46008c1218d1f01a605ac14782b51a5a0ab468d82b31a42122c1068d1700c234a4061846f082a12dc0538e4d06920cfc68a872d1f45029e04d81310c8221ec09b880b07923442030c16b056634841568d1b056a34b4147802301a6073c245820d1a2e01841218d1f095612d42588d251a56348c71181be80c3122c1568d1b00d60acc69082b51a5a0a3c06984ab09623494691850f007a01848928753030e060c0538d131a2a349c152c607029508962558d24841b01ac01d823f04d6072403087530eb6433c3ea92a121d2050c16383b50d4a21620e7c1cf224234920e7c16b055a346c03582b31a420ad4696828f0046034c28782a5039e349c9ac841d09e23fdc341949908ce549c02887731a2e1f1c95041cf82d60ab468d82b51a5a1a1415282250566348406180b50046034c15d809b05920ba468b94df041a0fdc0e78d1485d3015c0e880510c7a3934019867d040a108420f870d05ce1be2164c057013608fc1218d171a3e0744726833f03850a96112816b056a34b41598d21051e008c0698d23007a12441528d27014e1d4c030823f0486345c68f9235037d0a966918491044a05ac1568d1b00460aec1528e4d1626345a152cd23092200f4112816b056a34b428782ad1a3601ac1598d21051e008c1a48d15054a08fc1218d171a3e06fc38f86090b8d0a9606991252a86549c5a28e5d1ff108960b582b51a5a143c1568d1b00d60acc690828f018602d402b802301a6190432d8651045208941648d270d5e348c01e841509220a9493142c99a5a143c68d806b057612e434284190d3a0a9459b8b5b0922348c1648d17051a09ac58d42c981a6026c028863d2556070c102820305d2347c1348b3f07e60ef483a42a58c82143c069809b026208fc1218d171a3e070c691849108f2202c09b90bd031234420e1c0510c7a0c34955416b80ae008c069813102d634a48578d2700da0a9469281c30a16106411f824300c6345c68f8d2d25da427c754833d066a0cfc14b86410ca2348468886f9031242f440584790916125c2488d2b1a46555c38f935c854b05ac69480570262144c062802b0cba12ac91241c382d634a402b802302621454a5180c51a36018c69686850386122c1068d1725da3db448941c38a2a153caab890682d7008c098816b1a4a141c0e186410cae196c3288d2d052e1b641268285047e090c68b8d1f0fae427c754833d0d66348419a8d110d061be40c4874d1a4e146c2eb9128850b034c1a08035000e00f401d887b1a46345c407863d03a21f541018269059109363a988071fa5070e0b58d2500460aec09892ed1a2e00ec11f83410eb61f54aa0959b12cd050e14884c88047347401181431a32) (ReplayFast.packedGroup 6 0xce41a18d1f2556090c69181331a39001601180ab0152026c00480051a32002c030833906860d2c68f82430482347468b81d100c704ac0998d2280c30c9c6888023018e02bc115823120da345c11f8d1d01ce038c32e8d291a2a3494094888080170c9c68880630282018c0ed875b0faa1d4c40390cf064e34440c28d130012001468c809f00163474011809b257a06541a1834b036234940a38d170286018468d41438046031c95081430d061b649518d2c828f008c95e80af015602a404d81d10256348c0a3847a8363008c95e83271a220614689834f24c219aa0cac02300c6076c3a990cf064e34440c28d130012001468c809f0016347406380af013604c40d88d1b032a41b468b41b1a5ba06c494c41958392466a031c009000a346404f83271a22008c06390a1000600ec8538d17063a018a04fc09b00d601a468d8d1300c3076402cd2dd075a4a5a002c009064e344401180c7015e026c0988059032a345c0e380050ea61d6486790950f42086418e83231a3e018468e919b1a36027c1f884051a2a0604a9190a302ae01a411c409f8262065468b81c70046031c057800900b200143a9909504320c7486780611a3a466c68d821b064e344404f929926860614689419580b200241938d110046031c0308d1d032a0fc400287530eb21d6c0fa87a10faa3454166818122fd001602c8023018e01740ed8001000907d684a877f064e3444011809b080a06c468f94a723c60f020cac0611a3a016400483271a22008c0578131013e00140c281811a26345495e81db0ea61d7484a8831032a3494a978d2d1dc61cac18e83eb2296197a0cac023064e34440c08d15257a06146898059001202c405580a9013606540fa8d230da61b643fc879083eb014420d8033038a086c32091ac832b008c1938d11030234540ca92bc83b7008c1938d11030234540e5d2bd018e51ec0328d23092a127c6928ebb1a5500160308d1d00b20c9c6888023018e02c442c90bd21420e443a990cb000a019410d848b08ea19042438d24813f0c9c6888023018e01ac034809f1a36344c0fa87b280c3016400483271a22008c06380e31a2a060481787b31a3e0c74201800b00d601a4a9a400b864e344401180e31a2a06040738d29018e02c442c90a10ea600f403291bb0016348a02cc009064e344401180c7016208ec11b823d1a3a345c68f80e701c6100c6948d150302016442c90bd0ea6202ca3d80611a46001c00190a7042621ec69280eb8836471a02cc3271a22008c0718d15030201ac034953700b1018601180c7016251ec02f8d23093e002e24a8d2b24d63492004c3271a22008c06380b11a4206240058d1d01ce34a40048d19065224640308d168013002c68e80091a4202e68358d170076008c1e383271a22039c6948189018e436ca6a81db1a36196caa587572b25002e004800b047e08ec0758d1703a23462005c023018e0c9c6888d210312002c9b98d1880170024005803b1a2e018e0e88023015e08aa005c3271a2234840c48023018e42840048d21064e344401180af00d600040058d1b00c6345c0e980eb01721d4c84a81cb1d5234620e5c329043103ae01180af047608ac68c40b98046031c02e406380120c9c6888d21047e018c68c832911fd018eac68009864e344469081890046031c055809b063a018c68c80eb00d601b40048d1b1a4e076405c8d23296e345c0e58d2901ce08320e5c09b00d6346c0ec806d1a4e008c05594b71a2e002418e83271a22062406381cb041b083468e414b8c0a052a106c12d210e0c5a0e5c3c51a3e090445540b981d60024000831d064e34440c48023018e02e468e80e71a52126c97c805e817303ac0348d1300da349c0358d1b00120c741938d110312008c04d813101724af468a83f7025a43943c381570ff60fba05cc0b9100e076401180af25f61dbc11040b98936008c0588753105602e412192fb1a3e195c3288713066a34b437c915b0bba137ca1f40eb863a0c9c68881890046031c0578859217a1d4c3cd880b215a083407581cb1a3a348c05c823f1a2e3ccc97682219a4a190423d420d864e34440c48023018e026c0988d29257a039c68a8d1d21320fdc92c8d132aa6548a0e5c3271a22062401180c710b21d4c18e80b1015602a404d852501d63474074874b1a3e0cd419f812b1a2e54f4a568d248257074495540eb8046031c1938d11031242f4856831d013604c407183c71a2a1c4c1e29099207e347c68982ef2aa238c2031c31d064e344469081890046031c0589373123208ec68b8d1d01ce34a4030c05910b242f485387532196000c007947b00be088469184950c8246b469240598046039c69483271a22031c03580091a3604b456990251a461d64a3d405584f20b52011c0551a4a147c02a8d250046018468c823b01d60c9c68881891a4204c402c92b51a36018c3a99095229604ac4d3406380c634a402a8d250046018468c823b01a602e40328d23091604f620d848081d7018c69480eb00aa349402c802300c23464149823b01a6026c09881cb1a3604f4691803d093602e4892875300da002c84a8d270432146418e92b50a4d04f607580551a4a008c0308d19052608ec069841b027a42f40368d27041a1904464821f8916406a106c0551a4a01b46938519235904f602a8d25027a120402a832a8397))) (q (ReplayFast.packedGroup 6 0x228e82594e491432fac570810d18ad227625588ba913742b43594899a072545a441c0c923b12206531810d13c1205e40b89d490fb25cc161899090f729bc4c9810d13d921de0848ab490e30ecca7248518dea0fb23ebc7d71461212e51a89b306d627aa413c63f0422530240bc97b021a284a407cc5515be04345f34809894e18fa14fc26705190a6e14f829b1e611ff6898828c8ff70eb41d4916d10811fe654a8a35034226423fbc7e307e51fd62bb930f07e51fbe98783068faf26b41b589e48fab1bc437b95908fa71ce439b8ce08fa30404ac046d382fe1b4a3e4c17f28bd1f1e0ce954888fb036423e44cf899e54123e2c3651b391ed60c891ce8f6714248ad47b1817e4da23d7c50b26b51eb6270957a8a4f039c29347ab8a0e56523d4c28120a51e5e07392048f2701bc5bf42398192523a112c1730449064e0b3823882ab064c0aa479181c251ba3c3c02b258d1e16a1c8ce28f07074c452477581da45ba3b9c2f3284d1dc63858c848edf0bec972436d86da23aa3b5c36327d91d9e041917c8eb7106c21285868e9b406c4b884fc8e970374934459381ba164a0a1c5db02851d1602690548da7032ca8346b9823a048402792888d6706146cb46af84da367a33bc5110ced1a96158869124f510c62188497173d1a4e9a68fb08d0f14fc22984f885670acc118466b902e3f7a1dbc60f076e481c96d4133832204ca334c22703c5199e2dc85828cc716e409b80f70206160a32fd01b09f1196e30793748c970f846cc46458abe4c848dc4633821a15da312c46308d2012c27e45f383de4a422eecf751b0209b47c645278a2e153a28cc5eb0bda0312274c6bb24b51326388835326ce0d5a263c61f0c46099a241c69b0d2a0ac4368447fa19a4e6c532446d8c1243da213c04f12d510869368d6a883f0be491643fb809e15fc81c812287e70b8c18343efa5920c221f6c35506ae0acc2e643c99e620e147a243c7856608ca1e2c6ef0af60c5439043c38982214434343c18c1e4b6a0edc3b103b50ef62838532877307bc42e87db104e18ba1dbc599248d0ed61b289d687231cbc5c143878e2a321a1b3d34b155d0d6625a8546869f4f64512434b8a0e22021a4c18103490d0e3958782867f0b8c9f7432b81c652d2193c6571dad0c9677f872c832b146c0ca431793ea0d94512430da45a1202174c01d005a047a168c2b323f10b3605792008597013c8f242c9931a29a408689e6858f037404a42bb821a363a156c3b3077e31aa14ec51109a90a6657e9083235d0a16077877884f31a243f7838684eb03e40a74259808e493a11cc0f90316053a112c0dd0443011c048421da45a121210dc367183a30220e7c1ed039e0c2210ccf8909363e12106c20d047e08dc75f420d9d7208ec75b41f5805a006c10141db848e0e1a0e7ceeb0c61072e0f688d88363140427e8195883a13720b5c0750a364b520b2c53f0a01051ea018a9714de166453f4143832e4eba0a0c19720c504ce81485f682631bbc37b8354825711d43254129817e08b205cc4c109d238a202bc057025502ae0739004814b0b8c0f793b304963ab40ae8306814304349948576813f06742fb409d89a61a6a04dc0e1011d018e37a86ed06a5018635086130f91017607c94b080ab035c23f4023a86a28e41dc83bf1419002e0258f6a80131b24368851d0d350016004831d00aa34641938d11000a008c005906b1a2e560ca92400b8016001402e80228013002c00280230012017668e80e9052e05aa004c0551a3200141938d11004602ac054809b078e017469080091a36560c14e8d171a5a41ac0e886670686018a004c05d1a42015468c8009064e344401180c70136076402c8d13223200d401d8d1704f252aa02ec02301ce34a402a8d1900120c9c6888005014a028406382a32b1234b402e875327324d8a02ac009064e344400280a10046031c14982a1053e0a6468e8d2d1a42346c02a8d1f064642c483d80611a260e549668d17043a19048d84061864e344402a8d1f0646001414c8d1b00460a4c68e8009018e446401e803b1a462b4c68b4055800a0a7c69082931a3a100c14c8d1b04f60b52004c00500123464149829f053208dc11e8d1d1a42346c68b8d1f08060152004c005014a008c05481310012348414a957f054634746948d2d01720f141f68d1e80130014052806106720024a958d1e80170014052802301c6347414982951a3234840058061047e002468b400b800a008c0718d1d052a34841488d1b052e34b41498d190142002c692809d0ea655741e181651a5502760e580228017001414a8d210522346c14b8d2d0526346401180b10cd23fbc1a1834b274d00161938d110046031c00280a30266002c04e92bd0a1204a46968d19205e0b2c68f8b911a41002e0a08d1d0476002c68c409d800a050401180e9013a349c04f81ce813b0c9c688850d0139002e0a08d1d000a002c9844141800a027c6928023016202bc09880e72b1e050c6944133800a027c692802301620c740998d19028214240a1c5051a5a349c2118655091105061938d11004634a495e80e71a2a21f468e4133813e349409491211a5104a604f8d250a1234b4334834e813f0c9c68880230a0e143c69492bd013b0274696400b83a2008c057822d1e66195cad28d248013008c05781d1045a1c4c05580a90136) (q (ReplayFast.packedGroup 6 0x144c1864f6d833a0312751cd971d4603127b5c0f902a51bf637086fc9e7f148c72e4f3d8e722c022d0ca950b4229f279ac11900653b362f48d969a471b1c36280c49a331cdc68c4d0181ee11c261cc0f706ad1fbe2aa810d0fde15ca612ce2b0df1306607c811e80f3058403c8162914704fc2ac88a2982b0d3c96248e98d7a1afc06242ad91d2306447482ad187123a647483b3182a309251fcd2324b524b6125892c8c5f0dac4ec40a58c2202943174a0f85c24cea496c4c10ab204fc68085d487e734c4184434f949624b479a83f3069e1a0476685b90bc640241ae8a4512fe0e6c50789d9147e29044d081ed0ab204fc9ce90d49e6b0fcc1a7868106f240242dc892c9e6749e43964eff90b621b49dd4ef59b12160a772c0af246d3b8e32b864d23793b361d3834e880f51e40624325880e0c9234ec8cf0d3935ee7668d7b09c613846bb4d7b9f56139c6bd4ecd9afa3edc2728fac9d7f17a48314eb985b60a3275bce3112bd3ab635d8ff49d570be418649438de61bdc4a14ea59b0a25fa1f9c3f307360d3a751c1b70c1534a606f8094802f005c6944d13802e344a5d0c0171741304e00b8c128acb005c2b24877802e21da3a2c0170e890c9600b83248a33005c28c416b802e05aa55ac01715693a5e00b90ae8017005c00541c3802e070a083c017020d39ce00b942c8fe7005c3f94e47802e4e2a721c0171d4938ee00b94bc87af005c1eb4e39802e51c271bc01721a138d600b8efe9c67005c7b54117802e045a175c01705d538c600b8ff09c57005ca124541802e150217ac01705e9343e00b8d0e9257005c495418f802e063a711c017228d1e1e00b87869c1b005c96b4df1802e4ad26e2c0171f7136f600b92709b6f005c8694da7802e404a6cfc01723e5367600b915c818b005c0624d97802e3fb2019c0170065362600b8fe69b0b04344ec4d579e220d524afc01712bd34b641d89329a47406c3364c938c1e1c149e34c3386763a8a1f9c3f314861cf4525493f8e7a324a1f9c5e307e524f6173830c8f8b04fc3e2493b944a1d0452148df84ce368c157872c90e3187ca3643f3947a2904340834f1272283c49d893d2012165c1d389c113b225fc46f810d10e20fca49ec681069e24e4507893b148a0e9c49e83fd209a1aec33d493d938227644bf8a49134202948e0493b87460d3a49cc3a5069d24b639e8a429213242497f490d80963952484cd2310c50e261d8838891fb00b49d448f98e1e4aba476c0971242012410848df93b207bc52248db919e1be246bc1a11485233e00b918a87bf0f7c361872c91970ce4a6a48bf802e01bc09280331fce112e2258580916f03dc09b42ed85da04da459c415087d22a66ee82371b9d1f3e7648ef5047e3cfa012c5bd20ad00862488ee4802f23b400b835d004222fc98688b6804300841d188be80430c7498e80179d5630cc00b8d2d201223b200bcc33002e22fc1bc83770ce6233c46588b70aaa19d446f80251151005e46b8c330b76008439086ef0cce005c2c04021986619cc46f88bf06f230cc33a85bb20ae0084459890d121223f447c860f0e0a0b8495b907f0fb210bc3e78302916722fc1bc8c330cea16ec82b8021116e0096459933911b5008646b85530cce009449c8efd0b76005e45f8021002e12c430581b5125924e649e89390e62156446b893f0bc624ea472c2371c8d22fe45f88e49aa742543a994909a93172c0a248ed91ca1cc44764d3fa4be0c0a69bc09900bd34ce84386b2917f1cfc45f4d2d8b7a235a695c61f0d76479a3e7c10b0b11029642d88630fd21f3c3f180a4872f1be41cb84be8fab0abc3ea4d29a82215f43a24b2fa53e2cba692cd251b6d349e693815d02b63712693c00502b2355a609c071182534966a4815f02b234da691c7cf04e5348603d80049a3f18cc08687ee801b42ac00690ea9a3b1be468dc5d70a3650fa68cc73919e9345e059839d07d505d60ad817491274bfc42f889327d534562db85889a273f9c2c345678ab231ba2b2c6f90ace159401948778de621da126c72d0bf107460e8824c9a23142436c853499c7064430548af8c3222bc2414ce18c261a849d54c859ad6545c31f4c578b4629f260ec4751a79302631382570d2d30166028185030206247394c05980a05fc0c38e38980b38cc7154beb8c06151a5d8c59d14d92e9e28e948a974301cc7664b9f81ce480c1d2909a818302b4060854e8c63183c0f68630972f43f438c4b33a2020d6a3b7c76f16662e460f581ed172d2e0e3988ada963f2c6439c8b1e96ff264408689ea96b737a46fa86d91be12cfea0e8004963701ac14890bc9627039c2a74b098b562932572c1ef26752b863d7914929412b7e21d917725b52b4e27e80bd09f10f0e2ac813f0785204e2cd903d1026128251cc3ad074a28e45724acf816203040dc495b8c1e256a51cc73f161125c6361869692d70f84a3c4943861a19b2498cf690de6249248cc4530cfd24561d28a2c922704fca3a92a50fb124461d28a3690e34c3c82747e797da2b3c09f8bde8f8b21c43f387c4920f065c0a849058e7a212a480c73f18b923fe123910c91d33054625425d8032369a0edc6bb1b32076c12e48e388a60842464c51d09a9231e037828c918708b497d82a7051922ee013811c915f1afc92d48ab827e155c45148a583da0cfa44dc89b0f3d) (ReplayFast.packedGroup 6 0x1752648cc910b3a16a464b4edfa7a2332a654c60f0c8d31d663a84f88e771cdc39d45d5827e1752010cedf09360082646cca9191a130464f4fbd809e011c0b24ed18e6e1682719c0c30465332e67181b90c152556665849d12a9339e71984fc99973ef424b8fbe92c7118485346d192c63b421dbc9fb13f2280c4fb8a01076e27fa216c6f708591a9e05780b10da11a8e3518ccb0b36339c3538cea9f8f127c24b8fda9ef31a6c88f8694995b1cfc39a8cac8d0b3f1c7bc86851f953b4e7e484951f89258e2488ed291af235c512495589223f124a6c6570d2d169e2d3894d12c616644aa48ef84be44c2473c8ef0e62239a8aec73926dd456e3988a0693a3271c39989d09f2b14bc6134a4593fe1cf45034a3b947a28ec21d8a44962744e45894f5b847a1e927acc9f7042629626c8cf591eb5295652a873914b936366c68d909ee73dcc24e849f1f29455e30580e722ab14542a54f93892e34f26e0c213131936b669e84911a8200146e0815b1b59388672784829c2f4d2470b84911c39385624d84951f25370e71092bf1c2937066e084911b85454e0178468953f2a7c54d515193661cf44d541998c2e06622a7c5130a9d45360f18ba10cd9452e5258a3b0a5a290a8a4cd25046e1e9234ed4eb0d39363624f84951b19296e52d8a950a5629528a3d4d5064e52628a1c2a924652c2602884668b5716ac584513f8b0251a46c4513d869e17ba89dc731136d431e861841085bb1cdc16e4a5b8a5214bc52d45ab8b56431a89bc2111c66478234ec54b0a2e3a5c05b869c9eb3127c24e8f58a2673d2424a8f4ca263002434b5129a036195448d512781c651aa892d0fd1369447e158825ea23b1a5c34c8075119d3d0e7a1823704763c3a7a1cf43047e3bda88cc04f207d444679684951e553cde11b8ef71ace09bc79b510b809e11a27cfc63d08613dce7b98f9e9f4b3c5424a8f169eb73d6c24d8f629eab18f48854e5f9dde358c1378f309217125c4854e5ba87208f41218f42863f3d5418f8fa51cb50c7e191831f1cbd3d569498f549f0f3d8424a8f629f0b3e1c2488f84a21f2aa4549c739152541be8378410a2174f242345107805e007c08f50ffa0762f1287ec737136543de32c830ca1eb494411d90ef9eb612447b050c3815e43ba837d0c3018241bc2a750ef817e06ea875c0c3049943a61218241047a3bb24a2c94525fd439e01c8037000943961a793f4a1c703440d450e18b2e127424b9251047e3c8a86dc0e72471434e28f830c8d271a4c9a69364a18f2a5c2cf8a7e99d311742a34ca39946292a216c6f508591a8e351919f0d5a166c6744fafa18e3eba54fc731153d43463988a0aa19b1cc453850c38186430a203c5e71a96182c6718405080d432e15586cca18f12447d94cfd88724e8c67e50c5a052475285cc52b216f10d44094f67886a11d440945519f6a51a422e8f671daa01246899501011e02c407084dd0aa142be67191c2a0e3157c857841d0bbd368e17784cf1c552ad69538ab51ce5345e9418d1712ad2fde1a78bf6977b41c404785430c152b2e15a872c8dcb2b2c0868bbc8b7f16fc7a745758dca15d265fc6130d5a4dd2628c6f11b461f443964c439886168c6284c91997e168c64850b381aa017a83cd07909f531d6a6984b68acf31d42b350b188ba255a857c55f285d42562289094a15b260c2ce898498d331a43988c6aa15707b495646e386021b8c38c50a98e7e2a6a853c44f05d542966448a2897134c0c5a681eb17112dfe5bf8a6ca147036474d50958a7e3bf4a9c84f887db2494a3483ed1f69421e4c5924314613fb606490869a23036c68846af81921aba214c51b08513f3606c8fcc869703441a547d58afa3fb23dac0e50f691f461c987d4868b0d143e845218ac24f2a0a4c5210291422e2919558a10f010c906477580721dd27efc0d72a9d36e67ef8aa285430a846dc4fcd8a0e47c27dbca130b3a28524a1c6ef1285135e7db8fcd09ad420e39b8bb0a0fb10e421b8a5096a31cdc5a84fe18df244b42be94729a2f11442e34c6d816a345a2b3c56718d90b76503836913650a1e14382dc983f04d4a6485630b052d467f08b5106d2307a203c1b7080d3cf639f8b4697632ec453e4e6d8e6e3cf2499c10d1265352e29e854507ae17a4a3c8d969a730b8460b47a58f4a34e46a58e6c9bc3155c6f0507ba276266283cc01f011d41de0908dd0a0eb0434975506d9f6e4a0a835c6e127d13afe2f18ebea0c7013c08f505582420012829c2e30fdd34b6a3a810d1a5a1f827f3c63b1fcd31062f380c48e771cec620504ba932478436084d4a07f504408f503d8e222cca819c10306a92d2e55b8b3b027e2d2a817c7111e661cb415a835a9ff3113c7fc501f8b2226a2809c9b71fff1cc44d94fed81fa50621c8c73707210fb630d861d0235066637686f50de60fb407b8137017e06647f64ff98c2e11846ab4ff1a5f6508434b4d019e2234027f7c10d13313fb630e822d00c53f9e2bc86f89fbf29a42ce8a78822f111c08b4fd58062007c1014fd3826217327e6c51b1f6d3ee62a490f701ce10427dbc55f22993eae58b8b2c9ef702b49d04f75a9f2279279ac55f0df13a5673a80329aaf362473943db87c203121ecc3d907b603123c3c01f0f0d188637986210b06046e08d8f3490ab0bbc74a8d5710a939d673a85829ee3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15947a187be8d7f0b7410880db08b61124a8185191c56071c1c383d3214d0f2e28c821101b619c4259861905ba10441e783cb07a61afc47745198812146244cc71111dd146628c821101b6116ca8182dd089238ac30c839b15f21c4472e904b0df21b0c8f1451988160844a8180db05ba226449588ed096219c425980e907361afc72e86c30a311afe30c86bf05b92266a8186190422112416e845b1c5619c40168ff10aca462c3dfc71107211afe1c88f431db21af6111913081b70e941d386bf04222fbc0e3861905ba469c38a889911da47c438985470d7a0e6c06d944d05ae0ffc7c180ad29323e5c32b8ded240a0d4a35ec39b0d79036e2e4839b0d060fc447490c304be526478086572a3e396c7008e251bb237cc06d87be91d3540ca5c841101d2410447494988d7f0e9420491f105ba1c540e3839b173a53d20e3c21105ba071c30c84612a06113c22b87150d7e2fe25e3ca510b3a294a0e3d083038e084416e8715178e2fe62309503089e38ac1cd83a508ae19fc3898ee323492f1e10881c708c2113c22b86192a060b7438a86bf8cfe0ff471587131aae00b41138b32838f0e9410882dd07361afc72e85e3038e47dc4ca46bf8d7e469ca2246bf874a1afa5dbc7150e6e303c66b8b7f11291afe108950305ba0e6c35f8e5d1e7e17a42f181c70d8612cc75146bf976e08441c886bf096626542068f188d7f0e9c1cd91a704220e445db88ed0c320b7438a88990cfe2fbc81c8713235621c435f865704be3f4434d91271e3a1cbc5cd8d9a976f084416e87150736102420589950cfe2edc8ae8390932b12cc4ca4bb78cfe2e76389912895f31c5410886bd0ce2186471080c322623b6457c46bd8c3219fc5f78a310d7a1afc727825f0d352be657c839096c71cdc5034b3997aa2edc5df8de1178d2be633f8e21096644e47a14af3874e4f6a16ec2dd27b50da61d682d486c71cdc5fd42dd874e0b748d3907b06c60b748d3920e86c70b741b191a706d2266256dcb550b462d8a560c10d112b25748ef871885bb1cdc50382dd0e6e2b049ed91a7112a2dac5fd8cb1074a2bcc6678bbf25fa01ec0f487df0f9a09dc125839b18a922568d3873713d60b7439b89910e06531c3f1889517621c62560d1a7242a4f6c1d287371582084416e91a717ba30a456d810d167210bc5ce81e91b1e16746164ac1a7b60e946088bf90e6e0844338842f228e0b744768c37189a2b045668f8b0b3a2be2626c2e120ea167453e4c37999a2dac6588bbf15e6084c0f4807b1ab52fe639b82dd27b6469c1d28bf915aa23b45c9807b240d2bae6578c4d19a62baa608c2110e2a19fc608872f0e6e30c48ae8c3698231c5433f82dd228e469c3818e290e6e1c5466b9173181e16a4608515d8bce13a42f18e4e85bb0b748ae52178e721cdc5e74f8b8e0634c497e42dd85ba3bf622b8efd0de618fa16ed3db074a0b747c55215a0f60da4907c36f13a53e2e39b91a720d626cc7c587e3112a315c38c4f8b939a27ac97e8a069e333c6411f8f8a982f0b8c60b520da65a135a904c1911b7937265fd904f180130463978c11161630dc447810d1b91481e0908b7f000930463978719186e0d8c6085205aa1e32f2901c73718af315c52552018e724d5a8fbc1af036e46ea89bc4711cd9361e2c8863316591a9e269936109061a9c28b8ad2838f084430c8bef207228c43618d8704be44da020c1c7008147d611b9510a3e70e8c64551298b8a44a47a1865710e147c638a867ea3db18dc7f04a31a932246c12f80c31c9d0dc64d683711461478e47e825ea3b31c4479951cf80de02a4a0451c98c3202ea8e3d421238b23f482e51c3a02253b27e4cfc904c93ae6039806f015202d475c50eb9fea098c10480bf21d5470638880bf07c63cca8b7ce3122de36f430551bf8d7652628ddd5030d8146a61f183da85730f8415c4f7f812e025400d8f7e963f3c047a18b1e85ef02b417b42c7858e384c305501f9516130452e4eff8e6e26d25b0c835109a407c5b04e3f91f219e251fc61f147d38a630c870f0d7619c451f4b699dfe4bfa5b2c44d26ed1b0636186c101890a1e024828686e71c3c35d872d23520dca5b0cb6316d22d847148b6491bf4bc446f4af587aa51e2577c2e51c7d091e1c59277048e12e48f04aed95ea2bb42ac8aee90ef1bd443b51aba2521a028d4c51b09d1469e1d193daa34b246c438867120352dbe2ab8b6ea3471cdc5b5519b8e6e33e26cbcd970c152bd62ab855515e942c639b8a9a98bf1cdc62f4551a16215428ccc9190c7d464e22b867ea3232464108518b842253347a151898f624b2a8c1c3a327b64fc214ec53f053902e629580b89a3b1c3c30f8d1d09d145fe70a9430a2fb36b48bbc9910e7e25f28b7ce3109f902ee05d863e977b2ef40b2516b803a023a849c2b72125295e21a8a56a2c323bc0618e20a2971a6c34a86c32595429e388910106a9353e825841d23c1350639f873d145d248e45c88a7124622f2565cd411a9e0012119c233078e2b2a12cc22504b2182a7edcff504121cb27e4c25f208202fc06186c304993dfe056814c9b0f007c00e86c30d82097c26a869a94b7296c8a54d739daa011c04d808f09f202c49074d59a7a245546654d359ab235cc6b38d351efe361a1a0c03b0681373659f8dcc817744b405d4fbf8e4a52fc34a45d58ab2) (ReplayFast.packedGroup 6 0x4e44274ca3b158618aca5d84e91556425460a85f30e6e2f522f9c3b90e6e223c67585a327d513a6397839b1cd623542748737139913a61dc81ef0e6e223c53593eb0602165c3ef84e910be17ca46aca3b20c20ee40f788d50e6e223c6318719067e165c217858927ee3ef45de44e98d761c3c57a84e90bce17a44388ea3203523560f788d495872b0c56e87150e6e39b46608fe915812b769c88ac395862b748418737177e2b045664add87721cdc447906b21061c62561d0910bc6420c39b93eb17f630044478557106a2dfc2b94a3b8c561c548c18a3a94d70b8c69c4a3ba7b62514507c3a504010f6e2f486c11b32179c1ed4945928a4f6a4b0c2e120fd1c5e38b873718622f3c3df8cf88dc31cdc62e86e124022e5a4acc1ef00f635724a2c3a3078624b6a5d836f21f917ce55085f3139924ae83e8a3a923f160c73a94c30b0123ce22e913e91db077c62848e986c242aa214c6f30851112e2b0844a917f1c4c77148af808e22fa44cc3d3207918863118620912b030c457488182ae205a3a4c7150d9f460c1be43c3874e0f0a365c17d0be10f0e1d283c28ba707b490e8c1711b113062d48ac087871c549f091830e92174c72e83c307364e44a7a81ed0e6e1ce45e78c5d05c64edc99d8a930d7633e21e1d3e10e92174c1e98e5d0d3e178c1cd83c30e2a036c39b84c10cf22254479891f12b113069f085d307a6036c38a8e3e87871c548c180db1c7e27a430886cf09821b2c0f58b2916562cb41e18b2489832da44a2824b17c213045f146cf97162b0c5c68b8f07862e1a2e9c74927c2174c36794f50e2a07b444083b1079a1cdc39c8e6d186232e462e8bcf1f160cfc8478597085e10ec09f8cc1251233ba440c1ed0e6e1ce4618921d05c22a4c99d88f919f11b3e38a91832721174e1cd86cf0ba6220444ad3e10bce2bd406d87150e921cdc4e683b9111e4fac2cb85e91d461a02440c715230652ea428c37d08211efe0f78a0e8e93036c68c80db27c21d243df85e30736317c171873717a6341c65d8b0319ca24b4678484d8b3a15549c1474981b64f8438a874907a638fa3a4c0db27c21efc1cd87490e2a1b3c2e98af50bce23e42f48e3904de1a023a4c7490e6e2c0c6728d2d198d1efe38a91830e6e302a3a4cadd18a631642ce8ac08d7f07b45c946bd89223c5217cc2f918f1174e06d85918e2a19e228cc73716fd135e621859d188911ce39f8bd688b7145430543cb83b21af206dc0db27b50e462aa874885bb15dc2c88881130d0b3e68d869484df16dc6cb40db874e036a098c6f310a1036e16e80db07a60b3a06dc1310722115c338826f01b60b748d382cf1e7e47041cd84730be10e461c8826f28050e46098867104de036c16e91a7059e397479f871521961b34861841106ba1cdc39c8e6d19822b0460342cf870e09be0988efd04de19c4098426f84de036c16e871527c239742f1839b0d3e29ac9fe8db9178e3edc30993ab0ba604fc576426f82623bf416e91a704de0f4c35f426f82620e44338826f059e036c16e91d90f7d0e46137813101b60b748d386712272432c72e86be84df0e948d3813104de048406d82dd0f7e0f4c38885e30c0a10441cd835d0ce24fac799888f015e1fac41a884d0e6e02545bf9207167237244c88b3f112a01ec575426f8262036c16e91a70f7e0e9433883d30242178c72e87110e460c741cd8f331fb6241c05782b5012a3c04a8f8df31c0237647078db31bce08d48ba41f3a0da4a0c944841d09ad04c690181308293157c9028f3482630e9c1d291f10c2e04c406d82dd0e2a0e6ca27845b1b7e146409891f105ba0e4486d80db1a520f2c72e839b289e469c31587150242172439b81490cae2dfc9038dd91be638946f38e1f04de12540f945c5a82232121e5c2dd01b647c41cd83910bc617a40a88e5d0262513c69491a70e2a36fc86d8e47024217141e584710292195c4b9897f1e6e44423d2cd251aa24e1c3d247bfa34e1afea228bb68cd318fca678062889306341a84131874e0e9409882dd23e2185c1c8871301b60e6c7ed845b08921c544b085199ff24dda098c2dd23e2185c1c8871301b60e6c7ed845b07a611248d387150bd20bb49bb84611ff2009c08e8519082204c430285828a331c548f8844907224ddc16e86170e26036c1cd8fdb08b6469c2308ff9004e047406d839b08161cdc6a6439187360e42239d20d12ad0e468d387150e5e1cdc607906122e60e446768c6305c611ca224c2dd23e2185c389844927c20f4c72e84110322195c176835088930b7406d91f107361c4c38a835d089239747ed93eb111e14642e486170c7e195c4908b1e8a3339742f185c50c2e18fc32b842f1e862d8222dc2f10cd111268f886170736469c1ae87150c7e10bc39790910e6e335c63180a116150f2e2388974838f44041a840db8796071c38a82dd0422036c22b8619089e540c23091ab1aae4c9435d8c8687971c54108919301b7036c0e3940281b70e941d3821101b6116c16e84490ce212cc0e38619234e0f2ca26912705ae02b409082f711da540c715861907361464016814d226d146644c85648797146410880db08b6540c16e84491c5619c430c83cb0736100435f87bf005a23a438880ba91d3071c1c347bf9fe247ec8b046bf8422036c22d950305ba112471586710966186435f802d1fe2)) (q (ReplayFast.packedGroup 6 0x18ac398873f175e31ec597876f83d633f2370c3a314da1cfc514460d86ba1c3439085b90b7a165c315860d074e2c8c4258b4903d619ac2ab873113de0d3c67e843913be4c449aa466b93ba0dac514460d8c5608041ae870d0e4216e42de81210c1a2c8c42582d515d207ac15f8dcf0cd627744ef8cfd1b0919ae1b590a48c1b0d7438687210b7a18ac33d85b90b2e0e6c0a4860d0d7e2dfc5368cd90ae620e442f93c30c69183631590cd0e622a348ce876f209e19ac41e8c4b0fee2fda17ec05306ba0bf438687210b7a18ac33d89b30e1a1c842dc82e70c560eac2de83a30b2e3cf45b78389069e10e42b8883910be18d431681e50c1a24bc37c94110f0e15a21c4c7310e7e2d4a17ec0530dc20eb402986e106ba1c3439085bd0c5619ec2dc85970fea212c5a38b49134a26842ab843912ca361c41c883310be1fa439f8635164e2d3c17e873113de0e7c47c8b3b16960e223fac053074a1b861ae870d0e4216e42de86e1074e212c4d0873f0e2e2c72370c35d0e1a1c842dc85bd0c561b8442589a50e621cfc5978717162d1b8638687210b7a18ac33d85b90b2e0e6c0a4886f0d7e2cc45b58b410dc22dfc3fa41498bd20522437c7310ede21ba5a4c9a913c20dac5164a2786d6289a5a3cae912e52cbe1a78c6a80a7014c1d48b2e967329f450f905313212c7e39e8b1e965f014c592c3a5120927be4db940b13dd0d9e1b387310e7a2a6258ecb47162f33f45a446bf962e1afc58e4b1783d607bc598494d9f562c5c0f58b8e80a7014c4a68b250ce60d7438689050c562cb617383ab13a20c6c595c1f5165350f483392ed06aa02fc09b4b258e1a0d742dd8720822f1bdc17882f31cea160c08b811c929b014c315894d0cf64df41604b23937e0dac4dc4905920a2c7e4d58a2f06d6278a574c97d06d625da561c741133d04a6173870d0e42170408cc12902320f1482e943c93a30ba4094c129286e30e4a1e412986aa0d4c09488b6929b014c641466b887233f431a93c519b5014e1d18052889326ac4d389af134219ac4d14053874e014a099c70d1fa60d42029c35d0266014c3869139223611243398aed0bed112622485c120ad1126099911b227218ac82b835d0b7619ec2fb81499cba0f4c32b8aea826704cc0a484490c560f2c090835d08220f4c10089d088930d7420883d328b10526315839b06ba04cc20883d32972415c38685bb0cf617bc574865102910016090909d000a2cfc1388de88267014c1cd90c304c640a482b870d06ba04cc33985bb15da1e4c1e88dbd089204843158201129a274638189278486373a224c121134a249c7f78972826718ac100835d0266112487483d3202504ce315867b0cae3974099494d8c562cbc3998b90919f090c7834893934a25cc68f89988f271c3434e822d08931124575469d805a0bc45614053874e014a2d1c9a3087626921e5c8930b45014e02990310796446c89c85f68b47265c0f689b88797415c029861f06ba19cc1e5870d0d3a0bc42d1469da0ae0d7402986730b82187c1e5839b0e1a1a741e881490bdd1d6e996875a8d3b187c20890c31dce097c4a68350879700b400d802f1aae1702029c35d00a639741e982072842071ea0981c6840f00b417890a680a7415c315867b0b760484259835d07360804103801d0036014c1e5913922363ff47c18793026e520c34b43cb8e1a1a74a1e86f50795081e1ae82072272446c7fe83ff29fe2baa103c35d040e233c1e5c70d13a20bc41e5943c93a30e6c34e88ef017e2c7a493c62b040227444498dcc840f0d74016869d06ba0e6c179870d237a520c92482068d3b08b4a1b90c6840f504c54983d1197a17ba039c62b003200ac2348027024602a405a8073005236ac34e8b23118a37e41d688b1116a24ac10381ef124d2c8e0548019016a009c0398dab0d3a385c4624b1f879e2baa314c2ed0c5204da585c73315752ba6574814895f34cb42904aed9cba0f4c79f8f332196431a575d41327292ba6379948315bb3c4465e44cd8162133429d8ad295b716e482b4ac39dce0d52555c73d15412a4e386895b8de61bdc8de466b886e19ac4ad40a583de029251dc5550b36259204dc04901351d3680d874d09fd249e79184951e4923569838580918f48ac497489383de4ee2442ccfd1896414c574486f96be2db467e8b7290ab1c441ee8854909b20a407b943c8b5342d4569459d95b616742d48b568e2f18ac5c44703aa421cc45bf46e196ba10e45b5468b835e52e2344c3a51985018e636865100c517ce38a85d3a30624b22d1c2272879157606182b7090219b22adc073118d045e08b8e3a89d34f6c0f3c3a703cd0dce018922e86c708041e141e7a34e48540f393da83e30b944e941e7a34e0e940f3837303e21cdc39c8c3127be2f3a0f8d39103cf0e941cd873706e6079c53585d3276e2c720f3c39b14761cbc1b98363212218ac341909517ee1cdc274938f0c22137c4938b9317fa2fd45f393eb1126092c172888f03e2079c442886f0ab615742ac8689270a1a2a274d38f170a2f642d185f286c70e6c1b9836316c648748d182e10e061844426873714f90d8e1b986110dc20d8c381873717ce13a45fe46e18e6e2f722f9c719111e2c8c42e8da489d30b944264373874a13a42f98a93070e28ec1cd921703de1ce437087170c3e1aec9b083728be7) (q (ReplayFast.packedGroup 6 0x18bc425838b03c211d404e836ba1720daa04ec20f038e178c1ae820f0e22071c0028cc30e42052430185bd07160a9c33781e108ea1c142ab884b25360b5473d862f0b2e02741d0873f120a0f6c87583cf1f3245fc36a87e70c6e3e748e391bc879f0afc36d8b4f1676092c7c0436b9346289c4ed42a7934e277c1b58a2a813b071c107800502920d7466187110cde1c842de8e7b075e0bbc04e8854841f0014104c56713dd07864d78a3306d6279a002c35d000a053672e83d30e22081c8b38f02800b4f5c0e3814906ba19bc04183a70009020e56d870d0bd2178c72e83d3238e2baa002c1c715b604841cd81490cde0d740418565000a07843fb926d25520f44833814d0f45078656d802506ba082488d83ff03c1082656d82a6800b020c0e38adb20ae165c01281490cde0d74386800503ca1b8416f88931342268c21a89a4800b020c0e38025029219bc00291391ffa436c24389af134e26844db89a3110e26ca0f0c66f0cd22bac5f7820e800b020c0a48565038e2b6c09080250cde0e6c1ae868b08220f3c0f08e1320d2173410480050e0637322e6c6190b9a08420f0c121236241a438185e1012a031459f851b123607843c945e181d24f444908f7f104d15960e3860520ad0a9e090883e8107071c56d8121029219bc1ae870d0aca0a9c3458411079e38c42d485e1018a03a40418da30dc21a7441fc7030fe91b869368b28854f446c38683ff0dc20a9c41f813385da04ca34ec35d038e05242b284df15b60484012866f073617ec3458411079e38c494d85a9236241a446382090e061e4c486803b04d61a72486cdd31bae376c24a8b588f272d6c5be8df48d3b37fc6fd8ea7092a42322b2d0570e1a182420085650d3a07fc02891a10a01159682b8609035e19bc3868401121a2bac3c9869d0a024beca1080c308be1f9c31b94990aca06c2486c90d25e618fc00d8ee70261052649e892700a62a740e3805306ba052454f49418e622dea49ec1c70cf6249c02980251539249e02987d68b534f442d449058a86416c47fc42f1ce123be3868e62918f1864353484d909a273a0e3c8ef118e071a477c739038d213652e812110f602546908992838f071c54b873d1099233e1d38aec918f278c442c36f135521be85f8410909b071c556483380924bca335c61926c1071e0e389048c5f19ac4d2409d8c3218bc386943d16524bec7f891c9042202745f7462f8e1a00b47f8877287170e2c4d045579646265a0e3c62f06ba155c72e83d30cae071a2abc62f0cde155a370c3ff22362baa317c62f0dc2080433a863d0c72415c1ae88330b811e8e7ad87a290670e9c38687f720ce46f454990350b0d1fde208911b25ee2baa317c35d0c5d17365f788ee845b1734116462d960a18b460645cd91fa17323fac241124d1b861ae86e107a639741d3870d15da1b0c0999101005a08b4a0746e186ba1b842ab47e7889a117c71546e18cea415c2e086e128fe1dbe0cc863e8dc3415c31b870d08c215e42278c248c5f0e9c86184010f2518b60868cc88aaf014c67b40738f0e046a029c053230601ca1b3c713109901ce02985f311d601ca0f5d2730c6901ce02985f313da014c66183a50aae014c2f981eb198601cc1d38aad03da18ac10089cf057e0d9c090887b1b9e1a0433c87311562391c6a5860a86cf014c2f98cc300e62ab40f5862b06ba1a0408b873115621c442f48f3f1cba0f4c75182b506a507ae0298cc3074a18b41b3855700a6330c03985f30c5608045ca81eb0c5e178c1cd8c03074e34ec5f48ad710f6241c09f8da08c5f014c607862d86ce155c2f980531986165c0f68a6f073629fc1d38a2120a6264a2abc0530be626d21b3c05300e618ac9f1407380a617cc9a9405380a6009c00c80290c560d7403982dd262e231a16ec70d1cc6155a039c053003200ac386862b06ba0b741b387210b7a16e423488cd00e60e2c21c950b015202d475c82db164623ec467407380a60d9c1ae870d0e4216e41d3839b016e00ac2de84810b2e0b7431580730cf60524316436785ba18ac029950b01520064059806f004e01c4317812306ce07048e78ae9048234921b3d05700a618bc05a80b300520d742e08673045a2bac1e983668c5f014c2abcf77016e02cc2f842dd915a014e02982dd0aae178c1d18c648acf1cc4425455780a60b742ab83a50acd18b69fd862d13be276451d89e88c5b07b4316456786ba014c38687210b7a18ac33d81490736159c2dc83a727f6165c1e5862d13be33f44ec462d8c5a1cc44428a808acf0b7402985670bc60e8c4a0460d8e1a3b8a2b3c05305ba1fd42abc84b0e62178c4f7438b8c5e289217ec3a916590b7602982fd0ace0ea402982fd0ace0d7438687210b72165c30682dd10960e6c1d3855716fe15cc41990490c5a0e2c600462d83da2ce21c5cbe728ee2b5216ec05306ba0bf42b3860d0e1a1c842de862b0cf616e42cb86e1075a155c315873113de0d3c1cf843912ca0b7441c88330e7e217c3f4862d0c6a1b9c0f687e713d22f7c47f838a8dc3014c17e83a50acd155e2ab855514e51836029835d0e1a1c842dc83a50cd5159e1ae870d0e4216f4315867b0b72165c30686e10ace292c66c84390ae220e442f8e831399159e315839d07461fdc1a785e7127a21bc39f856712ca2eb43b78c7690df1aec43847f78746) (ReplayFast.packedGroup 6 0x8e1d1837f00820c54011866f0e160e8c02981350272040c00d80c12042160c49d91e50861014e1d183a9073a1c2c16d821d069e014c94185890c42047c7b880c10cda35c49de411f8e1644b41d1839d023e15748fc411f87460ea416a839d0e164ec4826830d0d764eb475682f715a6120c214405385aa11fc7a18ac30581008e18a83a907460dfc020866f073a1c2ca70856500a64a0c2c486670ac6054c01185e7061a250c69586c7275a3ab408f87910e56179c2f487b505b645bc2ab84cc823f4a0c16a860b19c60d0c6de81b109063d0c7698f0107662c32011c58925060e741d183e71dbe1e4401187b51aa245da029c3a306fe0c54020866f29c215941d482d5073a1c2c08f83eb0bc6179c483830d0bd234ac2b387b500a61b1c336837110ee1834025855680a70e8c16a80530c1a0dc22b3c5cd225a065431243eb87460ea416a856707d50b46168904c8c1b43847a145e1857a0b0c4e645cda1a610c216dc029016a08ac05983e501523ae416d866f117222f445688dd1c5e22c22d4c34f1afd15961a783a3195a0d3c634404187560104059839d074602d41f28027026a00a411780a903720c54491411f815202cc0dc80b507ca009c09a8019023e248a241c431266e120c266c997133a266c4d189a91ca226c2241c49711110fb66e089788083010433d43cfa9aa396414643898036454a156cc7909a908761d18c8280830eac02041c79d264752020c3a306fe1c7c1d4821d0c7a0e8c16a8041228e186410e81c706fe1c74156839d07ce0e240de847f1e8654440118eda87130c2c1ce86190df20e2426686a709063fdc67185a88713173468d8894855b258c22e8fe1079d01061d4821d0c7a08741d181c707d20c541f6839d05aa0ab42b293590f221b2431585670bc2137c3068f4307123cbc7b28fa10082364a306c3a3073a0f9ca6a8f0117321a144e5438987122df22f0c2d517de08bc1328f431e0241a22b3c3a318e515961f3856500463b4a2b2c6c91f8e1a8ca0042ad87ce1b2465182ad1e423e4411f89a087db11741e7d283074635642f7421d87460dfc38f8313062a0ea40e383a304220e742c483e705aa08746ca83cf0d920f9c65182ad1f963e447088f211f8215bc11f8b54843b0e8c1bf839d0e3a0844185821d08620fb2244d29b08610fb636483e719460ab46398fca879f008c4aa41c7862a071a187c2a92099071e0e383a306fe0f3c18983a907460b541e8858906e23d0c9ff93d90e7e29b42cd8a7c838f0e8c1bf87090c6e18f40e3830f009e3f84a0883ed2455071e1d1837f079e0ea41d1863d073a12240e383ab05aa178c1e8929b06e23d0c2b385651449159e48585670e7e27cc1098a328acf281c1098aa08acb1cfc5738ca51846311c3e28c9c87672c441d98b0e838f0ea40e34429837a296c7b18f2d23ea3ba20e3c3d107560e8c16a863d0c6e4a6c3848429074606f416a839d12c6118422e8f35012e241c52d8527038e3d0c4c4897f0b3e2612244c3d109120eac3c8863d073a178c483929b07461ed42938557a29245da293c9a1134e26bc60e8972891318f41d1854707520fb416a842988fe0fae7a1837087a30acc76b904c879f0e8c8e8438b838e125469e4371933e0db639f89b286d723dc7d742fd9af212446bb42a78eb61212104cea1092a3a720fecd79092a35f20f0ca4f154a11d454041d18a4e390a094c6bd1e25048e38883d31e0502de7da80da813b50ac4e740718dde256a029c46323ca38c402584ca8043042446d400580a601c48c180050cde0082002c2e7000a02dc05a80b30152009c1ae8967272a1324636407180a60014010836d0cde014c002836d109607840548019016e02cc05a8967004201bc015802700e20d744b68489054e2bac549813126360fac8048675230e0e2c0918b1f08ea181469e817b114d014e002802100a619bc1d1809c80a70e8c029409d915a23ac1b788b480a700140548019016e02cc05a8967005222b41d282d703fe43a2010c00500a62372002c021013a00143379182804300141d58053000a082417e809d0e260b9c1ae81fd201219cc010836702521e1c32885c10df2178c808402183fa014c002820905fa0d7404e82e70c1a41341f08673069e0e74804871306360ea40fa90371faa50f402b81d10ca2197402486f9085213fc5f5802111de178c2b44021a10e06f401041fd84123192094c09d06ba0014173807386ce089c039409d800a0eac002918306d6001404e835d0e1a04a417389d0813b1c341b5800505ce0d7418d8639165246f4833809c825323bc33a81290e1a0b9c18d81f903fa344c7f3872086d70014104805306ba046417ec37115390466173870d05fa0464173831b07522caa104c3a3000904c63768130800b00141e880530fae19d466140058412001434480050cde0e9449342098cfe0d7438683cf0e4219ec477800507a20a9c0f0884b071618bc23a82090bd2155c0a4814d15d60f841b585e90c06140427c80890a3603122abc1e1054e11d4382835d079e23bc317870d0e42165c47f420984120f461d28004879f2c94002420f8b76415a0e3cd271cf2349c6a28db0829b50dca10904c829318740fb863e813b40cc37c4005800a1c54661809d06ba053204ed445000b071c1078711000a05241ae8cc30e4239ec15385bd0cde)))) (q (q (ReplayFast.packedGroup 6 0x109c31e87830ec21a04798867705223d2c285876c83a70e4c7a880e11ac6020401b80c70d4a017a040c3931ea2039476080e11ac6039c79c80c70eaa1d840e983950a1e377c10a8f4f006e180c3528917009e0d6426f80cd01023bbc134826d0c7a2af479846a5891606fa10ac49d092e3d1c10a8f48872b0e547a7849d092e0b647a341d381ca3b0446e81d285b3527c7a441d38eb21e843aa87610ea61e2c0728ec101c2358c0738f39018e02bc16c8ddf02be1e9c7c781a30d5e3bbc13483f71e624b2c0e98f4507064a5c8c68e8a85b31d543b083931ea203846b1803701ca3b040738f39018e02b435b80f900fa45c435782690d4903e60ab815b1d1603e416c474f9e3a3a2a391d301019a09a413686a59dde1a9479846b79e961c8c7a484ab1e961c8c35b8f488e471d4c40383931ea203846b1806701ca3b040738f390a1653c47ef864123623d1235bcf4b0eaa1d841c98f5101c2358c0738f39134208547a388eb1495143e3ac87a102be42221cac1830f8e3d121c9c0e11ac600dc06388e50726245c02f83931e92143c0738f39052e03846b1806701ca3b040638753072a21640bf8e8a87270e4c7a7860311ca3d1c0738f39052e03846b1803701ca3b0405880ad09524a6c240866120363dec32084130b963d2c391850d09ca1d3c2618e8b103e20841ca88570ed2220c35b88eb857e495a1c9c0c701ce03846b180e51d8223947a38037093a21d447587590f421d543b087571e7202c405783951d16056c0bf8fed0d5e01fc03e81a31b063d2c79884df04d20fdc2878d1b25963d147a48393084623be2559022872b1d543b0875311ca3d1c0738f39052e03846b1803700ce039476080c711de3f7c42c8f450302392407f88f709ca3d2c2ed949d02aa055c35783951e6123de040807f04da055c96e8f3091df02b405780a90a1e14347a48f4b12a2176c71882f691d71d543b08f391dde1e9c06691711bbe13940ab815b1e96239e7be8e8a91cb039c79c829701c2358c01b806701ca3b04063949f1e92143c4728f4f092e21d43a988dd10b12396a4f8f490a1e039c79c829701c2358c03380e51d82031c25788e50eda1d84473842780a200dc31e84271faa09a40408f8f09be377c2bf888691cf019c01b8669214123960728ec111bb05fc0c08e8b08cf3c44724442788ce109c26f8f0b1bbd236e415879b01a617f40d482c31a8d231e00281e7166922c60cd945082132b3c1668c1322ca0422126cdf1174209322bac83b0ae9229e0028a088cef13c47fb86770a8e421423194dd12a64a1a44ac0d123651f5e3eb8ed291273a9451e48878c7a118a0f5c10d03d521de1f38f4290ab176ca5f484b8a2a3db241fc6f30dea0422413c57f28311fde39f89ea8fcf0074909406b80d647f2232c019005611923ebc49f092e3f0a3d1c90b1f0d1e4e3ce878d01ea051435ec5cb0bdd19b678d8f8d04e236022d4c71516ca036a18bc317074627644a7800513e90c5e9ec8005062e2d12041c08317e60e8c35e8c66876b0dd40114083992e1af4633866d1842020c1bb83b48107325c2d486bd18ce4fcc3368c210e6e3264041893e8cdb325c3d18bb50cda16a43c98c948f471af41d28c668f272d5c3b8c2bf0426436497e46ff84961bfc81646bd8e7e325a1b4c2bf06d119b65ab800506c230822d4cc970e62326c1a7866f076b1cdc64c436983d239da158c3dd0e59098e24a86bc83c7444424f8f2883b319bc2af86730b5207640de900f0b721bbc39085630abe15ac76f834f0f26440476e837b063a098c15881e31b1a125c6c542b19d5e125c75a41e38562125c73281e31c390ac673481e31c49098e24f84951b1a3ac47338e1f03c73eec8da909883b3157c0ec85890b723a4c80641d986d215e433985a90cde1e8c2b083b51b12119c0f187b50cde15842af86f70de619b474981d883c70eb491e41d9875a078c32b81d90d2e06c20f1c77103c60ac44a482628cdb19cc2d486f70de61bbc0d681b30e420eb41d5837b0402089c8a645a98ac247721dac66f0af201441d583ad0b510d7e002835f13a60ed44cc45a98ce616a433683cb215116a62d4862f0f8b3c2424b8f0e8f4719bc47380b30152070400c80291cf616e41ae8589085e1e4c1028eb90f46542445e88b51162237447d833e8f471e4c2dc93708f2716e473d8673252a008a3c3c5e70bd225ac062471787021a4a370c1fb03ee00ca364c37b0e1a0e0235ed0e700bd1a9e002835e8d471ccc4ff469d85ea0e62345c0d100c91a2615a865712390a4e036850b217908d614982351c4d1a160028b51282d19b638b8b4d17e207a45d542d1864e0b42334d0e91fa118be15e83708c4b0dd449742638742098a310c4570421178680d8d9507d213e22e6ceab0901159e2db928a8acb273c1258a208abb4ed48eb8e7e8aaf120c9e988d284bb0974a6e90850385133605780ad07c9120e28284e121750ef624683bc885300f402f945301a23b121f5c8fd20390af615e85e1137d0f9e1f38889047e08ec71e42bd857e0af451a43e79112162c4728e4087671cc453e437f896e0d0e28f93a6862b29f416dc73f1455087682685e90d81008e1d583a306fe1c7c01141538e7a26ca08fc73f133d008e189802280a71cf43fc40238616008a020c6bb147d008e1d1837f00460e7419382d118c9) (q (ReplayFast.packedGroup 6 0x74c04081a708521d4c3ff80851d8200047a680ad02b6027c7458f4b020a053c0efc5cb11a502160428e8b02ae002c7a38001034e3b0407c81d301023d340638429007a3d743a98759290e358c3c587a101be069479c85fb07ee0bdc7a285cb068a051407a8e48810b055c0058f470002069c76080f90dea1bc437b81d301023d3406380af08523d743ab8d6301be0a0c04280871e720e5c4a88f311e96141458d40f9830606047a280eb868a3922005c1a71d8202047a680b104be39240058f4f00b203ac7a4409f82be03e202cc58b0695002e0d38ec104be39240c0800101023d340638ebb1e92141c35280df00963ce404f875716363cc40ef805900da01a47a58e8b020a002a02cc001034e3b0475d8f490d4a037c79c825f1c9206040408f4d0a0e031c025809f0eae2c6c79881df0dee0bd47a280551ea21f44845810500b1027e00081d301023d34063805f068200e40ea863d013d0bd60d38ec11d763d2435280df1e7202047a6850704be39240c081d307ee3f7c3a9879b0682438c259863d0bf60d3c7bd425f8002040488041a7834e3d1c05480b1015e383479c80ad1b7a358c00086f10dee074c0408f4d04721d4c867839309be138c7a5841d10aa4e5c745868304be22440ae8ddf01f6013c019874503be3bbc9508f3084bf000405780a904d209c41368eef1e62075402882f504bd069e05480b1015e383479c80ad1b7a358c00086f10dee074c0408f4d018e139c0d38e8b1eba4c040ae826904e2377c77780fb009a1d148dc84130c564d420d3c0ad015e02c46de8d6301023d3427380a91c1a3ce40e981a726010a462e58290834f000437a86f10dee02bc134826d034d0a464698f4a834f0e5c798409f840a0c446ef40098bfa4322000c2911e8e00247a781a71ac6037476080811e9a17f406f8f3903a6031c05680a9072a3d24283809f1ea20a5c36c8d1108fa544c4158e49000200e401d8fdf10b204e46ef8eef1e8a05fc07b834d1d1644b43a285d900b9027e0408f4d072a3d2428381a71ac600247a780dd1d82037c79c81d3068e21d43458001084e027c7a2442783063f7c46d434781023d340d38d6300123d3c06e8ec10bfa037c79c80c70eb21e8404f83471e89027e058872b0c16027a1cac2911e8e02c4075429180123d3c0d38d6301ba3b040408f4d0bfa037c79c81d3050610a43ae88310906109c7a541a7872a3d1c14880a9016202bc0d38ec11c1a3ce40048f4f03a602047a6823926021d4c3ae826904e209b43ff88311dde3cc488a927b1ea21a0c34887ad1e950e5614880a9016202bc0d38ec11c1a3ce41c9c1d30eda4c021c2c5051e950a4605480b1015e069c7608e0d1e7200dc0048f4f03a602047a684df09c6139c7a58f4729961a0c1488f510a120a5c36c82390ea6206435a87332a250a4626f80811e9a138c7a584e71e8e107442a8e8b29961a0c68d80a9016202bc0d38ec11c1a3ce40e986b710a63cc437c829104da1c941c282510cee1f0a1c2c383070a3d142009092834f00dc0048f4f03a602047a685fd10ea1d543ac875d0ec21e8441886d31d160e547a3839309be138c0d3439383a602047a680c7015a3c2c03f85311bbe14141c9439580123d3c01b81d310ea1d7441887550ec202047a685fd015a139c7e784831e160e5207cc0f91bbd09d60ad85cb04ea3a2a004c5351ac602047a687a71e92074c05880af01521a947608e0d00121e0c3b186531e8d1d8e0f280a9016202bc7608e0d1e7202047a6803703a610543e387630ed2202c40188310f5611ec22087b30e0a32a494692908f8f02a405880af1c1a3ce43028037018e21e403f826904da055c79881bd07364b2a3c1cf391dde0d0487680cc8ca712cc31e834f1f45002605480b1015e1e9c7a485350d4a3b047068d6301023d3426f84e309ce3d2c7a3841d00121d5c3c18340801314d46b180811e9a139c7a380a9016202bc3d38f490d4a3b047068f3903a620bc004852d8a5a1f1a004c4df0a6a358c0408f4d09c63d2c68d81d3015e34447a888530d6e194c37c872500111a966b180811e9a141c0e980c70d4a1e7c417881f1e8e208429886d309be138c42bce8b034f069c7a54821810218047a6481f8a0e139c9a345358f4e3d240e980811e9a031c06f82831e8e012c29a834100be00e46ef84b30afe221c0448f548a6b1e9c1418f470ea614d40e987c78966292a29ac8070f4e03741418f471d82037c79c80811e9a3d2428381d30db23d4425985351e8a46c43208653225e15e44b48f4a8a6b0ec41fb8fdf082224d2141c0dd1d82037c79c80811e9a3d2428381d3018e02c4057803d24aa017c32087530eba1d5c3ff883105061b647a891b10d9a3d1434181832a961eb479886911e950a0e0408f4d01ba3b0406f8f390a0e074c06394c50a6a3d2c2fd81431d1601a40bf8fdf00aa2c6c7a28f5105063cc23d3c0b1095a43dc94d47838c7a12cc584476d84d209c41368eef1e62014456446b789be139c5d3841d1e8d1a960e986778eae08e21a0c66906823bba287c15b1d15109e0e980811e9a34447a8865529a5074e0408f4d03a6127c7a743959bbe0e4e07c8f4a83a702047a681d31d76126c7a341d3a266020606380e701c2039479c8d631d82019c01b83931ea20204a19805f11063bbc2458395042a396c0e98f49122e) (ReplayFast.packedGroup 6 0x122c0ab8fed1ac605cc0b68ec11d1634cc43a4007800612c4112400381a600247a3804f000e39247a683471e9e000c2fe8ec1044a122c0088f490b16064c7f985cb204a1acc74585db1e962b840d484df01e9000e0048f471e9a089406980651c92000c28381de80cb013c003c0f72662402a001c00300123d1c1a38f4f000e162c7a4841b0a3e4864160940c800f000c0048f47009e034c0088f49000e06147458167247e0e74891405989c6358a008c0091e8e129c1124007868e3d3c7a682250916409c00387532165001e403877f08ee004409740039e9a3b040048f47009e0d1c7a782250916000c00381bb1ac5001e06c800100de4ccc11084df09ea3d2c03685050a6220bc4168757103621d403281ab000e3bbc26290bf0502243c79c8da7084e3d12001cf4d1d8200247a383471e9e0894245815706a2358c0b68e8b02fe2bf40018e4900b21e4c7a482c1072b106c90c435181b200dc11c87550eb21d843d0807f25761b4c26f88568007055c1a38f4f1e9a0894245816d1d1605fc57e879f0f3a1e843ab878d10ea000c0a285cb20563d241c98ff283bf129c7a441bb81a630642878988801300040048ec103223d341ca81ba801310bc1a38f4f1e9a089406985fd001239240cd84b728a640ac28f87530eb2172c2fb87ff23d61e842ab900903be3d2c2d38e8b0846534c2eb86d32042358c0238e2a801306047a683471e9e17f406c82250916000401e945300121d643ae83f10f4220c41a48157088e42ec29b89ab0a120b0c7a8909b1e71077e28f8143032e3d2c0ef85f080ab000402a82951ea2369c7a243479e9a0e5c2098ec108020d441a344478002137c27382211ac510f6339921886a306047a394530eba20c43ac87a101b20894245800106a2358c110860109be438c39f853686a3514c3ae883101b2122c40f83508803104c7a38157080110a60bc8d62882712cc11243979e9a08941cb83f589663d1a1cbc00122f20e560ab817307e908961128ec1000206449974225872a08941cb83a311ae25fa1cbc22501a60482112c2251e8e055c1cb8f4d080305e41facf5d1ac50e5e000900486230c446b54395844a3d1c000849b122e153c7a6429388320a4ca7884c5051e1aac34192791ea1089611280d3009e48aca0c43458c6e5042112c0d301ee39241128f49068a17047a743458b16125c0414225809e034c8ca822520c60fa430b94110e16323c2df4225844a034c02791950c6e106ca08865909090896069804f2661034e1ca8f4901a6106c11291dc81a7034c7a683451e9e08941ca8f491e8e4a241cb94530eba20c4241834a83273fcc02c90251d821acc0c98e8a872b0d147a780d31e9a124c1128393010508961a28f4f01a63d341128f4725120fd47a4839307290fd6a29875d10620e5c2418f4b29a63fec32a84df1ea2142485d4395868a08949448f4709163d3c0698f4d0ad60e547a494530eb2211c2d783978bfa3b0428f900c872b08941a280d308de12da112c48b068a3d3c0698f4d0ad6114422384a71e920a246b182251d8217f41c98a74851308e43ac875d0f4220c4144858b1c9251f476085fd0da63f3474584e310aa3d2a144c2390eb2211c3a9877f05d616bc7a585fd1d8251f442a82891c910e4e2c58347a42239221a2c0d31e9a15ac2bf8f47068a0d1c26f849b007a514c3aa880111660d462568f48868b0d4426f834486a3034c7a6857f1e8e126c2b5803d28a61d5440088b3087e3d2420b834ba0363d2a1a3c0d31e9a0d142dd8a550afe3d1c00084e71ac608941108ec102ae05b4745817f01b2514c3ac87a10c020692148d45309c2105c148434581a60d0652d8f4c85234cd43aa40d381a60a4217ad37b14e50a4600085150a99097e25a8f4e82fb0004288854c81eb08946b140d381a603d47a4844b265503d6069844b1e9e137c2b582911e8e4a24247841504be14e42f8817d033a065c0cd83511d16392407a858b025e1e043c48801109210f427485b08523034c7a7845108ba0a4424b834f11610bae24b81a8852313c47a5845d08a2034c7a784df1c92125c2c5834f29422b8440685cb0a2a17d4812819705131acc7454283892e074e2c581a9a9e608e2069c4df0ad615fc7a3803d0352074c7a48917116620143ae823900be358c06982891e71074e254851323a906a67a380011d8203440e981a90a9e245a12fd1cb1e92123c041858b1c92066c9e041d381a206a401e805f0eaa2004459843f1e92104c8e541a9807a122c254805f1e921d5440088b2834f048408e80fd0b01056e25a8f4c82074404a70810302462b742f740eb81aa01a4200840d1e8a3ce482882951e621d1c334863d0f51021681083e88103142471a8f50801715fc88c40018002074c0408f4d018e069c76080f900163d1c214803d0ea61d543ac878b0ec21e8412f8e8b010a3f3ca4381a51ac617ec06f82f71e72172c1fb81451e8a03d4075408580163d1c0e98081034e10a43ae88310eb21e840008ec101f23d34063815b1ac6037c79c808505ee17ec68881a91ea20fdc1fa8f44810b056c6b181a71d82097c74581591bbe011c00080fb00163d1c14181d3010210a43a987ff010a3d3405485cb11a63d2c21182eb0239097e0058f4703a602040d384290ea61ffc04280011e9a02b4082814f1e3a0a420adc00b1e8e))) (q (ReplayFast.packedGroup 6 0x5b628880010c0612d42a440fd8006377c0ac80fd1e9d056e0018ddf09be13cc093cf0b1ac5035e0008e970a22000c6ef878f231a035c79c8e2305520f2206bc0031bbe03bc0bf878f028a172c06b81a50bf614442f8412585560adc79c809f1e8903f60018ddf02fe2bf47a680d1050a3d1ca4f8ff71e92172c24b87c881a705fc0018ddf01de39240688775050a1e3c7a38145019b172c7fb409f81ae4562003c12f000d02060018ddf033606440cb8e491d823a2c0ac8348800f001c7a385fb1e9a01640048f4a80b3514c88b8482801312b480d40078c1606440018ddf000e39240768f471e9a3d3c24c856f0bf60004a2980d5119a1d643ae8779108e20c40ab85b5090606e428f87151e960314a698af519ad001e305818d1e8e3d342fd94530eba20c42418f4b29a6196432782ec8007001c7a48003005e03ec07e80091e9a144c47740098006001c7a480591e8e033428486651ea1000e02c8f4701a63d3c24e809f1d16020476080591e8e002400185fb000200f43ac87a10da6358c023933307520472040c0591e8e034c0048003000206443038f4d088e02040668d630a124ccc1108f5107520a2c5d0951d11aa22ba04fc05901a6002476e81270b020e74090403d807a21d2003c0591e8e034c7a78009000617ec24780070ad6160407e809f1c92162c1978843100e1dfca5086b30e9e3d2a04fc00700b2034c2c080fd2201001e0048001000e358c999809f1c9203dc1d48124813f027c00180d31e9e01647a3848f08de162c041853f096d001e04f80d31e9e01647a3848f0006056c7a6853f000e52147244007813e016403b800709fd027e0698f4f00b23d1c2478009000208846b1809f1e9613940b68e491fda08e43a987ff28fa1ebc760819b04e905b604f8f4b000200241108d6300b23d1c0698f4f091e074a04fc001001208846b1815b1e9a034c7a780030bf6001c724858b0c0e3b04473889b0da5001e0ad8f4d01a63d3c02c8f470012000c303819b293a3b0404f800682b701647a38507019901660698f4f001204bc7a480591e9a1e446b1815b1e960e4c175415b825e3d240698f4f092e01647a6841d09e200243c88d63025e3d2411c87590f42211c0ad856b096251ca0adc0d31e9e002400185fb065e392407b947d1e3a05f202cc12f1e92034c7a780090002124c02c882f0eae05bc7a5815b0472358a0adc4f5044101660978f4902da05cc0698f4f0926141c02780030bf603540ad80590a62358c7a584df047211ac3ac87a1108e18f44a285b30b16392442a947d02fb3a2c3698ec082e700248834059800617ec06a815b00b214c20b7c0d31e9e124c4058393294105b60698009000205b4017841d08963d2c9348d6309c602020b6c56b1e92034c7a784930012000c2fd800101aa05b44178757108a08e40d585b51ac63bbc38a82210c7a1144340416d81aa034c7a784930a0e000c2fd815b0a62358c26f828882cf146ca5f8e8909be358c06785308103034c7a7849f04721d7441887590f421d543b080c90012000c2fd85310a1214147a88f4b1e3a01d43918e8b1e721b4c0408ec082b700243c88f4d000208840698f4f000617ec06a849f00fd04be20d80f5894e4772069c0d301ea056c0978f470afe106c3a69472825f000c097815b01a60334282834a82b712b406940f5800603d4097c6031e9903d6001800100120884069852501ea16dc2bf865e81eb0004004933307520482069c001000600242fd8f4901a603d47a691330a0e03540668f470afe04bc26f8531105e1d5c11c81ab1ac63bbc1459332825f03347a380d50012000c2fd800124d251cc6b1841d04723d2c3ae84e3042d03d6301800281a73d240ad850707ea033600480030bf6111ca29911721750026004842880ff137c27a83850a61002600480cc80bb3cc43578f38806f128c967400980ba3b0401b80c900123d1c00181570bf60004369879f0f3a1d5c3b0823900fe122c26f91550c16019e75d913280bb00247a381570006059c0d681b51d160174a3e8e4880bb181c06480671e9a017402185070a0a3d247a584a7203501767a680c90ebe1d4c95d82391e96122c80d9132808706143bf878b10b2426495c828f07760c741c183e51e890026064800300123d3c9088e49008610bc0ab85fb00023d747a686091d820d243cf879d0eae1d8411c807f122e137c008c51321ad00260ab816f000f3a2c00185fb093a3d7411c8f4d0eb21e8436986071d81000e112848b0006001c7a380090022055c02e84df09e6358c0218064819b05bc745406584720324905405d800605f400440118012000c000801109e60882008c2250006122c6b182390eaa1d84004851100020174777854d09be004202ec00300121444000854d044a122c06984df260209a418c842080234c0406682691cbe3ce488d8e22801300240038f471e96105c0018225091612ac7a4850b0022358c11c84e50ea61ffc2618515033610ca008cf4b044a000c2558f490a16001c7a38001001200f4036848b00de00440b9816d1d823a2c068887502fe1d4c42c851503360a3c0624011808e034c80580099e96001c7a38003044a122c0008e49096a12ac7a78f490b1600f400481a92942358c4068811044240943ae84df0d6621d45708e8b1d82172c0c5805c8013001c7a3803d044a) (q (ReplayFast.packedGroup 6 0x3d448968643006607143a180f101e61bac2ca405580de00247a5850b0832201c23c806d000221641478055018a3ce42918f5100d61aac79880c90a6501960018ddf02be019a02ec0d10006377c7a3804500123d2c0038f490a16106400a805d00ca1d5402f40659002206c0018ddf008a00247a5800100d23d3428a854909be019426140699002206c27088d300cb11042e5862b227900562598015096601767a380091e9617ec30180591e99005625a8f47091600247a580071e9210642858f4d01b21384a2992550ea61d743ab8641100e1ffc41888d3098a0ef42e586a11ea2148c3658292800f12b4000800300263aec28f8481084a00542c38006802b005400080130681005628f84810002000c00985210359004e28f8603222500260048d6300ba3b040018ddf02be019c009815b02d9002600a8f490012004a00ac05d1d8201942798f4d09be000c6ef80151e8e0234745806902fe056404c80cd0a3601d4000828f018a06747a282a305360a547a88f390d2209f48b58260819b000c6ef805d1d820234745815902fe01a428d806509e63d3426f80151e8e01d4000935f0742026414780c5033a3d14151829b1ea21a447fa4099891a141c06c912b0e7a46ca046c1710002176c78e80cd120d019628d80651e9a017476080031bbe023404c8f491ff625442e587c91d1502660328f4d0a0e00547a38415011a017476080d90006377c02284b928a649543a988070f161eac38280990bf6050c745806901de05fc0ac8897028a46343a18fe30ab20b8c30a9046813301947a680151e8e514c3ac87a10a0e017476080d900ea000c6ef80010102031414780991d16176c42a85f909b200bc00f842b0d8205049408092813301a40bf81591129023600a8f470916123480d8f4880cb05b4009405d802601946b1805d0a2213cc0b9405d80263d3402e80151e8e514c3ae88310ea6201c3ab80d500ca358c009800108f602647248ee7011a063409c801b1d1601a406781871e8a146c0b583e11f45033e28380151e8e01d400090bd051e031428e8f5100d61aac14b8f31077a3ce4064c4df25bd02662838013002a3d1ca29875701aa0004302814302d63a2c1478069030a42f2032c01500ca122c80d891680cb000c00a8ddf01323a2c0ae8f47008a019426f817c8133052c009405d80123d2200ac0130006377c00a8d6300ba019c0af815d1d82052c745408d81fe3b9a02ec18f00250056025800109ea02441d692f48027000c6ef80131d1603bc02e8d631e9e000400a84f309ea3d347a38099011a03543bc81591d8206448c240998006377c02e8d63002a13d47a384f31e9a162426f80131d1603bc0008099011e055c06481771d8102660018ddf1e9e15bc022849900923bbca298755100242042218113012b07bc58a40158a36000c6ef80131d1603bc02e8d631e9e000406b8f47002a02540498157003e46bc14284d50eee02642e591da802b000c6ef80d71e8e011428d80131d1603bc034805d1ac63d3c000826901a6007c02484d5272e3bbc2e58683093a1f24760816b051e095479881c9049e1f0c3ab801528a610547a680cf1e91034e02e8d6300024ba2064c0031bbe3d3c0098e8b01de46bc3bd817f05323d34064819b01a5035e02e8d6300024bd41d69268802701746b180010bb6065c00981571e3a0544066c01b073e023a009c0cd1e9a3d3c02e8d630a36176c7448f470932000c6ef856f008a065c0008075018a035c72480ed235e1ddc3be90cf100e2014a528f491ff6163c26f843f002603f448381691d8217f485140fd8d060a3c1c1825b04a63cc206bc1970bb6146c03a800101fe055409a83d92729033602e8d630bb605c4a4d405d9e9e000c6ef803f00ba3b04065815f00ce033474585db1fee3d1c2b780d71c923a6c2fd814281af176c0b7949c819b017476080031bbe057c0338f4f01de05fc069819b01921dec8d780fd1e8e1e747fb878d1a9103263cf80d680bb3d3c03a80031bbe03240828f49092e08e40848e8b02ba0a1402e8067019a3d1a084c5db201e3d3c0828f49092e03247a6806702ae043a082c191000201d400181111d16176c152806702ae3fac0a78151020a0e6c08441118846000c6ef815d043e06aa087d49d1c92162c28380010bb605ac483828f001a06241c78f44819f12aca7340678006377c03380ef1d1603b4233406783763d340018ddf007e019c7a780cf02ce019411c889109be1d5413490810222043c2b582fb032618f48b1419384d201dc000819325a2397a0b3c493043e3d22067c0671e9e3d340018ddf007e3d2c271849f00c9019e0dd8f4d0006377c01f80cf1e96138c0338064819f06ec7a680031bbe00fc0d2913300ca074c760852d0006033c03b81a51e92098c3ae88310a0e107403a860502ce050c0d441d39e9a06ec300835083773d347ae8f46835b001c2e041ab80ea000c6ef803f0472019426f8ffb10aa06a62e5805d1d150696252901a83273bbc79c8669113d063e278816c80bb000c6ef815d01de1d4c3aa878b0ec201740a2417d8006377c745815d01923d1c7ae82851e9a3d3c2888173896a11b202ec0031bbe057400081871e8a146c0c78dc500b905be1d0815482b713cc0ad8d630eca1e840b9816f1d1505ce06580031bbe057c0bf91d30da505be0cb85db0cc1) (ReplayFast.packedGroup 6 0x84c3dc929080b300dc4dc820100ca036438488b5091601644f185b913d619ec2f485e7057e2bd404085cd018a1f14073860a81b3137c00283d31e7e0ddc1078adb074a3ee44ec89e3040200dc2948f1681af196c946934e81ab115c46085b701a701340d340cd800a2e0406689e881a30cdc09a40cfa03e2aa2066c3611869032e30994548193186c31f40b983fa08240ae8902814f1ab433640a3a0ca43e4725409f94ba36a44c9409987b24c5201bc3cb006d024e2258e94811b051c7054081836e06bc57a8c4080ff1cc4614407d8a523e5203ac73f13ad01c643d905480df001490a89ed0ed62822036c84f0fda091a01fc6bb15ea1c3c01f406b8e2a464406d406991c6036a033c43701710196a5d89ec80bf1cf44f1405d93ba19bc4f289df13b20e941e58cfc80b31cf44f54045808a27744f389df00b22754382855504d227ac39f83cb13ae430472e81f080b341341e680558fee275a022c9dd13be09a41e58cfd008719cc4ec403f8c2e46fc4388ecf1db212fc9658809128500f60868afa802744e400940398e622f7201bc9c913ca07a44d640159dda3be478291051c81004e16b83d7243d002673e823b1d01001e3fa8dd1047e37da001c8170611000600080150006129c7a34003800e3d3c000848b0006377c01c801500123d2c2b7829109563d32003c001095a0052000c015000e3b04000803f0902109401e8f4d0c0e004c01b403d80123d2c01e8f47082e000c6ef80390936514c02c87550bf601a201fc51f002900f691d8015807a00540038ec1001e063409c80710006160c7a780071d8206340048ddf000206e409c8f110736415c1d18e8b0bbe21ec85693fd027e3eda01ec015000e3b040009178806f3d3c001858308fd00560038ec1001e063400a8103002a001c760800f031a00040e0401582ae001c760860700ce05dc6b1400f9c923d240048f4b0006377c01c800f002a00dca504015891644cc00390071d81003e01f800f1c923d240038ec10b163d3c00a848b200e44ca00ac0071d8218140c880031bbe00e40048f4b1e92106428580151e9a035402f87530eba201c3ff883129e21ebc262803d0a6500567a480071d8200247a5900f002a172c27b87af1ac619dc40e403f8006377c01c800f1c9200247a58f490832142c0038ec11e8e245c01f858b03223d3c30280431e9a403ca2885cb0f5e207440184410c5612d41a74043800e3b040c880091e96142ca2980d50ea61d7492a87ff10621eb446994c5007b1a842e5939f1ea100560038ec1000212d401e400f8006377c72480091e963d2428580071d82000426f800f1e9a00547a38917007a00fc2c5825e807f01148f78037901a2044812875d1a6e511a00ace49001e3d3426f8f49006e00546b1403d8c0e508a00ac0091e9600541418f4e802b001c00a8ec0806f3924007803c802b12bc914400f89be00247a580071d82138c2708d631e8e012c3a5859302ae3a2c06a81850a4a000c6ef80ed00123d2c7a4850b000e3b040368191226600e402f80eb00861d4a003c0091e96003c28585051e923d34003949f1e8d001e00380091e96003c2828f4d0a1a3d4400a8f4f0006377c01c88750eb21e843aa88010ea6433c0518503000215bc20b843f09be139425e84bb1ac61f240378e8b032e2e8406281071e62049479c8157254249fc7774015842a3d3a007c0071e9e00547a88215002a3d440078f450306001c7a780091e9601b40018ddf000200e4068887500aa1d543ac829505361d843d08f39174200dc04081971ac617f4745827d1e9a056414291971e8d00de0c180031bbe057c0328f8f013e068c1348f3907e21e5a00ac00f1e8a060c0048f4b00da000c6ef82a3006e358c01f80cb00aa00547a380071e9e122c24b923b1e9100de00a8f47000e3d3c02e8001093e125c7a68f4909ee00da02ec00f1e8a0a8c0c180091e9601b40018ddf0072034402ad07310e900f67a69197075a1e4200ac00f1e8a0a8c0c180071e9e00247a5806d093a0344839803c801f001c7a780091e96000c6ef8001033a005428a8df11e62003c7a380450ade105c24e80d1007a1d4c3aa87570ffe200421f84e51ac601bc6d38f5100d63d4c0bf81810b963a2c724815501fe0f6409a400f802a001c7a7800f092e0b62007c0d10006377c01c819d0002005428a8df11e6221d43aa8761001e358c0af807d0d5e09a48a18f38801f1d548408753219e1d5c06880031bbe00e40ce80010a2a37c479883b100123d2c03791970f22369c4258d9f04d2055c7a8890f051e3ce43e0806b04a24a84007817f236d00560038f4f00123d2c0018ddf00023d3403280d90bfa358c0378da71ea200e402c849f10ea544c7a387530eba1b6402590cf10623ce403f809325be0a1c1348f311dde07243e04007800e015489980150002029a02ac0150006377c000805d0072034402f87550ec2015428a86030a92137c27b812680ab000c6ef803901a2017c3ae88310ea61e2c3bf875700ba00247a580071e92142c0368f4d00ca358c02580751c9203b40c0812d10b201540cb819d1d163d141dd918c80eb01740328d63009601bc7a680150106001c7a480091e96142c20c80031bbe00e4068805f0ea6201c23c87050eba20c43ab859700da00040cd805502fe03e40c18e8b1e8a03fc94e8da7069a))))) (q (q (q (ReplayFast.packedGroup 6 0x4adc4cd905706e1019e0888055135a00942d189a502aa010c37d870b0e1a26bc4d3899b0c1e15544b04025936601544d681111346056c8928025135e01ec2cb81550e7a1cc433989ab136e26842f189a7123e26a437b80671a3a26c203dc9b3227626cc892807b02221c2408589a300aa26b439e873f1356267c2f189a9023e00942dc866715b626bc2c489a70dee19cc57a908521a6268411580671a5626c208fc5e31352055402a89ad134a01149d2407b822201544d6807b0b4626942bb883d0fc60554021811f000a266c1708307006e05541d28144823f044402a89ad00f6168c4d285771072217c0aa804324fa4baa03dc9a700f60d7408881550086047c4da83810e020f0c38c81e522bd047e03d835d0222268c0aa805502b2059c01b407b80f60154088811f02961a043858e6322a1052e08f8055135a05a433e814b1c15047e0aa8055135a01d4705806f0ce6047a0b4c15500de268c02a89ad135e183c56f8025134901ee088815b00f6059e4d9873f074a267a0acc15500860c247758055135a18d4948843702b101ee0aa812100aa222c4b989a3008626b44cb8037208a01ec6b080750afe268421b895882b70e9c1b8411186e204441d28996822304441cd899c822343f44da8fff136e0e9c8a8815500860b8c1c18055135a07bc134870912e6178c4d489a70ab2324c05289af136219cc35d811123ba21c20acc9af0ce626820aac36d0746267a08fc025135d01564d98eff134e45444d98fff136e01544d18155135e19d44d0811f0a5611d41da90b71cf6269208fc155135e45447ff89b700aa268c4d989a7134214ac23a90b7134a17a4331811f22a239ec2dc89a3074a2b6c1d3806507fa102c204899707a225cc163807b1a69015602a866f135d01564d980550746047a02ad1511ffe26dc2f188ad0cea268432085e100aa269c4d98475023e26a41d3839b1a7625cca8a899d120e04fc6d740558e1216e422e89311ed2162473d84310c720f1490887fb0bce17a42a1805521e203141bd83e100b505564d987370cde26d20a5c5b90b761122012c9b322a244ec4d98e7b06ba1cfc4cf8379004a0e9456d89970f7e266a08cc37502310516002941482870d843b841019c9a0f3a068c10101a104d607d8310825b231c87d412b8dda3efa093c0511ea904962de9008807700ec6a9823482270f4c971403f8d761c3c730803e82231aec268410f800a079c10d41098c32007c230916d20960844965914b01861352083c609038d04162048380820707b431a8eeb060903fe704871f1c4903f621b81ed1fae23a207cc901187d03ce88d85f081e316f433d40ef8d9e104203ac0750b7616dc9a940ed86120c1c00282e11411036649280da81a700140f3868480eb1ce439b85b7152901961d383a50b2e015403a845700ca4a0c2c1855301a60e6c1d2842f2406288404f8a8b132629745268aad027e14ac2e840d38b2e01541d2807500ca4a0c49084572012415c33783d10c7a538420482a70736241c205852722920f9c4c2406588ae118408e80fb0736019438491ec80cb118408e802d08ae411403285ab0bc6353c88f8a3080cb115c227859703e6136c132920300c901d62cb85890b02069c379887280cb2aa404f80cf0aca35b202ac931074e117431c858910e6069a021c05900aa010c4f283a700ba117402f85971262034c2c4405f80aa010c4f294db00ba0e944dc89eb297627b44cc82bf0cde279c4ef867513b211d494d805f0b7239ec2048f9a80bb015403a867100ba019203ac07500aa27ac06c899880eb279c02a94db074e04844bb89dd13d622d4032870900ea1cf44f185e3074a0e6c4ef89e1120e275409f867513b24a6c23a8e991d662e7c19282ab05ae03ae06f838a80eb015402c94db074e25dc4f5869f0d42413472e89e907620f344e9866b13aa22ac4f0405980b22794021d4db2976010c4f6405993d601644ed873713da19d44ec852b0cde03ac076807529b6279c4ec8999116a277c94d8475033a0f4c1ea83d11ebe367444440ed93b61cdc4f680eb0cea2764295866f13ce2664a6d904d0d3e277c382812b10d221fc39f86dd13ae036615f80d881d719bc4f3899929b6082c10989d300ea0ddc091405980ea0e6c39b89ed0cde19d44ec863d00b239344cc89e713a6084c4ed852b01d6017c2dc89dd1ece277a075c9d513b2536c6c88547074e178c4bb89e1120e04fc746849d1d210166002905706ee4a6c5f5869280870154012c9990086279c012869f00b20ddc4e9865b10ce217473780d9874a26e202cc0250d3e01644ec89990086279c307839b201227542dd89df13ba1c142aa8aef13a60f4c06bc123040e5082012c62b00b2276401289db13d6035c80485bd00bd035e82684052632017a021c04300b318ac45a848b00b2279c02e89eb004a276c02f808195ea16e4040860b0bd238c202cc641091617fa012c39b004a01161d28036804b01944ea899913ca016406c83a513ba26e421d80450c6a1a7c42d886d1c5a27a435d89eb13ce1cf406b89e3004a274a02cc06500b2017433d405993320e9402c40d980ca1c244ea899913ca03642dd867313a61c844f382e506ba1c1c10992912182216c3f28865066219242c689de80b3019406c89d30e1227944dc803700b227642dd867313d61c844f382bf06ba) (ReplayFast.packedGroup 6 0x28e40ad81c70166007c0e240b381c606e405981bd0b721a142db8acf0172344c99681c481731a140168031023a12041c080b8838f06f42dc86850b6e2b3c166828d04ce00c40e2c4810e2d06ee0d5816b035a0eb41d282cd037a0e7c1d48ccb02da038c00e829e83570eb40d0c3a51dc105ae1d683a5037a181c0d6839f075a0e9456782cd037a17ec1d484cb24ce05ac2db8ccb01c60a3489a8267005a44040d08381023d068624589450ad619cc8d681a082d70e941d681ad073e2b3c1668177037a499c26589450bf615ac09e81af035616e40b58ccb01c60a3489a8025032221dc3d182f51d9106be1d683a509960e7c0e08685147206ec0d741c18b7239ec76f41bb839a16e42bf80b9147106be6468c49193e04fc74f41ad875a0e941668acf241106ae1d483a5070105de60994b301c61ff20b5c18d28fa297a092c0d327d6223c3ed83092975034e9f08ed12406049406990b0824b420c011859702b22bcc06a40d3954e1cdc2d0872f155e315c841909501a6008c4f540d38c561c54069894503ca23641718125073e000a092c0230401014e8168a1880772be46b9402180421c2433c4021804214fc011803b0c1619e4092805301ba06dc1bd82f105e605943b38ce680a7008429f85e70076182c2f486f50bc6093402984f9004214fc01d860b0cf204942228455004623d42058e2b06f5014ea69816b096e25c40ca403b8b7a19e2010c53f11ea17a42b385e3004619e409285bd2632102c2f38c7506f610bc22a817703720b3401d80dd045a45bc1648d2f16fe132c25c934f00a6216c19d83dd2092241c01085530e7e42942e78bec82ef23d42f18eb702ee06cc1f0821d099500ee33c812500464c64205837b063a14fc2de8c7508aa179c1a188f50bd2159c24585e3065606e416680c701ba08b48b784cb00a61cac1ee83af181208140c789b30076380c6fd82a11bb900ee36d8dd700763792029d04d06b61a34176402380a60c4c01141a98d1e1b320d2c73f156d068601281919e86222443b85ad1086201ca5087ce8047014c1858022831f22a411f823b1b95055654481538e7e28b2011c05323060dd438483b50ce60d0c1d4837905aa1c7ca708023004a21dc18a4023a306014c1ba83d10ce6008a029c0530bc6460c3848e7b02aa0b9c0a983ab0c4a441c4e891c306cd0616301869282ab0e8c0d4815307520b540c74153a306014c09283a31cf607940aa815b07520b5415e81270309014e8c181910e3e014a039c2ab061d014e0a981a500e60e8c8ff83ab037a014c0d4800104760684765415382a647fa0d2c073074647fc39e81a4835306a48c141a59366281c1b28a3483470e944e441198476090c00040738322460c384837505ce01cc0d1866f075624bc0d2835306ae0f8c45b4073a306064408c867300e617020c9c1932a2101ce8c1811905ce0dd41d582dd00e6460c17383750e12046445f904d07c60b741d48673069e00147ea81f50c8a477426480570cc21a4a0d4c39d05a1069e109871f000106968c18709029a41742bd82e88347460c1ba866f05ce1c240fc8639029a46f2039c073125d06861d482d483271fe415f81868323460c804837926f1061e4ba89bf0342271a0c2c48b076a122c0c28f730e421c2c6ca9250830b06140c38f071e1a12447849121031f19a40aa41878c0645fc10c8005030e3d0411e8024830f197472641858a4a385410c80050916126c78381851c9a3cec11e8154830b19bc7ea91dc83070b848844181805200640ff417f88a214fc63a417d886a056a0b9c0750b8d000e0c0817f004a05f450d83a3008605cc00181ed14262874339815b19fa2852001c17d1436010c0b981ed2522218c3f188e913e200141d3800282fb287c0be8a210e7e1cc45068a230cea056c1d18a15008605cc509859b0cde287494d8475030600141d3837712f604844408e06830719d40ad8a15143a11d494d802513e253841e8816f0426003c38f8f6082e7010c0b98a1b02fa288450f873f0e7a283450c83a515b626f44f8866f004a050c50e417382e60606510817d8e6e287a0b9c04302fe00940b98a190e7a287a0b9c173144622f42f18adb02fa285450b89f1142215640409339143905fe506873f143d05f60f68173144622f42dc85e31cf62b6c50a8a1713e2156417080fd1926056c2038a1c82e71cc450f40f993fe19bc54a8a91004a1c1c109817300860e8c5178365058609143db87e529020e7407c417393fe19bc548802504262a540b78143138e05cc3ef87bb048a0b0c1d28a2e82e74ab40b7c361004905b60d3858882d304340b3c1ed0612073c2ba87e082b74394099d4ef149a056c52488c50c32292c398873f0e7a293c5128a430e1219bc1d18a470086009449c89c1028627d41ed85e906ee0f4c057813282b7056c4fa8025149624e44e094e90e621cfc5278a25069e0e8c02181430cde291a0adca4b29d21a0c398873f0e7a293c5128a43069e3cfc1e9837720ae19bc72e90cb0c0a10420acc93101b5052e39e8a64828b34bc245892a823f19a40124111809e4cb408e83452645019e37783b50e41015605783e107b640ba012d125004a269403d8055135e19cc4d0859b134d015603d859700ce1c841ae811100aa26b401285a3134a268c0aa80430c1e0f0442d886110c620ec3f18d3f0ada)) (q (ReplayFast.packedGroup 6 0x94006803920ae103c86190290456120443b40859eee157c04240358072056c1bc87e7001a415ca64844b004a0fc41cd88e11ed602142b187d51b1222bc01a80932036472c27d409383c62c4c43b87c521c253546e38ebd1d0e35846b78c0502e9021601c800d20ae53240128581012603ec04281e3081221dc1158143815e440a081c39b0b120e9422e842f001a00e494183a706f20d74001803721aa1f7c3ec885f209218d44c59489150903ce1d38675074a4a2c82f8673089603ca080ca0107de280a079c03906f20804006803920ae0de43f3822f29920094079921910ed03ce89c80f281072a4454a8143138d0036012800d0ce600e41ae9057010605ac080810303da27ec17083010fbe217c31a842f087216245304103801a19bc53b410180720e9c006866f022a19cc1bc932d021605ac041835d20ae04044fd8a7705c2040c248849d09363cac8e58f2c820300340b5866f03da29da006c1010cea00e4080837906ba415c245804313f629e453b800d14f9070631e867a837b038402483a5011d06ee2058038835f056c0c183ec831318f496041839596127423841579b8613ec7ac410180720de41ae9057010629e402189fb0e0e084c0808183035e06241f481568313415c01c835d13f629e438383790086084c0808183035e020c0c481aa835f27ec1e881ae831300e41ae837900860e9c82b89fb020239fc3ef886b10be29e43838213030610bc3188a7703120f448a38a81197e29ea0c4c03920ae27ec0418379031206ec24b8de28377048403281af95020efc0c5c39b000506266f381210e3a1174088410194f2415c01c89fb04260e9c4c283790086042c0868a61037a06ec0d785890f2204046b3815f02ba3b1c748818b031104067f28e4d1cb2040478089c4837b12141f48584835f00e41d3898502160de4021810d14c24a0c53c905713f6084c0dd900f035d06ee82b89fb01061e8c1e882b315020e6c3eb83bf000506be01c8083130a042c1bc8043021a29840d781ad0f2216220d7c039130a042c1bc8043021a53dc53041ad82163e4a0c4d2831fd6160a0bbc61f0caa3fec34a400d84260b84383860f03da3a3c42d88630fca21943de832d0662191c324824503120a8c35482c5001905ae01c83790085055e6ca8d9080730e8c021817702d60bec0ab80392002415c4d9821306c200041178e4d1cb20e9c00e802d023a001a0bbc16b20ae281a0b5c73102ae05dc33a905720021c84376803902d600941b081ae82ef40240d68a99201240040bb83e9035a056c0ab852f150211d42cf8fd9018251420d6c1ad074e40040bb83e902d60bec01c900920ae06ec02794c9023a00b40f08e671f660c841918fc5078e3d820ddc1e11c3d06b60bb81ad0c7a400a0d6c17705f6400c1d387210dde4004804905728020e942308f690cce0474016822f035a103408f41ad823e436c305417782ee402482b90d082ef055c01c87210dda4004804905702ee19d40b781ad035f0b84109814300020c9c7f283a50aba4cf434b8bd0835b0b843988b7b15ca0e945904177a0ae400439086ed02ae05dc01241aba1de127424b8f568343121424380311c6505de10983610cf60004726863e82af40048048aa520021cc4550403982ae00e41d19001074e0b220abc10b0e421bbc01c90012012199c0ab8cfb0e7a34320abc10b0e421bbc01c90010cce1cc43998cf8814f078c17f81cc8073029c0ab80391349055e0858157007306b401c41578e421bbc333900928b100e6390810b0dde160c0bb8157014e00e41d190012012415c0d08b6d042600041938fe5056639341178e59073600740168411074a228472a911d178235a41258cd0834305dc0ab80a70072400482b81a107460c9c7f282b31c9a08bc72c839b003a00b420883a51caa44740d586ad1f4e19b41df8ba2835727a45f286e5077e35d20bbc0a700721c8408583a30dde400482b8177074e06bc1938fe5056608bc72c801d005a10441d28e55223a160c5628af103561ab42ee41af82ee0e9c05380390e42042c377900120ae06bc00082131572199c3998ad8835f029c01c872102160e8c37781ab0cce2c2c0d6c03907460d8402141ab95a20d8455c41a18002084c4d24177814e1c8408586ef2012160c53840a7814e0e8c804856b074e5482053c3a300860e9c2b580390746400482b810d004a084c1b08001064e3f941598e4d045e396400e802d082244741d28e55131e029ca8f407f8746010a01cc16b20ae0e9c01c807f021a2e0a03fc17702d6415c03f41778e421bbc08590570cce1a8c0b54039a0ae0e8c01c816ba012415c50540b98eb61202059c3ad074a06f430280b303ca0eb41d281bd073e0ea405c816b0b12160c21786ef0dee15842b181a11996440405480570dc205dc002805b0762010c001833f211e43cc4c54177874a0eb41d493db06f60704021802515522a7490e8a0882d70eb41d281bd0c0e0ea41d680b3009a05b41d28acf017246840de816b01aa222a0b5c3a9075a4cb426e84fd073e3dac1d28481264618ec3fd86c927b606ba05cc0b3075a0e7c1d481f325064a2422e888a81670eb41d282cd159e06f41cf83a901663ddc2f28e0d0c0a36f4146928304ce00b435c40b3875a0e7c1d28acf059a05dc0de83a9035a05ac0d584cb128a06ec2db85b90d0a) (q (ReplayFast.packedGroup 6 0x4f341d38a36828f178c0a3407580ea4a2a099d0c31b6d047639b89eb0dfa0fca08ac2ef07423b741cc40c38c2e1c4406186c70452479c338830c821f008c632410389e64a12080c333209903f62f1939281eb0ea40fa40f3870e1ce4a0281e700461c54087804303de0ee44478ed1000a1c6437186df1de102fe0b08795208502ee2cb800d00dd006600c88ba8123010c816800280a7014c0214083839a056a040c1e71a3100d60188627006901f610281d7006b095c01a40458562237a01cc30113d500d634b88c90d35009e106802480270dd48c14011885a38aa006c3a7002219cc01c9057001a004c3378035004a0de404140118026004401a8025001a00e482b80450cea11fc2a3807d0266296c4ff8027152101f682b8039001a009401a80110026011433a847f00fa1cf4525854714b62a84013c21308ea3d8c0138fd880fb415c0228675140600d4009800d20ae1cf45258c29184e01f47b3404580720de40219057004a00d400880130122011482b803906f2009401a80110026342c0404091a0ae00e41bc8025006a00440098aab0103010c5488a8f008b492c43187e311d20eda009c3a70025009e32e8044802700e420480110026157c3d885ef0ac200e41bc9057004e3aa411580810fce1622013c01300720de42b0856301220e940134091801a021482b94e110ee0092042c43d23b90206006905729c200d401280f510ee0f44337867315ea421411540278402405431e8588802700e41bc8081001a415ca708035004a160473a8583265a04743f3801320e2177c1d2851b24da1024013891f027a451c43b40278ce610f41178876802700e41bc8e750b06047401387e70b02003482b94e1002200d401290170bde0bdc93281110ce6129c11783a5002621da040cedd1cea34142c140118072102c1d280810c16004422d80350a9602bc01c800d20ae307c1d383790172455c01280850cde08c443b926d202a07042c440858102182c008845b006a152c01c800d20ae307c1d383790172455c012891f0402157c43b93d1064e0ff48264081874e004401a8025001a00e41bc9057010219bc041c4630242010c0ad8083012202144fc40918b36386483e8a56810b294407e8a668107010c69794fd03da33f407e8a50810300e41bc8121002200d4012800d06ba415c040901b090e06841f484851b2a02c400f80910106010c0ad8d91042653ec0ab408180720de40088035001a0d7482b808101070b24021815b14b2280c53482e1086a166c975408180720de40908011006a0094006905701021494042815b017611d42178bef0106204c11782131306378c6b288871112057c2078ec2817700442928035004a003482b815b08ea020c10981ab1dca08c2042c525006a0094006905701c21e44048801d045e056c23a81ab0426020e4fb90b713f1020601c8011006a0094006905701022fbc117815b08ea221c444840f22ad0206008843102b5004601c83790cea283c33a80110376003482b803929c219cc0128995010600e41bc905707a202041d387e7045d020e20488768103415ca708589074e0094006803906f20204381896e8103010c0f68a9e802306ec3058545006a0042022c231018652a201ac03906f2010c1d28039006a01142059318808b020c01a804500720de404280810a7600dc0f1815a810300d401c8085074e020c0229057001a538401283790102048401b896f02b6547c5bf82bf08121f12040c035007202141d38083008a415c00694e1004a0de405d92890b1205b43f380190cf602042fc80bf223608ac43b40bb801a415c01c803529c2020c022802506f20d74217839b0812238443b80bb01020f4205dc037153e0cfc0014085874e00d480d80850c16147c8ee81b7027a41e2042c03920ae0de46ca91cb0e160e6c20f4083a0ae53841d3803906f200d4022893102421c7433a800d0cde178401290570812102c43b860b07a23b5c1178e53228e52bc2a1801d005a077405d85d9011e020c0ba81148107056c5dc94012a1a166c8cf81ad1b69011601c8379040249b41d38039202a415c31e839b0cea19bc2f08e4d004a102ca71860b037a056c0d781aa806b00e41bc83a501e600d433a8200806b03cc33983a5074e021401a8675008a415c01c8e5908060de40068025006e0d7488d81390106376478f8ef71c8a0ca4a7e404581e619d433983a5074e021401a905700720de40068025006e0d740228083810653f4080408381064ab42cc87df14ce270c9898a68808b0094006803906f20d7408a81e92a3e19d41cd804481e70e941d38085006a0094006803906f2415c23f80f3020605ac0ba8dd929fa0b24449847504263cac0d08ef682eb07a4a8f823f1c0105ae3378037022b3764787951f057e2dfa081c035010a0e9c1d280f3007211fc1bc81030cde44e4589815b006e376479681e316fe126c36a81bf027a3c9a081c3a5006a03cc01290571cb2056c89c8b13090e03ee0f182370f4503ce01c837920ca0804337848501e604cc5898f9e81e700e41bc9065040219bc24290571c9a0094093847f21ea056a049c7090685021601a8d3a808b07a40f6929f174a525c5dd403580720de41d381030fce00d4479804d126100d601c83a7020604540798379008a00e40ad844b20ae53241bc87e7012602141d280348127) (ReplayFast.packedGroup 6 0x43f202bc04f074e1cea027c04700160bec014888f0fb6001402b80db03ca013a02bc0470ce2002c02b8063192216740f48bb3074a11ca031c029111e002c02380570fd6018c4a5809b01ea0b8c39b8b6b03d22efc1d28c710e6a33542f185e70bd225ac033878681eb315459e81e917460e9439f8c3a81371c5403180471981018e30b805703ca18fc22f842f0ce216a40058029111e20d40028ac100c5019e718808903b606c2031c6170ae240ec2a988f11ce5015e023800b05f60014014888f0fb6013e86a83090e6e203a023c00b0c2e0364014888f0fb6079400290d5000500ce35d861705de0b3c5ed400ba97619c40054029a7b61cdc38a80050052321c2d093ea80530e9439b80050e5e1bf438c859701a62abc5d88c572062008c72e8f3f0bd205fc36183632a063a8a009c005067a0daa005c15b0026002c002813f06d61a4c01483a3073a0eac1d4809b22f61b44023818702860bf4349903705a600cc2488d42808f06141b540338d260b4c9658f8504da3dba014c0290d020b9c38680290016001409f836b02521a4c1d4892f07560e8c33d82d5020e3e14368819300ce0d9c328903f008e0bf4138823f132d00a6005876f125d002e014800b0e26015c30b819b05d900a6005871300ae04fc17383a3004600a40a9892f009e03dc165857d0df2018c55a402982a6014438982e7225a22fc07a9325005200ca005c67b0cfe18f431b870d07561894005929480af008c02b837523e500a60288029262d015e17383a3004604c4389882906aa089c6368057225a0c6c1d5804f023640fc01986170711015e113871305ce015c0c48ff901e904c6173813106aa1c3433f41318cfe04c4173870d06ae50dc83383ab003a0c6c94a857f207d04fe0a482e7027e48b20a9c3750d0105260098485194e0b9c810864f0cba1dcc6f6943b105104fe38686590cfd040e2f3824c80bf017c0818042821f0524108944282070e8c087810280bf0dbc02f40678b72019c2c04103925a010c02fc1030d4e001409f835d2012165c02f8361079a27c417181531cf627e44fd83a712f209043f74153800a291209fc361000a282c1b0800522b5040e1b088a681db1c7c20840718e3e1a4a02ec071151a008c00685b901da01745ff40ed801a2a340388a850cde033c54389a913fa0f440b781a680e32a2439f80ed122a040c5318a8d0046253403884390c6a218441d804300e210e400685970c660e9c4c34103922a2a3401180ed004a25340388c6f17da2ea421c93cf0206218c3f183a111d230f460d80051149040e0f58ae281f316e400640ed9512054c00685b901d901c607c8a8880d301a403880db0c36406434340f981f21cdc03240f98e7e2904516800d0b7a03b639e8a8281d70f4c1bb867301af1c24103814d1e05033e1e98e5d06ee035a05dc049020502362e1808c813f27a40f68d08813b466433c409794d600e203cd493061101de39c919a80e3460406d4061804601bc02fc02306be0d74804805f004600141cd80250086000c03883610cde19d445c8a0714064a6c18b83a5074e26ec4bc890703d20afc39e806101f2281473d8605043a180c09080eb082101c61cd904d000a0c9c02f8023004a010c001836113fa28040f683a5074e08044bc8907027e08f473e405f804600141ae85e300e240242cb805f004a0d845224071804601ba036c02306f501969a98065230601b403b815700f2033c0b589cf013e027443d8121109a01c405780b1012e037c26c801d1bfa3754130826b1bdd027604e8aad02ae01dc0b5809f00ca01e40678a8b14ba29fc2ac80bb1182056c29584eb0ea2208a05dd18300f201dc0328157017605ac04f89cf019e01b402190451abe07a44da409da306019403b815700f202ec0b5809f019e29740368aa9153a027430884ed1abe411407640bb89b600c4017801f0ac2343a03bd3cd146e0e9c9e68a37031601dc03cc5e327ad01de8c1815d02d6273c05d8af90086264c0328aa9279a28dc545813f27661fc43cc816300f201dc76a40bb9326019455493cd146e460c0218a6f27ae178c545813f27661fb43ee8837205a02ec827415d93264f3451b80651552460c021810b10f6154454e8161000602941d289ce81db10bc21b8d15149901b60f293cd146e01b407687df0fb21f343f4818b279a28dc1d2918300860e0c0328aa9279a28dc4e78565276609dc0ae83a7132503b60f2918300860584001806f21a901b60f29183008601b43ee80ec80db4f3451b83a5279a28dc0c589cf0f9601945548aad03ca09cc15f89b480cb01940f291830086058400182e300da1f74037830080db057c54e8aad00ca055c4c9816100061864427873115621cf454b816b0bc6452c5458a7f09721752032c16b139e057c54e8211085e055c4c99183155a4f3451b806d0c4211740ad8a5d0a5613bc39888251562205401f806509422a8c23a8a7e80db4dfc54b815f153a084421781571326460c021816100060b8c5568a6f10f601b454585e327f101b609f945b106e01b20b5d3cd1221057e0af800302c34f341cd8a3682bf057c504815713264f545588aad02c21aec387872d07621cf454b85e31516228c53f4161a306010c0af8a0905c22a8c012806f2679057e9ea8ab1279a28dc8c18043000a40c41cd8aa300060b8c99e89b482af)))) (q (q (ReplayFast.packedGroup 6 0x1ac57f949515ed01aea6387e1107615cc2aa8a7a80d330bc59b8c2b03da01e2033d09714c9018e1ae90090b2e015e02f807a80a72e6c6bd89808093092448d403f800a4f6a01dd1c5046500e653c8c5b19d6032c5e24029804a296c02f81191f11002e32b8e5c800b0e94011805300c6002c1d38005005200e41cd803b011a4604069892d27d6223c3ed94ef0e6e27ac4d98a6b268201d201dc0630c2e008c029800b074e001401480390e2a019c034867e8073036405b845d007500a6002806300160e9c011926d0052463c2a84029804641940028063001601bc02983eb03fe117c0248ed4800b018c0058715004600fc02b80050052397444786c323221f6c0f2926d25da00e444c40578736018c02b803f00d501d65df84c11599015e02b805300de0fac03180570c3200fc005806f003a0e9c01187150cfe210403a40578016018c01f95030e2a015c03b845d1b120134024867f0b1212d4a24407780c6186403780530065015e031861900de008c93786f8801701bc03180530046036c1cd800b00ae18648a582f9297d015e06980630736002c06d81e50be6015a005c06301b607940118005001601dc06983a7012d01de1cd805300de018c06d800b07d63f2401180828017018c00583d31e7e0e6c06d806f00a6008c03b8f330212028a03bce5d07a6008c05a82b520ca49b459986f7263e38aa019c02324da0fac019941a80df0e9c031808f01b6008c8328063011e036c0f286ef00a6008c037839b00ee412c31e8587021617cc092407780c6023c06d8053013901be03b8063011e036c38880530e2a008c1be80a707364b34037809a814f1ca4208407780ee018c04780db036a1c3c029871500464194037839b23e2035404d809d8256512a04dc0db03ca008c82580d3012f146408e408f80c601dc38786ed0e2a0e9c04789190e2a18fc41981650cfd023e388807700c60e9c38786ed0e2a008c394808f0c7e19fc0b2837d10dd023e387806308a647c203bc02300c61c3c03b806b0e22023c029839b231252648dd906520961c9c38a809706fa104407380df0c7a140204bc02300c61c3c03b806b24da1c44047813b00a60e6c8c4949923764194825872700c21b0c72683a72a061bbc38a91450816037471b80972892170a047c0630e1e01dc029802300d641941cd918920965264393806124da1c4472683a70dde1c5488d808f031a102c04b85c30b8e4c7c68140979ed2500c3c2408f80ee018c029839b0e1e01ac8c494992236008c39387110e2a2142041d065209501de38880232402008c029870f0e22034c37d8719111a1c5439c87372722443c61880770fa636ec6774063874e018c04190310b21020e0f390b08103008c01081210b6e05fa031c59107364f9c011808107a6079c04780d300c642544638082811f023c040c0810bd20e9439c87371a3203cc5e7403985be1cdc01c4081874a008c9f3812d06c6020449b88f48103008c09683630e1e1cb43628af500a64f9c69185410ece06c49798023025a4f9c02982f701a609bc9f5888f0e6e27ac0408b7f0d7e4daa041c73701032c0c4f58ac1198d018e01180d31eea25140f2805780464fac44787370fb6020a029c3a500ae178c04083a70736008c02b812d06c6178c38a8029111e1f6c03180531a2d018e2f1802300c600a2029c10b00a5023e1e980808107025c4f5406781a6008c2f993eb00c7223c73688350e2a1f4c66089332721015e1d385e300ae008c03380570e2a051c03181e50bc6008c39c939114ca2214184895d1a61019e39c939122822992031c0db074e178c031845f074a18dc033808f1cd6020c97985d7026613f2047c0db011b1c54005809c8107015c06d871500460e9c090839b099e018c22985e30106023c1fe809b00461462041c5e30e2a1724011840907fe4774055808d2976029c0ad40678e2a036c03186370106019a046c0610119023e38a80ee81071c3c04e40678df2036c1d380570bc61c5403184530b92519c22f839b099e38ac2f5813d004617b4a8785df09e21b3c496808280c70e6c02b8715028e0e9c1d285e30046084431f86f30dda187430b85eb11be018c033872d0186538488088cf2842041400d86cd081602bc0478d011e023d0c55940c38c7e185c37a8211018640bc3a440c38c7e1bb430b861d00460e9c090871528c208cc18f94fd0137174c046406787a60ff41ff83c7023d018e2f185c280af178c38a805702e6056202bd321074a008c31e83a71c36255a029c73900a5013e02f8024808f1c141c84041a29234f42388497134100ce832926d0ad1002e0058713008e013c134839b0c2e0bbc37c803307ba030c08a80411942015c13040418e2a178c63f4033808e0e6c961400b808e0e8403182270052223c3ed800b000a185c06c81e50612042c0198671008e1c4c1cd87150aa2010464540638c2e00cc005804f01b209a417d80470e260bbc37c856103023cd41cd87151b123fe40248ed51916015e38983dd255d00ce023861701b2013c134839b00664b0a027c04f008e0e6c9ee40338c2e1c4c17786f900660f74061927b0229013e1cf80478ce2002c014888f0fb60014023804f00ae135c86a83ad0b3a07a45d940578c2e002c0028029111e1f6c02b90d503ca18fc217804f075a011c41a80630e6e43fc5df406383d2) (q (ReplayFast.packedGroup 6 0x4c0ad86750ce6151429e805100aa25b431486c30c95015616a887714f901460a6822312cd004e8048023001a0dec245860d00260ce419a80890cf608448174045972604345df40278bc6065c9c48ebe802f004401182010c7a005c0288048802f0044006802304020b5433a815b0c7a419433792250c5e4942008c0270516005c01380452012178c0118011209a427c02c8373010a0154695867b04fe0a7434c4055804e008c022900900b20044826819d0bc6005c807950b0e12427c91385e706e6406402d807500aa3b3400682af05720dea02ace5706e600140ad807b009a16242b483ad029e015203dc205203a250c33d407589622c2202dc0450022008c013900900b20dcc0428e572a16178c00b900f209a427c384931909fe19ec0e1862323cd01660138017075a178c1cf89070cea056c022866f1b2a18f40fd900f001a008c0b6812122f9004600b8027008a00342f187090a2e016439580110cde19d41d681f703f618e431e8d9502b62e7c1cf827f120e01d48f09503043a150c68d82ad0b0204d402d4075973e056c6ca8517001a1c2401186cd015e152c47985c500b736b4928887d12f9004639580170bd20164022802722d2402400685e3000a1c24011950b1cae04dc008815b0cf61aec691854304ba0eb40a7805500b64dc202ac581013500462f48027008a4024011801706e62274a85800d0bc61c243398ecd09620a743618055009a004202ac0170046009c02290092a163b34361853f096219cc2f48e57026e0d7400685e3000a34541bd83ad004a023c0218055073e0b7c0018913010501663038017804e008c00b805106e60212028c66f0cea4a6a00bc027008a003438480230092014431e950b06e6081480e81d703aa182c02c848b2582005c14581d90cf50166022804902b60164013863d075a01da02cc0450092009c028863d00460dcc305846b0bc6008c01380750165012621884b702b5011630185bd008a4a6c33780270b7a01142f3802306e61202022c0270516009c2f187090b720fac2de815b008a0124029c04f00e1012623180510712339a022c0270b7a056c027863d00e100d638485e905d9009e2f187090046009c0398035015a02c407380df008a16f42dc8049075a1d3413d81210362443411680f10c320bb40074049808a16e42de8027006a037c07380e3016202b40118049027a406c240802f24820eb402785e3029e1c7c0294049808a16f40ad8023004e00d402785b901be039c056807108c62fbc81c88270cde0eb44618137001f013c0ad871f12063e9400782372a290116013803501ce038c3054035804e01ccacc40278e12009c14680350083178c2f48102806b0eb401a8545013e009c14680af015a02c480480a3004600341bd80450cf636541cf92fb063a039406385e30e12241c020904d24f206a410882ed00f600943d28877130901062f189070cf64bec00280230e56043c024807b11be01042a9809d131d011638480591a3a022439588cb12860112044c709209a193432b82ed277d0166178833311f24c1201ac09f0ab602bc4af8027006a4024011800d06f6028c146870901124bec0538675096e0dfc90c82df022e4904011900906ba003402c8025031e020c5bf873f1911029e244815a8147027c01383ad0a8600d4280409f8c0a009c30180e8813b26344c88ce11301026e0908183011f263c4c589831d0a2602044c67302b6179c2f18709086219540bb864f0cba41344a187d10df1009e013855b011e0e7c04483a50bce1c7c04d87872352035a04dc2d1023d023e01385bd0b72180c047846317de19bc04bc14d0e3e047a047c15b009e01c494d808b8e3e197408f4011804618a4008408394ce4cf45344027875a009a036c8770322294c53b8e8514f5009e2ad85e70bd200342f1802301061ed43c8949b01c20314036848b0a96022c0b680270f0e4dc2013c48b2012003494d808f0272004c19d8955004e494401283f727fe3d0a047c48b001a4a6c804802300230dec008805480db17a42f3800d0106038406285e329361c2480480230e2a17ec0ad867500da19cc29f84ab07b6192c12c8629056a023a041d0af0c1500d62f4860b0bc6020c0ad8673073e19d401185fb00ee092401a91010cc624a201ac28d25f6056c253800d0e2a00d4090808e806b067c0ad855b000a15ac22c80b3032200d44d98ef5034a1cfc0858a2b169602fa047c025011b21dc0c8818f130a043402c4083873e020424585e30e1217a42f3828d049a02bc09e90090106131c176808d0d76195c39588ed06b5023682683392489020e24585e7051a04f497d80fb00490206804800d00d901f60bd81411aaa199c1c4407b80320444718860a80f3179c826819d293237c41c684cc80ef19cc040403f807e4f8203ac37300f90016002815480df10e40ad405d86ee048c00580ce800b0174032800500dd017654480750e62017203aca830e7a2a22037c72f151901ae5329141008501a628c887a80cf048478981451ba1015e63e806700d201ac006859700ae019c3158069069e01bc21c802313d201d455f90dd02cd01d601189e902d226ca037c439004627a439e8aff02d22de2035c62b069e10e4011803f19fe2c1c2d289e9019a2e0404f82ba80d300fc032806718fa008c4f4800d00c6165c86f80eb00d2) (ReplayFast.packedGroup 6 0x15e400994af000219ec31b86f9073615fc1d3911b081a543c5cd83ed0049004600e8011002a03e435e801d001a16ec0278011002a004c38f83a701f20e6c94d805d0cf600e402183d1005a0e9486280c10002161c2a88fb500660094379914b01761ac41f64011803a004c006871f074e16ec1d180f9265a1f9c00c84850022013c0a68039074a0134a2b811e809b074400e4011803a0e9c07c800d002216ec00983a3265a121438f804f218a00e2008c01d001a16ec00983a3074e4cb4242871f01f2013c01c8011074a0e6c589906e80230074006871f0b760e8c0278013074e4cb42428039003a00342bd80130e3616ec1d180f90cf6151c00883a5009a4cfa028cc810a8d012600e822b0cde251a016c01d0cea151a00bc05f1365001630c80310422001427f828123c1004e33786730e160e8c00680f90e3e004c06083a5162608048038411005a005c028811e80270e9c0068055009219cc33783a30e3e03e41d280bd00261974935874d00a5015633983a3001a1c7c02780f9007219741d2804f0072406c1d384f90172014e89c802880930e6c0244051a0b20fe2024c0b10ce61c2c1d180f9009e003438f866f009204f41d28012809302c401c81bf0b9a39747bd4039809200dc01c8fa88087010c702404b806213e2024cfad00763ec200dd0650035010e01d8e06808301041d183a700d2000c381404181f2007201fc45719d100b628a8432800b00c47bc8005005a538a01dc49102b500e624a815a806f126c0ad403588ea056a019c5cb02a100162ef80048063134c002402f8bd60012015c05f0395009e02f83688047144c911402180be4cf2009c201009e004c0ad401f8a52056a00ec03f00c9006e22680c8802f157c002401592ae0012008c9251f6a3da438f8198801f16f4006400980be2292001c0030b7a056c004800f00a6000c2de91dd003e00c494d801500221c7c337865d0406047a00ac00f0012000c2de815b009e01c400a802b23b9005603985e90bce031406f800f0006181400485bd02b616e4011807123ba00bc920802702f6000c2dc80230b7a003c004815b00e24a6c00a80110e3e19bc100803700cd003e0088015001e4bd40578016801f003c00a80030b7a008c1fd85b920721814013817a802f000c00a85bd0b72118c5f78465004618142f385e900120044062801705aa03a4025866f03fe025a00bc3a7001f000c2de85b9002a40e4880802307f6118c75d80090022178c00780af0036419400b401b815e118c01183fb23d2005e38480230cde005a007c0030b7a16e400a84650bce17a406280030c0a00542de8009002216e481c85e30bd2053c75d8709008244042f380b500e6003c1ea80ec801f118c01183fb0e120ebc04c866f0076221c00740158012004400a80af0036007405e84fd003a006c00a80af001223d400885e30e12008c0ca83df043a0f541d7401b8036007600180090b7a056c27c901b00a5006e3848003002a02bc2dc80090b7a23d42f38023074e0e8400d804b02f205c400e846929b246a432582b50e3e3c0a00ec015015e000c2dc800911ea179c00880730bc600748d487870e3e035a00ec70900465384337803b003a0dec019811e803b20fc3f9401b8006181401183a1074e005405785b9001216f447a85e30e1213f4265841d0d860f6c00d807900f9005600185b9001216f447a86050bce17a42f187090046031400a808720b60e8427e84cb083a006c0bd807d2562355430c86f88037442c41386192821005600488f50bd2179c062801500061c7c2f380090b7a056c00880230402006c94d926b203613ec06f808a803708040278012802b00540018ebb0b72008c09080090b7a178c384866f0c7a18dc01a8017845a003a00ac003001216f40ad866f2536014a009c0371f49002630180038102000c0979009000617a43848009209a004c45b8663026e0bb4068801b005e18dc32691e5004211aa009c013002a00248269009000617a400680110e12008c0dc80a9002e0cd432b94210d1244b497d801d1dba1a741d74017a01200342f48015037202a4004904d1de6181c0128003002e178c38480230e2a17ec1ad80fb0dea056c33a8077022e092488c808c802b0094004904d201217a400b80130c0e3bcc0d983a1002a03ec43b815b0ce640240068a2b209a1a7c1ae80110046010c468821d0e7e00e200ad04d2762195c0284013804a00248268003002e003400885e30e12008c30589950f2e3fdc0ad80430c5e1f1401b81e90cde18dc4e28877056a4bec34d8f328013402419c8c33002e003400882d5004a21dc16d805480074024011800d06f61c24009800300ea4a6a001c013004a004400682d52012008c1bd85e9002e0d742f180050e1219d433980930dee0b7c178833501a20ccc17792b10b023f2401b8043000618bc004808312260052009c059004a004400682d52012008c1bd85e9002e178c00287090e2a17ec024801302b619d4339853f0a8a14f4028805b0c961b0c31480fd00d9016e0ad853d0a8a17a44b6887705b501668048023001a0dec384805900b619cc03ac5e70caa0404186405b80b20044006900900460dec1ae8709253648641a18675005e007c21282ef0b02453c010803700862a6c0018cab067d01660128011001a0b54804802306f617a400b87090092))) (q (ReplayFast.packedGroup 5 0x4401e8a6480130074008800b00820e6c3398001074e01fc1d18731114200240a5400b803a002c02f866f0746283c1d383a3002241da005c01d0cde01fc0f481ed0345001e1d383a300220104009400580820e9c03f8011283e2992000c019002e00441d383a3024200741d183a5003619bc1008001000a006400a800d0b2e001c07f80211e2d001e00e8001074a000c589801d07460e9400d866f040200644d98af50002005400880070cd20084005865d00923c5401d8f128037007400c801f1366000400283a500060e9c1d18011001a04845bf8e0906b22c4c00d8007244a049c021402180fe0e8c008810d16ce011200fc67b000300741d2801900220e9c1d1867300c603ac33a812116fe0f444d98201000208dc6e8400580321494002801f004a0084013801114d9009e00e801900fe00541cd800d0b2e04344ae80270dce1ba416f82e314d615cc72e811310721a7c105800b10d6191c6304027803a01fc00a810d074a0064002800d0b2e0e8c83a8303085e01bc3f0883b251e3394337801b28ca00e2012c019002e01fc00a8019002232c4086839b189e0014a4b8cb48043017c00c89b2802b005400cc73d000900561d38990800b007400183a7000a2622004c06f0011001600e801900be01fc0018011073628641718a65001a165c08694750fc220ec2b98555000a19cc00a802114f1005600e80030cea3372002c01d00060044532807f021a00342cb801900be0e6c50c94750fc220ec2b985550aa6028421783a712260054012817d000a32ca012c01d00060044532807f001a165c48980a1085e01bc0be8cb7009600c401780508033007400180110736286403f83a714ca00342cb8abb021a013ca3a87e1107615cc2aa8b70802b0e9400e800300220e6c50c807f074e299400a80190cde00945638bcd16322f2c02f861328ea1f640238bc2804b00741d3800300220e6c50c807f002a006433787091fb60b8c532800d0b2e009457f8b7903d21fbc66f4025803a000c008839b143201fc1d38a650746092c0128b011366043402f81e91bd6108477d4025803a092c1718003004e2ddc55d86a10c26043413c86ff0762018200cc07f19ea2f24679802716e9005600e807f05c60044001805700562c6412581ef014a24245b486d71601004e39e806a80230074006871f003a00340088015074e0e94490845d0b76004c33d4015874a0054009c0130039005600e8011001a00542dd80f9007e19ea00ac01d001a00442bc85bb0e36004c33d8637089e118437c8015230e38aa00ac01d002200342dd80130cf6117438d857901f252bc014801d001a16ec02780110e36) (q (ReplayFast.packedGroup 3 0x2400085550746013c00685970ae620f43f1839b0121000600e80090746013c1d38011024200140068a690002003c01a8e07072a008c70280371c11000600880011989002600083b31501001600e80050cde2a6c00e8009074600441d3800516fe04844d9805f0cde19cc03f81ed00de37448e68e048013004453680058e7a00741d3807f00120e6c339800500160004027801500de004c7ee83a515650056004800500160e9400e83a3009e0e9c00881210cde01fc10080951ba1004e00e807f001a165c03780a10e622d0a005c01d001219bc0008940801300743378001074e0e8c008800b001218b4399804100fe) (ReplayFast.packedGroup 1 0xa000c0008a950e82001a001c003003900060008d40800f000451a400598ca000600e800d0e3e0e9c1d180110002001c5bf4001803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38293 : (runProg 6 (evenMask 217) (s38293,get4 s38293 0) p38293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h107 h111 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s38293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u84 84),(R (R Z4807 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u94 Z1635 94),(R Z5394 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u64 Z2474 64),Z7124,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z1108,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1108,Z1108⟩,⟨(R Z1813 u107 107),Z5636,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7309,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4136 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5039 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5850 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7508,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4740 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5188 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7000,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3424,Z7668,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u3 3),(R (R Z4824 u12 12) u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u65 Z1695 65),(R Z5445 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1839 u52 52),Z5691,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2826,Z7357,Z2826,Z2826⟩⟩,⟨⟨(R Z489 u76 76),Z4248,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1347,(R Z5072 u84 84),Z1347,Z1347⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7538,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4756 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5222,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2248,Z7054,Z2248,Z2248⟩,⟨Z3472,Z7729,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z984 4),(R (R Z4841 u12 12) u76 76),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R Z5518 u120 120),Z1735,Z1735⟩,⟨Z2613,Z7204,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4000 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R (R Z4918 u84 84) u120 120),Z1197,Z1197⟩,⟨Z1879,(R Z5771 u120 120),Z1879,Z1879⟩,⟨Z2865,Z7413,Z2865,Z2865⟩⟩,⟨⟨Z615,(R Z4544 u120 120),Z615,Z615⟩,⟨Z1377,(R (R Z5112 u84 84) u120 120),Z1377,Z1377⟩,⟨Z2069,Z6924,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7583,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4772 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1574,Z5276,Z1574,Z1574⟩,⟨(R (R Z2290 u76 76) u107 107),Z7074,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3519,Z7775,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3782,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1072,(R (R (R Z4859 u12 12) u76 76) u107 107),Z1072,Z1072⟩,⟨Z1758,(R Z5578 u120 120),Z1758,Z1758⟩,⟨Z2652,Z7265,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4032 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z4978,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1925,(R (R Z5799 u107 107) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7464,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4664 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1396,(R Z5138 u84 84),Z1396,Z1396⟩,⟨(R u121 Z2117 121),Z6955,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4791 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1597,Z5329,Z1597,Z1597⟩,⟨(R u111 Z2429 111),Z7098,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),(R (R Z4811 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u94 Z1643 94),Z5401,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2498,Z7132,Z2498,Z2498⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨(R u94 Z1116 94),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z1817 u107 107),(R Z5651 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7320,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z436,(R (R Z4154 u84 84) u107 107),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5054 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1987 7),Z5858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z7515,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4744 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5195,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7009,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3430,Z7692,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z4828 u12 12) u76 76),Z961,Z961⟩,⟨(R u65 Z1703 65),(R Z5470 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z7169,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z4899 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1849,Z5703,Z1849,Z1849⟩,⟨Z2831,Z7370,Z2831,Z2831⟩⟩,⟨⟨Z506,(R Z4304 u120 120),Z506,Z506⟩,⟨Z1358,(R Z5077 u84 84),Z1358,Z1358⟩,⟨Z2041,Z6896,Z2041,Z2041⟩,⟨(R u111 Z3256 111),Z7547,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5239,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2256,Z7058,Z2256,Z2256⟩,⟨Z3495,Z7741,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R (R Z4845 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1741,Z5530,Z1741,Z1741⟩,⟨(R Z2637 u52 52),Z7217,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4008 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1205,Z4931,Z1205,Z1205⟩,⟨Z1897,Z5778,Z1897,Z1897⟩,⟨(R Z2872 u120 120),Z7427,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z632,Z4564,Z632,Z632⟩,⟨Z1384,(R (R Z5118 u84 84) u107 107),Z1384,Z1384⟩,⟨Z2078,Z6932,Z2078,Z2078⟩,⟨Z3321,Z7590,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4778 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R Z2294 u76 76),Z7081,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3527,Z7787,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4863 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1762,(R Z5595 u120 120),Z1762,Z1762⟩,⟨Z2658,Z7283,Z2658,Z2658⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4042 u12 12) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1268 121),Z5001,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5808 u107 107) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7479,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4707,Z680,Z680⟩,⟨Z1403,(R Z5153 u84 84),Z1403,Z1403⟩,⟨(R Z2131 u107 107),Z6972,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩,⟨⟨Z875,(R (R Z4795 u12 12) u76 76),Z875,Z875⟩,⟨Z1602,Z5338,Z1602,Z1602⟩,⟨(R u111 Z2437 111),Z7107,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R (R Z4815 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1657 u128 128),(R Z5416 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2512 57),Z7144,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z4884 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u4 Z1822 4),(R Z5669 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2761,Z7328,Z2761,Z2761⟩⟩,⟨⟨(R Z462 u12 12),(R Z4172 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1322,(R Z5060 u84 84),Z1322,Z1322⟩,⟨(R u71 Z2007 71),Z6884,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),Z7522,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u94 Z1481 94),Z5201,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2210 u47 47),Z7027,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4832 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1713,(R Z5491 u120 120),Z1713,Z1713⟩,⟨(R (R Z2584 u52 52) u58 58),Z7176,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3984 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z4903 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u116 Z1856 116),(R Z5714 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2846,Z7379,Z2846,Z2846⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4408,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1365,(R (R Z5085 u84 84) u120 120),Z1365,Z1365⟩,⟨Z2052,Z6905,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7568,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z798,(R (R (R Z4764 u12 12) u76 76) u84 84),Z798,Z798⟩,⟨Z1553,Z5246,Z1553,Z1553⟩,⟨(R Z2266 u12 12),Z7063,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3503,Z7749,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z4849 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1749,(R Z5542 u107 107),Z1749,Z1749⟩,⟨(R u116 Z2643 116),Z7232,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,Z4942,Z1222,Z1222⟩,⟨Z1903,Z5785,Z1903,Z1903⟩,⟨(R Z2876 u120 120),Z7445,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z649,(R (R Z4610 u107 107) u120 120),Z649,Z649⟩,⟨Z1388,(R (R Z5124 u84 84) u120 120),Z1388,Z1388⟩,⟨(R Z2082 u120 120),Z6937,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,Z7596,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4783 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1585,Z5299,Z1585,Z1585⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7085,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3545,Z7799,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z4867 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1767,(R Z5614 u120 120),Z1767,Z1767⟩,⟨(R u116 Z2695 116),Z7297,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4088 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),Z5017,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1951,(R Z5825 u120 120),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z7492,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u94 Z686 94),Z4732,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1412,(R (R Z5158 u84 84) u107 107),Z1412,Z1412⟩,⟨(R (R Z2157 u46 46) u58 58),Z6985,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3386,Z7645,Z3386,Z3386⟩⟩,⟨⟨Z883,(R (R Z4799 u12 12) u76 76),Z883,Z883⟩,⟨Z1606,Z5346,Z1606,Z1606⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7113,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u3 3),(R (R Z4819 u12 12) u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z7148,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z4888 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1829,(R Z5678 u107 107),Z1829,Z1829⟩,⟨(R (R Z2769 u118 118) u125 125),Z7346,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨(R u94 Z1331 94),(R Z5066 u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7527,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),Z5208,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2243,Z7039,Z2243,Z2243⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z975,(R (R Z4837 u12 12) u76 76),Z975,Z975⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨(R u116 Z2590 116),Z7193,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3992 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R Z4911 u84 84),Z1177,Z1177⟩,⟨Z1871,(R Z5735 u120 120),Z1871,Z1871⟩,⟨Z2851,Z7400,Z2851,Z2851⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,(R (R Z5099 u84 84) u120 120),Z1372,Z1372⟩,⟨Z2057,Z6919,Z2057,Z2057⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7578,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4768 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1560,(R Z5268 u107 107),Z1560,Z1560⟩,⟨Z2280,Z7069,Z2280,Z2280⟩,⟨Z3509,Z7755,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R Z4854 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1753,(R Z5553 u107 107),Z1753,Z1753⟩,⟨(R u116 Z2647 116),Z7252,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4024 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),Z4959,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1921,(R (R Z5793 u107 107) u120 120),Z1921,Z1921⟩,⟨Z2888,Z7454,Z2888,Z2888⟩⟩,⟨⟨Z653,(R Z4640 u120 120),Z653,Z653⟩,⟨Z1392,(R Z5133 u84 84),Z1392,Z1392⟩,⟨(R u57 Z2095 57),Z6942,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4787 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R Z5318 u107 107),Z1590,Z1590⟩,⟨(R u111 Z2334 111),Z7091,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3563,Z7823,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z264,Z3823,Z264,Z264⟩,⟨Z1103,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1103,Z1103⟩,⟨(R Z1788 u3 3),(R (R Z5622 u107 107) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7302,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4126 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R (R Z5026 u107 107) u120 120),Z1282,Z1282⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5844 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7501,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4736 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1433,(R Z5174 u84 84),Z1433,Z1433⟩,⟨Z2164,Z6994,Z2164,Z2164⟩,⟨Z3413,Z7656,Z3413,Z3413⟩⟩,⟨⟨Z899,(R (R Z4803 u12 12) u76 76),Z899,Z899⟩,⟨(R u64 Z1616 64),(R Z5370 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7119,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z4808 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1637,Z5395,Z1637,Z1637⟩,⟨(R u111 Z2485 111),Z7127,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨(R u94 Z1110 94),(R (R Z4876 u12 12) u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1814,Z5637,Z1814,Z1814⟩,⟨Z2719,Z7310,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),(R Z4138 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5044 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1977,(R Z5851 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4741 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,(R (R Z5191 u84 84) u120 120),Z1447,Z1447⟩,⟨(R (R Z2185 u110 110) u122 122),Z7001,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R Z4825 u12 12) u76 76),Z954,Z954⟩,⟨(R u65 Z1698 65),(R Z5451 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7159,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3931,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z4896 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨Z2827,Z7358,Z2827,Z2827⟩⟩,⟨⟨(R Z490 u76 76),Z4292,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1349,(R Z5073 u84 84),Z1349,Z1349⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6893,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3211,Z7539,Z3211,Z3211⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5225,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2250,Z7055,Z2250,Z2250⟩,⟨Z3473,Z7734,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z987 4),(R (R Z4842 u12 12) u76 76),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1738,Z5522,Z1738,Z1738⟩,⟨Z2625,Z7208,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4002 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,Z4921,Z1200,Z1200⟩,⟨Z1893,Z5772,Z1893,Z1893⟩,⟨Z2866,Z7416,Z2866,Z2866⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨Z1378,(R Z5114 u84 84),Z1378,Z1378⟩,⟨Z2071,Z6925,Z2071,Z2071⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4774 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1576,(R Z5278 u107 107),Z1576,Z1576⟩,⟨(R (R Z2291 u76 76) u107 107),Z7075,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3783,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1073,(R (R Z4860 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1759,(R Z5585 u120 120),Z1759,Z1759⟩,⟨Z2655,Z7268,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4036 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z4983,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1928,(R Z5800 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7468,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4668,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1398,(R (R Z5148 u84 84) u107 107),Z1398,Z1398⟩,⟨(R u121 Z2119 121),Z6961,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7623,Z3375,Z3375⟩⟩,⟨⟨Z859,(R (R Z4792 u12 12) u76 76),Z859,Z859⟩,⟨Z1598,Z5332,Z1598,Z1598⟩,⟨(R u111 Z2430 111),Z7100,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z4812 u12 12) u76 76),Z917,Z917⟩,⟨(R u94 Z1644 94),(R Z5405 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7133,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R u94 Z1119 94),(R (R Z4881 u12 12) u76 76),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1818,Z5652,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z7322,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R Z4162 u84 84),Z440,Z440⟩,⟨(R u94 Z1315 94),(R Z5055 u120 120),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u7 Z1990 7),(R Z5861 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7516,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4745 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5197,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2198,Z7017,Z2198,Z2198⟩,⟨Z3441,Z7693,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u65 Z1704 65),(R Z5477 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7173,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z4900 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u116 Z1850 116),Z5704,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2832,Z7373,Z2832,Z2832⟩⟩,⟨⟨Z512,Z4340,Z512,Z512⟩,⟨Z1359,(R (R Z5079 u84 84) u107 107),Z1359,Z1359⟩,⟨Z2042,Z6897,Z2042,Z2042⟩,⟨(R u111 Z3257 111),Z7548,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5241,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2259,Z7059,Z2259,Z2259⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R (R (R Z4846 u12 12) u76 76) u120 120),Z1032,Z1032⟩,⟨Z1743,Z5531,Z1743,Z1743⟩,⟨(R Z2638 u52 52),Z7220,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4010 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z4933,Z1206,Z1206⟩,⟨Z1898,Z5779,Z1898,Z1898⟩,⟨(R Z2873 u120 120),Z7434,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z644,(R Z4580 u120 120),Z644,Z644⟩,⟨Z1385,(R Z5119 u84 84),Z1385,Z1385⟩,⟨(R Z2079 u120 120),Z6933,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3322,Z7591,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4780 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,Z5293,Z1580,Z1580⟩,⟨Z2295,Z7082,Z2295,Z2295⟩,⟨Z3530,Z7793,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4864 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨Z2659,Z7293,Z2659,Z2659⟩⟩,⟨⟨Z387,(R (R Z4044 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5002,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5811 u107 107) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7489,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4712 u120 120),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1405,(R (R Z5154 u84 84) u120 120),Z1405,Z1405⟩,⟨Z2136,Z6973,Z2136,Z2136⟩,⟨Z3382,Z7639,Z3382,Z3382⟩⟩,⟨⟨Z877,(R (R (R Z4796 u12 12) u76 76) u120 120),Z877,Z877⟩,⟨Z1603,Z5339,Z1603,Z1603⟩,⟨(R u111 Z2441 111),Z7108,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3653,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z4816 u12 12) u76 76),Z926,Z926⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7145,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1823,(R Z5673 u107 107),Z1823,Z1823⟩,⟨Z2764,Z7333,Z2764,Z2764⟩⟩,⟨⟨(R Z464 u12 12),(R Z4176 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u94 Z1325 94),(R Z5061 u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u71 Z2010 71),Z6885,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z7523,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4749 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R Z5205 u120 120),Z1484,Z1484⟩,⟨(R Z2211 u47 47),Z7033,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3447,Z7705,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z4833 u12 12) u76 76),Z969,Z969⟩,⟨Z1714,Z5492,Z1714,Z1714⟩,⟨(R (R Z2585 u54 54) u58 58),Z7179,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3986 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z4904 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u116 Z1858 116),(R Z5718 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2848,Z7382,Z2848,Z2848⟩⟩,⟨⟨(R Z519 u3 3),(R Z4412 u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1368,(R Z5087 u84 84),Z1368,Z1368⟩,⟨Z2053,Z6910,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7569,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z799,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z799,Z799⟩,⟨Z1554,Z5248,Z1554,Z1554⟩,⟨(R Z2267 u12 12),Z7064,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3505,Z7750,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3739,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1049,(R (R (R Z4850 u12 12) u76 76) u107 107),Z1049,Z1049⟩,⟨Z1750,Z5545,Z1750,Z1750⟩,⟨(R u116 Z2644 116),Z7241,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4018 u12 12) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1229 u84 84),Z4946,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1905,(R Z5786 u120 120),Z1905,Z1905⟩,⟨Z2877,Z7446,Z2877,Z2877⟩⟩,⟨⟨Z650,(R (R Z4612 u107 107) u120 120),Z650,Z650⟩,⟨Z1389,(R Z5126 u84 84),Z1389,Z1389⟩,⟨Z2083,Z6938,Z2083,Z2083⟩,⟨Z3351,Z7598,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4784 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1586,(R Z5300 u120 120),Z1586,Z1586⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7088,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3547,Z7808,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3808,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1770,Z5616,Z1770,Z1770⟩,⟨(R u116 Z2700 116),Z7298,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4112 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5018 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1954,Z5839,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z689,(R (R (R Z4733 u12 12) u76 76) u84 84),Z689,Z689⟩,⟨Z1421,(R (R Z5164 u84 84) u107 107),Z1421,Z1421⟩,⟨(R (R Z2159 u46 46) u58 58),Z6988,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3388,Z7647,Z3388,Z3388⟩⟩,⟨⟨Z887,(R (R Z4800 u12 12) u76 76),Z887,Z887⟩,⟨Z1611,(R Z5354 u107 107),Z1611,Z1611⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7114,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R (R Z4820 u12 12) u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u65 Z1689 65),Z5435,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7152,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u4 Z1831 4),(R Z5679 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7349,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z486,Z4235,Z486,Z486⟩,⟨(R Z1338 u122 122),(R Z5069 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6889,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u116 Z3105 116),Z7530,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5209,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2244,Z7046,Z2244,Z2244⟩,⟨Z3469,Z7714,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4838 u12 12) u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5511,Z1729,Z1729⟩,⟨Z2596,Z7195,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3994 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z4914 u84 84),Z1182,Z1182⟩,⟨Z1873,(R Z5740 u120 120),Z1873,Z1873⟩,⟨Z2862,Z7404,Z2862,Z2862⟩⟩,⟨⟨(R Z545 u107 107),Z4482,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,(R Z5102 u84 84),Z1373,Z1373⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7580,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4769 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1564,Z5271,Z1564,Z1564⟩,⟨Z2282,Z7070,Z2282,Z2282⟩,⟨Z3512,Z7759,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3775,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1064,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1064,Z1064⟩,⟨Z1754,(R (R Z5556 u107 107) u120 120),Z1754,Z1754⟩,⟨(R u116 Z2648 116),Z7253,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4026 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4963 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1922,(R Z5795 u107 107),Z1922,Z1922⟩,⟨(R u64 Z2898 64),Z7457,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨Z1393,(R Z5134 u84 84),Z1393,Z1393⟩,⟨(R u57 Z2097 57),Z6946,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4788 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,Z5320,Z1591,Z1591⟩,⟨(R u111 Z2336 111),Z7094,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3564,Z7826,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z267,Z3824,Z267,Z267⟩,⟨(R u94 Z1104 94),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z1789 u3 3),(R Z5624 u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7303,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4128 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5036,Z1288,Z1288⟩,⟨(R Z1973 u118 118),Z5846,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3018,Z7502,Z3018,Z3018⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4737 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5182 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2166,Z6995,Z2166,Z2166⟩,⟨Z3415,Z7659,Z3415,Z3415⟩⟩,⟨⟨Z909,(R (R (R Z4804 u12 12) u76 76) u107 107),Z909,Z909⟩,⟨Z1623,(R Z5379 u120 120),Z1623,Z1623⟩,⟨Z2454,Z7121,Z2454,Z2454⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R (R Z4809 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1638,Z5397,Z1638,Z1638⟩,⟨(R u111 Z2487 111),Z7129,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R u94 Z1113 94),(R (R Z4877 u12 12) u76 76),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z1815 u107 107),(R Z5647 u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,Z7313,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),(R Z4142 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),Z5046,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7513,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,Z5193,Z1461,Z1461⟩,⟨(R Z2186 u122 122),Z7002,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3427,Z7689,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R (R Z4826 u12 12) u76 76),Z956,Z956⟩,⟨(R u65 Z1700 65),Z5453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7163,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3974 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z4897 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1846,(R Z5699 u120 120),Z1846,Z1846⟩,⟨Z2828,Z7363,Z2828,Z2828⟩⟩,⟨⟨Z491,Z4295,Z491,Z491⟩,⟨Z1352,(R Z5074 u84 84),Z1352,Z1352⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,⟨(R u111 Z3254 111),Z7541,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5229,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2253,Z7056,Z2253,Z2253⟩,⟨Z3489,Z7737,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u52 52),(R (R Z4843 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1739,(R Z5523 u107 107),Z1739,Z1739⟩,⟨Z2632,Z7211,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4004 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,Z4927,Z1201,Z1201⟩,⟨Z1894,Z5773,Z1894,Z1894⟩,⟨Z2868,Z7418,Z2868,Z2868⟩⟩,⟨⟨Z621,Z4552,Z621,Z621⟩,⟨Z1379,(R Z5115 u84 84),Z1379,Z1379⟩,⟨Z2074,Z6927,Z2074,Z2074⟩,⟨Z3318,Z7588,Z3318,Z3318⟩⟩,⟨⟨Z811,(R (R (R Z4775 u12 12) u76 76) u107 107),Z811,Z811⟩,⟨Z1577,(R (R Z5282 u107 107) u120 120),Z1577,Z1577⟩,⟨(R (R Z2292 u76 76) u107 107),Z7077,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3522,Z7778,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3784,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1074,(R (R Z4861 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1760,Z5588,Z1760,Z1760⟩,⟨Z2656,Z7273,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z4989,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1931,(R (R Z5804 u107 107) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7469,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4688,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1399,(R Z5149 u84 84),Z1399,Z1399⟩,⟨(R u121 Z2126 121),Z6964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7629,Z3376,Z3376⟩⟩,⟨⟨Z864,(R (R Z4793 u12 12) u76 76),Z864,Z864⟩,⟨Z1600,Z5336,Z1600,Z1600⟩,⟨(R u111 Z2431 111),Z7102,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R (R Z4813 u12 12) u76 76),Z919,Z919⟩,⟨(R u94 Z1646 94),Z5407,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2507,Z7140,Z2507,Z2507⟩⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R Z1125 u118 118),(R (R Z4882 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨Z2757,Z7324,Z2757,Z2757⟩⟩,⟨⟨Z459,(R Z4166 u84 84),Z459,Z459⟩,⟨Z1316,(R Z5058 u84 84),Z1316,Z1316⟩,⟨(R u7 Z1993 7),(R Z5867 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7517,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4746 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1475 94),(R Z5199 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2204,Z7018,Z2204,Z2204⟩,⟨Z3443,Z7696,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z4830 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1706,(R (R Z5478 u107 107) u120 120),Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7174,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u116 Z1852 116),(R Z5706 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2836,Z7377,Z2836,Z2836⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4360 u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1363,(R Z5080 u84 84),Z1363,Z1363⟩,⟨Z2044,Z6900,Z2044,Z2044⟩,⟨(R (R Z3259 u125 125) u128 128),Z7557,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z788,(R (R (R Z4762 u12 12) u76 76) u84 84),Z788,Z788⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5243,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2263,Z7060,Z2263,Z2263⟩,⟨Z3500,Z7743,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4847 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1744,Z5532,Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z7223,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4012 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R Z4934 u120 120),Z1207,Z1207⟩,⟨Z1900,(R Z5780 u120 120),Z1900,Z1900⟩,⟨(R Z2874 u120 120),Z7437,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z646,Z4584,Z646,Z646⟩,⟨Z1386,(R Z5121 u84 84),Z1386,Z1386⟩,⟨(R Z2080 u120 120),Z6934,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3326,Z7592,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1583,Z5294,Z1583,Z1583⟩,⟨Z2313,Z7083,Z2313,Z2313⟩,⟨Z3531,Z7797,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1079,Z1079⟩,⟨Z1764,(R Z5608 u107 107),Z1764,Z1764⟩,⟨Z2665,Z7294,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5012 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5815 u107 107) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7490,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z683,Z4716,Z683,Z683⟩,⟨Z1407,(R Z5156 u84 84),Z1407,Z1407⟩,⟨Z2140,Z6976,Z2140,Z2140⟩,⟨Z3384,Z7643,Z3384,Z3384⟩⟩,⟨⟨Z879,(R (R Z4797 u12 12) u76 76),Z879,Z879⟩,⟨Z1604,Z5344,Z1604,Z1604⟩,⟨(R u111 Z2443 111),Z7111,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3654,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z928,(R (R (R Z4817 u12 12) u76 76) u107 107),Z928,Z928⟩,⟨(R u1 Z1663 1),Z5419,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z7146,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z297,Z3864,Z297,Z297⟩,⟨(R u7 Z1137 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u4 Z1825 4),(R Z5675 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7336,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4178 u84 84) u120 120),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u94 Z1326 94),(R Z5063 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6886,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3071,Z7524,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4750 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1487,Z5206,Z1487,Z1487⟩,⟨(R Z2212 u47 47),Z7037,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3451,Z7707,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z971,(R (R (R Z4835 u12 12) u76 76) u120 120),Z971,Z971⟩,⟨Z1723,Z5504,Z1723,Z1723⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7181,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3988 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z4905 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u116 Z1861 116),(R (R Z5722 u107 107) u120 120),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2849,Z7388,Z2849,Z2849⟩⟩,⟨⟨(R Z540 u76 76),Z4423,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,(R Z5096 u84 84),Z1369,Z1369⟩,⟨Z2055,Z6913,Z2055,Z2055⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7572,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z800,(R (R (R Z4766 u12 12) u76 76) u84 84),Z800,Z800⟩,⟨Z1556,(R Z5249 u107 107),Z1556,Z1556⟩,⟨(R Z2268 u12 12),Z7067,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3506,Z7753,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z4852 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1751,(R Z5548 u120 120),Z1751,Z1751⟩,⟨(R u116 Z2645 116),Z7244,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4949 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1919,(R Z5787 u120 120),Z1919,Z1919⟩,⟨(R u64 Z2886 64),Z7448,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z651,(R Z4616 u107 107),Z651,Z651⟩,⟨Z1390,(R Z5128 u84 84),Z1390,Z1390⟩,⟨(R u57 Z2086 57),Z6939,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,Z7601,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4785 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1588,(R Z5307 u120 120),Z1588,Z1588⟩,⟨(R (R Z2320 u46 46) u61 61),Z7089,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z7814,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1773,(R Z5617 u107 107),Z1773,Z1773⟩,⟨(R u116 Z2706 116),Z7299,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5021 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1957,(R Z5840 u120 120),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7495,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4734 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1424,(R Z5172 u84 84),Z1424,Z1424⟩,⟨(R (R Z2161 u46 46) u58 58),Z6992,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,Z7651,Z3390,Z3390⟩⟩,⟨⟨Z888,(R (R Z4801 u12 12) u76 76),Z888,Z888⟩,⟨Z1612,(R Z5360 u120 120),Z1612,Z1612⟩,⟨(R u111 Z2451 111),Z7117,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u3 3),(R (R Z4821 u12 12) u76 76),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u65 Z1692 65),Z5436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7153,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u4 Z1833 4),(R Z5684 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2771 u125 125),Z7355,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4242 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1341,(R (R Z5070 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3106 116),Z7532,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5219 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2245,Z7048,Z2245,Z2245⟩,⟨Z3470,Z7717,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3715,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4839 u12 12) u76 76),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1733,Z5513,Z1733,Z1733⟩,⟨(R u116 Z2602 116),Z7202,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3996 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R Z4915 u84 84),Z1193,Z1193⟩,⟨Z1874,(R Z5754 u107 107),Z1874,Z1874⟩,⟨Z2863,Z7407,Z2863,Z2863⟩⟩,⟨⟨Z599,(R Z4502 u120 120),Z599,Z599⟩,⟨Z1375,(R Z5105 u84 84),Z1375,Z1375⟩,⟨Z2061,Z6922,Z2061,Z2061⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7581,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4770 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1565,Z5273,Z1565,Z1565⟩,⟨Z2285,Z7072,Z2285,Z2285⟩,⟨Z3515,Z7769,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3776,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1067,(R (R Z4857 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1755,(R Z5569 u120 120),Z1755,Z1755⟩,⟨(R u116 Z2649 116),Z7258,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4028 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4973,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1923,(R Z5796 u107 107),Z1923,Z1923⟩,⟨(R (R Z2901 u52 52) u54 54),Z7461,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z657,Z4648,Z657,Z657⟩,⟨Z1394,(R (R Z5135 u84 84) u120 120),Z1394,Z1394⟩,⟨(R u57 Z2099 57),Z6951,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3359,Z7612,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4789 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1592,(R Z5324 u120 120),Z1592,Z1592⟩,⟨Z2339,Z7096,Z2339,Z2339⟩,⟨Z3566,Z7829,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z268,Z3825,Z268,Z268⟩,⟨Z1105,(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),Z1105,Z1105⟩,⟨(R Z1790 u3 3),Z5634,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7307,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1290,Z5037,Z1290,Z1290⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5847 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7503,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,(R (R Z4738 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5184 u84 84) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2171,Z6996,Z2171,Z2171⟩,⟨Z3420,Z7660,Z3420,Z3420⟩⟩,⟨⟨Z910,(R (R Z4805 u12 12) u76 76),Z910,Z910⟩,⟨(R u94 Z1633 94),(R (R Z5387 u107 107) u120 120),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2472,Z7122,Z2472,Z2472⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R (R (R Z4810 u12 12) u76 76) u120 120),Z915,Z915⟩,⟨Z1640,(R Z5400 u120 120),Z1640,Z1640⟩,⟨(R u111 Z2489 111),Z7130,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1114,(R (R Z4878 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1816 u107 107),(R Z5650 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7316,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4144 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5052,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1984 7),(R Z5857 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7514,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4743 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5194,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7005,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3428,Z7690,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z4827 u12 12) u76 76),Z958,Z958⟩,⟨(R u65 Z1701 65),(R Z5461 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7166,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z3976 u12 12) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u116 Z1847 116),Z5701,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2830,Z7366,Z2830,Z2830⟩⟩,⟨⟨(R Z492 u76 76),(R Z4303 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1355,(R Z5075 u84 84),Z1355,Z1355⟩,⟨Z2031,Z6895,Z2031,Z2031⟩,⟨Z3255,Z7545,Z3255,Z3255⟩⟩,⟨⟨Z782,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z782,Z782⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5234,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2254,Z7057,Z2254,Z2254⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4844 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1740,(R Z5529 u120 120),Z1740,Z1740⟩,⟨(R Z2635 u52 52),Z7216,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z334,(R (R Z4006 u12 12) u76 76),Z334,Z334⟩,⟨Z1203,Z4930,Z1203,Z1203⟩,⟨Z1895,(R Z5776 u120 120),Z1895,Z1895⟩,⟨Z2869,Z7419,Z2869,Z2869⟩⟩,⟨⟨Z625,(R Z4556 u107 107),Z625,Z625⟩,⟨Z1381,(R Z5117 u84 84),Z1381,Z1381⟩,⟨(R Z2077 u120 120),Z6928,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3319,Z7589,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4777 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1578,(R Z5289 u120 120),Z1578,Z1578⟩,⟨(R (R Z2293 u76 76) u107 107),Z7078,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3524,Z7783,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R (R Z4862 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1761,(R Z5589 u107 107),Z1761,Z1761⟩,⟨Z2657,Z7274,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z4999 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1937,(R Z5807 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7470,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z679,(R Z4699 u120 120),Z679,Z679⟩,⟨Z1401,(R Z5151 u84 84),Z1401,Z1401⟩,⟨(R u121 Z2128 121),Z6967,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7633,Z3378,Z3378⟩⟩,⟨⟨Z871,(R (R Z4794 u12 12) u76 76),Z871,Z871⟩,⟨Z1601,(R Z5337 u120 120),Z1601,Z1601⟩,⟨(R u111 Z2435 111),Z7103,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R (R Z4814 u12 12) u76 76),Z922,Z922⟩,⟨Z1649,(R Z5415 u120 120),Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z7141,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1129,(R (R Z4883 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨Z2758,Z7325,Z2758,Z2758⟩⟩,⟨⟨(R Z461 u12 12),(R Z4168 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1317,(R Z5059 u84 84),Z1317,Z1317⟩,⟨(R u7 Z1996 7),(R Z5872 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7518,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4747 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1476 94),Z5200,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2209,Z7023,Z2209,Z2209⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z4831 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7175,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3982 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1855,Z5709,Z1855,Z1855⟩,⟨Z2842,Z7378,Z2842,Z2842⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4403,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1364,(R Z5081 u84 84),Z1364,Z1364⟩,⟨Z2047,Z6901,Z2047,Z2047⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7563,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z794,(R (R (R Z4763 u12 12) u76 76) u84 84),Z794,Z794⟩,⟨(R u94 Z1547 94),(R Z5244 u120 120),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2264 u12 12),Z7061,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3501,Z7744,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z4848 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1746,(R Z5539 u120 120),Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z7229,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z4939,Z1210,Z1210⟩,⟨Z1902,(R Z5783 u120 120),Z1902,Z1902⟩,⟨(R Z2875 u120 120),Z7440,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z647,(R Z4596 u107 107),Z647,Z647⟩,⟨Z1387,(R Z5123 u84 84),Z1387,Z1387⟩,⟨(R Z2081 u120 120),Z6936,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3328,Z7593,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4782 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1584,(R Z5295 u120 120),Z1584,Z1584⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7084,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3534,Z7798,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z4866 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1765,Z5609,Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z7295,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4048 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5013,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5820 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7491,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u94 Z684 94),(R Z4724 u120 120),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1409,(R (R Z5157 u84 84) u107 107),Z1409,Z1409⟩,⟨Z2151,Z6978,Z2151,Z2151⟩,⟨Z3385,Z7644,Z3385,Z3385⟩⟩,⟨⟨Z882,(R (R Z4798 u12 12) u76 76),Z882,Z882⟩,⟨Z1605,Z5345,Z1605,Z1605⟩,⟨(R u111 (R Z2448 u107 107) 111),Z7112,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R (R Z4818 u12 12) u76 76),Z935,Z935⟩,⟨(R u1 Z1666 1),(R Z5428 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z7147,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨(R u7 Z1139 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u4 Z1827 4),(R (R Z5677 u107 107) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7339,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z473,(R (R Z4180 u84 84) u120 120),Z473,Z473⟩,⟨Z1328,(R Z5065 u84 84),Z1328,Z1328⟩,⟨(R u71 Z2013 71),Z6887,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z3090 64),Z7526,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1490,Z5207,Z1490,Z1490⟩,⟨Z2242,Z7038,Z2242,Z2242⟩,⟨Z3454,Z7708,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4836 u12 12) u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1724,(R Z5507 u120 120),Z1724,Z1724⟩,⟨(R u116 Z2589 116),Z7184,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3990 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z4908 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1866 u68 68),Z5732,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2850,Z7398,Z2850,Z2850⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4451,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1370,(R Z5098 u84 84),Z1370,Z1370⟩,⟨Z2056,Z6918,Z2056,Z2056⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7574,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z804,(R (R (R Z4767 u12 12) u76 76) u84 84),Z804,Z804⟩,⟨Z1557,(R Z5265 u120 120),Z1557,Z1557⟩,⟨Z2279,Z7068,Z2279,Z2279⟩,⟨Z3508,Z7754,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z4853 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1752,Z5550,Z1752,Z1752⟩,⟨(R u116 Z2646 116),Z7250,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4022 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4950,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1920,Z5788,Z1920,Z1920⟩,⟨(R u64 Z2887 64),Z7449,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z652,Z4631,Z652,Z652⟩,⟨Z1391,(R (R Z5129 u84 84) u107 107),Z1391,Z1391⟩,⟨(R u57 Z2089 57),Z6941,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4786 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1589,(R Z5311 u120 120),Z1589,Z1589⟩,⟨(R u111 Z2332 111),Z7090,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3551,Z7819,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1787 u3 3),(R Z5621 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R u116 Z2713 116) u120 120),Z7300,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4122 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5025 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1963,Z5842,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7497,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4735 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1427,(R Z5173 u84 84),Z1427,Z1427⟩,⟨(R (R Z2162 u46 46) u58 58),Z6993,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨Z897,(R (R Z4802 u12 12) u76 76),Z897,Z897⟩,⟨Z1614,Z5362,Z1614,Z1614⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7118,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u3 3),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u65 Z1694 65),(R Z5440 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7154,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3895 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z4893 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u4 Z1836 4),Z5685,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2825,Z7356,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),(R Z4244 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1346,(R Z5071 u84 84),Z1346,Z1346⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6891,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u116 Z3117 116),Z7535,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z758,(R (R (R Z4755 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5221,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2247,Z7049,Z2247,Z2247⟩,⟨Z3471,Z7723,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z5514,Z1734,Z1734⟩,⟨(R (R Z2611 u118 118) u122 122),Z7203,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3998 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,(R Z4917 u84 84),Z1195,Z1195⟩,⟨Z1876,(R (R Z5758 u107 107) u120 120),Z1876,Z1876⟩,⟨Z2864,Z7412,Z2864,Z2864⟩⟩,⟨⟨Z609,Z4510,Z609,Z609⟩,⟨Z1376,(R Z5111 u84 84),Z1376,Z1376⟩,⟨Z2067,Z6923,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7582,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z808,(R (R Z4771 u12 12) u76 76),Z808,Z808⟩,⟨Z1566,(R Z5274 u120 120),Z1566,Z1566⟩,⟨(R Z2289 u107 107),Z7073,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3517,Z7772,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3780,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1070,(R (R Z4858 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1757,(R Z5574 u120 120),Z1757,Z1757⟩,⟨Z2651,Z7261,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4030 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z4976 u120 120),Z1235,Z1235⟩,⟨Z1924,(R Z5798 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7463,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z663,Z4655,Z663,Z663⟩,⟨Z1395,(R Z5137 u84 84),Z1395,Z1395⟩,⟨(R u121 Z2115 121),Z6953,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7613,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,Z5327,Z1594,Z1594⟩,⟨(R (R Z2346 u110 110) u125 125),Z7097,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩⟩,⟨⟨⟨Z269,Z3828,Z269,Z269⟩,⟨(R u94 Z1107 94),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z1791 u3 3),(R Z5635 u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7308,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4131 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5038,Z1302,Z1302⟩,⟨(R (R Z1975 u110 110) u118 118),Z5848,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7505,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4739 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5187 u84 84) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2177,Z6997,Z2177,Z2177⟩,⟨Z3422,Z7663,Z3422,Z3422⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4806 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u94 Z1634 94),Z5391,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u64 Z2473 64),Z7123,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38293 ok38293)
