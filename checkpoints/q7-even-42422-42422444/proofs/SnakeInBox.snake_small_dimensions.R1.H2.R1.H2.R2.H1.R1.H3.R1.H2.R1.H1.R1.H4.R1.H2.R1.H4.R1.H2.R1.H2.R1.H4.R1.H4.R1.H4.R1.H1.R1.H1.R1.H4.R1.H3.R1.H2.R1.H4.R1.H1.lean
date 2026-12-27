import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s25119 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144040758250029158) (lf 90117) (lf 90117)) (node (lf 62126769446929) (lf 116556286296118) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690034767) (lf 7674521151578461880332) (lf 53332690034767) (lf 53332690034767)) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 119854821228568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11953940561512599404548) (lf 1144034160575987776) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13134550210374361710628) (lf 8560081968405024210970) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473749)) (node (node (lf 10671579283) (lf 954848890963263516) (lf 10671579283) (lf 10671579283)) (node (lf 114912724082829) (lf 8486466160781729382484) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957) (lf 126452897726475)) (node (node (lf 56628540203047) (lf 9371864818334892130348) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586627) (lf 1035947769116541018) (lf 6107586627) (lf 6107586627)) (lf 974899) (lf 125353386082368))) (node (node (node (lf 873787397950718084) (lf 1026906483658555416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11437260579116744491030) (lf 1026943867054456886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862871) (lf 8560145011103226118156) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 2214731785) (lf 774704901438930972) (lf 2214731785) (lf 2214731785)) (node (lf 56630687948871) (lf 1080992560946430016) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526599) (lf 8781397864592202580000) (lf 131407143526599) (lf 131407143526599)) (lf 3408225)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 7449747535) (lf 1008922872817385556) (lf 7449747535) (lf 7449747535)) (lf 61030076833871) (lf 85770967105564)) (node (node (lf 10994466657705893576714) (lf 8265123224305089069100) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681647172) (lf 1035953266674679908) (lf 186922681647172) (lf 186922681647172)) (lf 8523800631) (lf 1035940071326973963))) (node (node (node (lf 319495) (lf 112155286831128) (lf 319495) (lf 319495)) (node (lf 35738356211759) (lf 954875276826345536) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818512) (lf 909809593067274262) (lf 193520556818512) (lf 193520556818512)) (lf 3211569)) (node (node (lf 1237139) (lf 963856087936057372) (lf 1237139) (lf 1237139)) (node (lf 1908933) (lf 8634040108973627719756) (lf 1908933) (lf 1908933)) (node (lf 66528037642343) (lf 1044928579017981988) (lf 66528037642343) (lf 66528037642343)) (lf 3506539)) (node (node (lf 53328528793625) (lf 94562295398444) (lf 53328528793625) (lf 53328528793625)) (node (lf 62128917192783) (lf 8265123247394833252438) (lf 62128917192783) (lf 62128917192783)) (lf 140203773485263) (lf 94562295316491)) (node (node (lf 3020251149) (lf 8634112148975479734316) (lf 3020251149) (lf 3020251149)) (node (lf 1843413) (lf 6272523563778688778248) (lf 1843413) (lf 1843413)) (lf 2089087) (lf 1053958868151468043))) (node (node (node (lf 80999653353768227677749252) (lf 981901273039798296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5033746499) (lf 1080980466318344256) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7674701301061115166742) (lf 6913024035) (lf 6913024035)) (lf 3293511)) (node (node (lf 47832447049751) (lf 1080949679992602652) (lf 47832447049751) (lf 47832447049751)) (node (lf 129207314768067) (lf 8855464088253328293964) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 8560172060188781084734) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473785)) (node (node (lf 2617548835) (lf 1008900880973955116) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353741) (lf 8855491115348650704982) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792661942320) (lf 119855827861558)) (node (node (lf 3154468903) (lf 126450682822710) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253801626) (lf 7305658325498614562824) (lf 999920078253801626) (lf 999920078253801626)) (lf 17249067249) (lf 1035947767908483083)))) (node (node (node (node (lf 548899) (lf 131949449314315) (lf 548899) (lf 548899)) (node (lf 132503030849709) (lf 1026938369496236086) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701903) (lf 6125039685380314759180) (lf 69825498701903) (lf 69825498701903)) (lf 3195149)) (node (node (lf 1695889) (lf 1053965465221333016) (lf 1695889) (lf 1695889)) (node (lf 117111747289283) (lf 1080987063388209216) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718603460) (lf 891800691847495712) (lf 127558718603460) (lf 127558718603460)) (lf 3408215)) (node (node (lf 981871590655615122) (lf 8486466129995403804700) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 114912724033677) (lf 9371909876321398472788) (lf 114912724033677) (lf 114912724033677)) (lf 15906676909) (lf 116557292929048)) (node (node (lf 11745419427) (lf 8412670155297269645356) (lf 11745419427) (lf 11745419427)) (node (lf 14295916739) (lf 1080983765390327898) (lf 14295916739) (lf 14295916739)) (lf 1666396739890462770) (lf 128649974513671))) (node (node (node (lf 4630585349) (lf 85769960259608) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503480342) (lf 1053967664244621366) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612375) (lf 720658406167543830) (lf 140202699612375) (lf 140202699612375)) (lf 3391773)) (node (node (lf 5436219409) (lf 7895981168451274506268) (lf 5436219409) (lf 5436219409)) (node (lf 12027736550504854511622) (lf 1144046255204073536) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 8781442900588476366880) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)) (node (node (lf 6375858207) (lf 1026906485001322524) (lf 6375858207) (lf 6375858207)) (node (lf 7449731143) (lf 8855464092651374805076) (lf 7449731143) (lf 7449731143)) (lf 110621361578709332567638062) (lf 954848888546885643)) (node (node (lf 15772000427) (lf 8855419034664868462636) (lf 15772000427) (lf 15772000427)) (node (lf 1745093) (lf 9371999957110039068772) (lf 1745093) (lf 1745093)) (lf 17114783975) (lf 112159246712908))) (node (node (node (lf 1368199) (lf 125351036977176) (lf 1368199) (lf 1368199)) (node (lf 69823216672799) (lf 1026932871938015296) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248821471) (lf 6494001593950499291158) (lf 17248821471) (lf 17248821471)) (lf 3424567)) (node (node (lf 14161240211) (lf 1053928081825644572) (lf 14161240211) (lf 14161240211)) (node (lf 1044949476048404616) (lf 8486484170782192386124) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257893) (lf 1071961172301299748) (lf 15638257893) (lf 15638257893)) (lf 3408241)) (node (node (lf 53330676293661) (lf 981879282806997036) (lf 53330676293661) (lf 53330676293661)) (node (lf 12396644407632502292496) (lf 981902374564741206) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9372026984762366017710) (lf 963864887317676076)) (node (node (lf 97318390292621) (lf 8855491092258906521644) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (lf 1720444884563509310) (lf 1144030862645379156))) (node (node (node (lf 95117487743109) (lf 1053958868151468056) (lf 95117487743109) (lf 95117487743109)) (node (lf 13624729795) (lf 1026938369496236096) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 8560172038198548529174) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 18143619768329) (lf 8265060165114212745244) (lf 18143619768329) (lf 18143619768329)) (node (lf 1053962173263995074) (lf 8855473095452583051340) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411962059) (lf 8560226103384309628990) (lf 131407411962059) (lf 131407411962059)) (lf 3219847)) (node (node (lf 11476983971) (lf 1080958476085624876) (lf 11476983971) (lf 11476983971)) (node (lf 15101206673) (lf 1144031961552978006) (lf 15101206673) (lf 15101206673)) (lf 141303419363505) (lf 131950455947318)) (node (node (lf 11879702699) (lf 139646432968758) (lf 11879702699) (lf 11879702699)) (node (lf 14832853205) (lf 8560036922513145774088) (lf 14832853205) (lf 14832853205)) (lf 3162371) (lf 1035951068658057312)))) (node (node (node (node (lf 1335429) (lf 774704900767711256) (lf 1335429) (lf 1335429)) (node (lf 132503030833297) (lf 117655797940278) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451407) (lf 882782497342259212) (lf 69825364451407) (lf 69825364451407)) (lf 3244303)) (node (node (lf 1433759) (lf 1053967664244621336) (lf 1433759) (lf 1433759)) (node (lf 13758931077) (lf 1053967664244621376) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 1071944679626670112) (lf 61029942616135) (lf 61029942616135)) (lf 3391835)) (node (node (lf 1279039888305635340) (lf 8265123215508996046876) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8117504253868195217548) (lf 8634058127770183745620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856929895) (lf 125353386082328)) (node (node (lf 1450151) (lf 954857687056285740) (lf 1450151) (lf 1450151)) (node (lf 14430134419) (lf 8855464099248444571744) (lf 14430134419) (lf 14430134419)) (lf 16510632146) (lf 8053587975))) (node (node (node (lf 9463472261) (lf 954857684640038936) (lf 9463472261) (lf 9463472261)) (node (lf 12752076954) (lf 1080990361923141686) (lf 12752076954) (lf 12752076954)) (node (lf 140202699579599) (lf 7231844335302459260950) (lf 140202699579599) (lf 140202699579599)) (lf 3309861)) (node (node (lf 14026940557) (lf 8486276978811053899804) (lf 14026940557) (lf 14026940557)) (node (lf 15503909063) (lf 8265096220299510841420) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 8781505950983259668512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 12819095707) (lf 1035913684256079900) (lf 12819095707) (lf 12819095707)) (node (lf 16040730831) (lf 8855473099850629562452) (lf 16040730831) (lf 16040730831)) (lf 140203907735783) (lf 1035913685262712860)) (node (node (lf 15771984035) (lf 8634085127377715462188) (lf 15771984035) (lf 15771984035)) (node (lf 12618104419007622332438) (lf 1053968764695822438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 206716307161192) (lf 963886874261880843))) (node (node (node (lf 1188959098322862084) (lf 8053587992) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362592305) (lf 112158239719488) (lf 4362592305) (lf 4362592305)) (node (lf 15101206689) (lf 7674593214670058078230) (lf 15101206689) (lf 15101206689)) (lf 3350935)) (node (node (lf 1745053) (lf 918820090991345692) (lf 1745053) (lf 1745053)) (node (lf 58829979607107) (lf 9371927886321861476428) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175145189) (lf 8191246172719034187814) (lf 16175145189) (lf 16175145189)) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 1053936877918666796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027448525) (lf 9371954913417183887446) (lf 14027448525) (lf 14027448525)) (lf 9372022478413690945710) (lf 1008900883591462956)) (node (node (lf 129754184655018) (lf 9372026947921477763116) (lf 129754184655018) (lf 129754184655018)) (node (lf 1558295504352788506) (lf 7231844327605877866504) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 141304358756543) (lf 1035945571099918422))) (node (node (node (lf 95118293049477) (lf 981902372551442456) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235375299) (lf 117655797940288) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8560199059796312801302) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 153933775577096) (lf 918820093944234012) (lf 153933775577096) (lf 153933775577096)) (node (lf 44535388921869) (lf 1053954471044661324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690250) (lf 8781695121958818873412) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408255)) (node (node (lf 55528357404707) (lf 7896125292435443646508) (lf 55528357404707) (lf 55528357404707)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (lf 9445818464107210014928) (lf 116557292929088)) (node (node (lf 12819226795) (lf 1053954470104891446) (lf 12819226795) (lf 12819226795)) (node (lf 15101305037) (lf 8781505937789120135176) (lf 15101305037) (lf 15101305037)) (lf 3252619) (lf 123154362990688)))) (node (node (node (node (lf 1597575) (lf 954848888546885656) (lf 1597575) (lf 1597575)) (node (lf 3691405331) (lf 1035947767908483126) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195735) (lf 6494019602851450667020) (lf 123710025195735) (lf 123710025195735)) (lf 3424537)) (node (node (lf 1187857) (lf 126451891093528) (lf 1187857) (lf 1187857)) (node (lf 125907840311429) (lf 1053968763756265536) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 7453232291282698944544) (lf 61029808136231) (lf 61029808136231)) (lf 3162463)) (node (node (lf 14832345243) (lf 8486511165991677591580) (lf 14832345243) (lf 14832345243)) (node (lf 8707854109071898083468) (lf 8412724220483030745172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826572574823) (lf 9060679704)) (node (node (lf 1908913) (lf 8634040091381441675308) (lf 1908913) (lf 1908913)) (node (lf 1744981) (lf 1035951067651424352) (lf 1744981) (lf 1744981)) (lf 8121147479) (lf 954875280248963148))) (node (node (node (lf 1613957) (lf 1144008871808172056) (lf 1613957) (lf 1613957)) (node (lf 532509) (lf 128650914381878) (lf 532509) (lf 532509)) (node (lf 9371954918370892693662) (lf 8781370837496880168982) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195179)) (node (node (lf 14027202705) (lf 9371720694350722990108) (lf 14027202705) (lf 14027202705)) (node (lf 1712327) (lf 954875279242330188) (lf 1712327) (lf 1712327)) (node (lf 9076870067985174806694) (lf 8560172043696106668064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 14966841503) (lf 9371999917527620468764) (lf 14966841503) (lf 14966841503)) (node (lf 16040714439) (lf 9371999948313946046548) (lf 16040714439) (lf 16040714439)) (lf 140203907735727) (lf 1080949679992307719)) (node (node (lf 3288703019) (lf 8486529189186280128556) (lf 3288703019) (lf 3288703019)) (node (lf 9076798001593970114710) (lf 1080992561483350122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105581) (lf 1026937269984591883))) (node (node (node (lf 221195) (lf 1053954470104891416) (lf 221195) (lf 221195)) (node (lf 1441187619047604256) (lf 1008922871206674496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 7305703369191469744150) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 30238247673875) (lf 1008892084880932892) (lf 30238247673875) (lf 30238247673875)) (node (lf 129206375243971) (lf 1008918474770874444) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8781695105466144456742) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 123156108132508) (lf 918828887084367916) (lf 123156108132508) (lf 123156108132508)) (node (lf 16174948559) (lf 1026938370838528086) (lf 16174948559) (lf 16174948559)) (lf 62129856716849) (lf 94567060668460)) (node (node (lf 3288719403) (lf 117653516058678) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 747672307484622856) (lf 122610245001371) (lf 122610245001371)) (lf 1153061708850118846) (lf 117656804851798))) (node (node (node (lf 774704907479523460) (lf 1080981565829988376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 55531042021443) (lf 1035947767908483136) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8781695096670051434518) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 10671595675) (lf 8412670146501176623132) (lf 10671595675) (lf 10671595675)) (node (lf 1495239061920104460) (lf 1144026463994839116) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175177963) (lf 3539327)) (node (node (lf 1315106069256880132) (lf 8486421102795223040044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5704933395) (lf 1026940569861783642) (lf 5704933395) (lf 5704933395)) (lf 9445818464106941382832) (lf 119855827861568)) (node (node (lf 16040583343) (lf 1026937269984591926) (lf 16040583343) (lf 16040583343)) (node (lf 14832738461) (lf 6272568601973985820684) (lf 14832738461) (lf 14832738461)) (lf 3547567) (lf 1053968763756265483))))) (node (node (node (node (node (lf 286725) (lf 1144040757645852683) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 1144030862041055286) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701915) (lf 8559964867118130970636) (lf 69825498701915) (lf 69825498701915)) (lf 3293449)) (node (node (lf 1187975) (lf 1144034160575987736) (lf 1187975) (lf 1187975)) (node (lf 13758931139) (lf 1026943867054456896) (lf 13758931139) (lf 13758931139)) (node (lf 1603336999258325028) (lf 747685501624156192) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133)) (node (node (lf 120407194820755) (lf 9371900838335818137628) (lf 120407194820755) (lf 120407194820755)) (node (lf 130305886871749) (lf 8634040113371674230868) (lf 130305886871749) (lf 130305886871749)) (lf 16175177933) (lf 9060679691)) (node (node (lf 10846928735012479320070) (lf 7896161321232462676012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107586579) (lf 8855491117547673960538) (lf 6107586579) (lf 6107586579)) (lf 811091) (lf 125351036977163))) (node (node (node (lf 1089541) (lf 1035913683047514136) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578662) (lf 1080987063388209206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 8560181039900245147660) (lf 140202833862863) (lf 140202833862863)) (lf 3244315)) (node (node (lf 3288473609) (lf 774704902110019612) (lf 3288473609) (lf 3288473609)) (node (lf 12027664488512300269574) (lf 128650914381888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 7010555469509138186272) (lf 131407143526567) (lf 131407143526567)) (lf 3440993)) (node (node (lf 2214846487) (lf 8486529180390187106332) (lf 2214846487) (lf 2214846487)) (node (lf 5302214727) (lf 9371954912317672259668) (lf 5302214727) (lf 5302214727)) (lf 61030076833839) (lf 85770967187484)) (node (node (lf 11745468587) (lf 8412697176895033917484) (lf 11745468587) (lf 11745468587)) (node (lf 22817710148) (lf 9371981942711529554020) (lf 22817710148) (lf 22817710148)) (lf 7986798679) (lf 1053954470104891399))) (node (node (node (lf 581639) (lf 116553870213144) (lf 581639) (lf 581639)) (node (lf 35738356211743) (lf 963882476215304256) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818464) (lf 936831191234150422) (lf 193520556818464) (lf 193520556818464)) (lf 3309873)) (node (node (lf 1269907) (lf 1008892084880850972) (lf 1269907) (lf 1269907)) (node (lf 1613961) (lf 8855401037858544992332) (lf 1613961) (lf 1613961)) (node (lf 66528037642341) (lf 1044931877552914468) (lf 66528037642341) (lf 66528037642341)) (lf 3285391)) (node (node (lf 18143888220177) (lf 918828887084285996) (lf 18143888220177) (lf 18143888220177)) (node (lf 62128917192781) (lf 8412697199984778100822) (lf 62128917192781) (lf 62128917192781)) (lf 140203773452495) (lf 954857684640038919)) (node (node (lf 3288703013) (lf 8855473077860397006892) (lf 3288703013) (lf 3288703013)) (node (lf 15034138836) (lf 7231754255613330292744) (lf 15034138836) (lf 15034138836)) (lf 69826438225983) (lf 1080980467862077524))) (node (node (node (lf 81000833945388945089052676) (lf 1008922871206674456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13624713411) (lf 116556286296128) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 8560145016600784257046) (lf 7181459523) (lf 7181459523)) (lf 3342663)) (node (node (lf 86871553228934) (lf 85769960554524) (lf 86871553228934) (lf 86871553228934)) (node (lf 981897982156300482) (lf 1026932873280389196) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407546245323) (lf 8781532989073698357310) (lf 131407546245323) (lf 131407546245323)) (lf 3506553)) (node (node (lf 2885984291) (lf 1026915279751872556) (lf 2885984291) (lf 2885984291)) (node (lf 123709085556881) (lf 1053959968602800214) (lf 123709085556881) (lf 123709085556881)) (lf 1657386792259289136) (lf 123154362794038)) (node (node (lf 4228243495) (lf 128649974513718) (lf 4228243495) (lf 4228243495)) (node (lf 990912328639266970) (lf 7453232278088559411208) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249067233) (lf 119855828107354)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433427463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686383) (lf 1035945568885194806) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701855) (lf 6272613637970259607564) (lf 69825498701855) (lf 69825498701855)) (lf 3260685)) (node (node (lf 1302663) (lf 123153356161048) (lf 1302663) (lf 1302663)) (node (lf 125908377182403) (lf 123153356161088) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 936836688792289312) (lf 129757741859012) (lf 129757741859012)) (lf 3424599)) (node (node (lf 1286173) (lf 8634040082585348653084) (lf 1286173) (lf 1286173)) (node (lf 130306155323533) (lf 8265123246295321624660) (lf 130306155323533) (lf 130306155323533)) (lf 15906480301) (lf 117656804573208)) (node (node (lf 15503515811) (lf 8486457131592242069548) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 1144034160576233562) (lf 14295916691) (lf 14295916691)) (lf 2023651) (lf 128651921014848))) (node (node (node (lf 2483134469) (lf 1144000075715018776) (lf 2483134469) (lf 2483134469)) (node (lf 12819194011) (lf 1080989262411497526) (lf 12819194011) (lf 12819194011)) (node (lf 122610245099679) (lf 6125039690877872898070) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 9731940489) (lf 8043555121041219354652) (lf 9731940489) (lf 9731940489)) (node (lf 14430036163) (lf 139646433427520) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 7231979448788838760480) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 10805829787) (lf 9371972895929856196636) (lf 10805829787) (lf 10805829787)) (node (lf 7449862223) (lf 1026937271326900308) (lf 7449862223) (lf 7449862223)) (lf 132507192090855) (lf 963856091224653852)) (node (node (lf 11745452195) (lf 981879284820557868) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 1080989262948466788) (lf 1761367) (lf 1761367)) (lf 17114783959) (lf 1144026464598868044))) (node (node (node (lf 1630343) (lf 126450682822680) (lf 1630343) (lf 1630343)) (node (lf 17114325167) (lf 1035940071326974016) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 7010510428015306260502) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 1286291) (lf 1080949679992520732) (lf 1286291) (lf 1286291)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 999906875724562468) (lf 16175145191) (lf 16175145191)) (lf 3441009)) (node (node (lf 35736342700049) (lf 1008900880973873196) (lf 35736342700049) (lf 35736342700049)) (node (lf 12396716465226540220432) (lf 9371927891819419615318) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8855513644349823500462) (lf 981879282806915079)) (node (node (lf 130304007577771) (lf 1053936878858616876) (lf 130304007577771) (lf 130304007577771)) (node (lf 1558297154224275530) (lf 8781325793804024987656) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 141304358953199) (lf 981902375571374166))) (node (node (node (lf 95118293082253) (lf 1080980466318344216) (lf 95118293082253) (lf 95118293082253)) (node (lf 14161600707) (lf 1035945568885194816) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7674737329858134196246) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 153933775577110) (lf 8486421093999130017820) (lf 153933775577110) (lf 153933775577110)) (node (lf 1053962173398212802) (lf 1035940072535146572) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411962027) (lf 8781587032269226901566) (lf 131407411962027) (lf 131407411962027)) (lf 3416479)) (node (node (lf 15235080355) (lf 94566053576748) (lf 15235080355) (lf 15235080355)) (node (lf 16174948497) (lf 8412724223781565628506) (lf 16174948497) (lf 16174948497)) (lf 132507191877809) (lf 9060679734)) (node (node (lf 12819243183) (lf 954875276826345526) (lf 12819243183) (lf 12819243183)) (node (lf 14832853197) (lf 8781397851398063046664) (lf 14832853197) (lf 14832853197)) (lf 3187075) (lf 1035951066443415563)))) (node (node (node (node (lf 1597573) (lf 85765531074584) (lf 1597573) (lf 1597573)) (node (lf 16174686353) (lf 1144031961552699446) (lf 16174686353) (lf 16174686353)) (node (lf 69825364418591) (lf 1044912086343516172) (lf 69825364418591) (lf 69825364418591)) (lf 3260687)) (node (node (lf 1695903) (lf 1080989262411497496) (lf 1695903) (lf 1695903)) (node (lf 15369674949) (lf 1080989262411497536) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 6494001599448057430048) (lf 61029942616103) (lf 61029942616103)) (lf 3440987)) (node (node (lf 10805813403) (lf 8634058096983858167836) (lf 10805813403) (lf 10805813403)) (node (lf 8707800064226900869260) (lf 8855419056655101018196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574827) (lf 126452897726488)) (node (node (lf 1368201) (lf 9371900847131911159852) (lf 1368201) (lf 1368201)) (node (lf 14698569923) (lf 1026943868396666976) (lf 14698569923) (lf 14698569923)) (lf 2023543) (lf 9060679744))) (node (node (node (lf 1122437) (lf 981879282806915096) (lf 1122437) (lf 1122437)) (node (lf 1392794) (lf 126451891093558) (lf 1392794) (lf 1392794)) (node (lf 140202699579551) (lf 7305631311597431685142) (lf 140202699579551) (lf 140202699579551)) (lf 3162407)) (node (node (lf 10805715081) (lf 8633850931400998748188) (lf 10805715081) (lf 10805715081)) (node (lf 127008023044291) (lf 8412670172889455689804) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7305793446681575456800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533)) (node (node (lf 14966579355) (lf 9371981903129110954012) (lf 14966579355) (lf 14966579355)) (node (lf 13893198023) (lf 1035944470581657684) (lf 13893198023) (lf 13893198023)) (lf 132507192058063) (lf 1035913683047514123)) (node (node (lf 1053937981860438178) (lf 8855446056262632734764) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12618104422856248573974) (lf 1080990362460094566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 206716307161192) (lf 1008922873824018516))) (node (node (node (lf 1122437) (lf 139646432968728) (lf 1122437) (lf 1122437)) (node (lf 4362592289) (lf 1144026463994478656) (lf 4362592289) (lf 4362592289)) (node (lf 17248821409) (lf 8191102048734865047574) (lf 17248821409) (lf 17248821409)) (lf 3522881)) (node (node (lf 1745029) (lf 954848888547180572) (lf 1745029) (lf 1745029)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145189) (lf 8191264187117543702566) (lf 16175145189) (lf 16175145189)) (lf 3391859)) (node (node (lf 123705863954589) (lf 1080958476085542956) (lf 123705863954589) (lf 123705863954589)) (node (lf 123709085573325) (lf 8486529212276024311894) (lf 123709085573325) (lf 123709085573325)) (lf 1974385) (lf 1035922479140667403)) (node (node (lf 1062946280693907596) (lf 1144008871808794668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287405265141786) (lf 7305631303900850290696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 140204310257855) (lf 1035945568885194763))) (node (node (node (lf 112710479093893) (lf 1008923970718318616) (lf 112710479093893) (lf 112710479093893)) (node (lf 8338874188302428700867) (lf 1144031961552699456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 8560226081394077073430) (lf 15772442819) (lf 15772442819)) (lf 3211601)) (node (node (lf 1269787) (lf 9371864809538799108124) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 9371999943915899535436) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690218) (lf 8781560015069509140550) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3441023)) (node (node (lf 55528357404677) (lf 8043699245025388494892) (lf 55528357404677) (lf 55528357404677)) (node (lf 5839167571) (lf 8486529214475047567450) (lf 5839167571) (lf 5839167571)) (lf 9445818464107210014896) (lf 116553870213131)) (node (node (lf 16040452267) (lf 112158239719478) (lf 16040452267) (lf 16040452267)) (node (lf 15101304989) (lf 8560172030501967134728) (lf 15101304989) (lf 15101304989)) (lf 3318163) (lf 1144037459715145824)))) (node (node (node (node (lf 1335443) (lf 963856087935844376) (lf 1335443) (lf 1335443)) (node (lf 34638307680295) (lf 1080983764853276726) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195727) (lf 7453250294686092181516) (lf 123710025195727) (lf 123710025195727)) (lf 3473689)) (node (node (lf 1140957193) (lf 128650914381848) (lf 1140957193) (lf 1140957193)) (node (lf 8412670172895966150788) (lf 1080990361923141696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 7674593220167616217120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244383)) (node (node (lf 10805813389) (lf 8634085118581622439964) (lf 10805813389) (lf 10805813389)) (node (lf 5436465227) (lf 8486511196778003169364) (lf 5436465227) (lf 5436465227)) (lf 62129856897103) (lf 139647037456408)) (node (node (lf 1908873) (lf 8855401020266358947884) (lf 1908873) (lf 1908873)) (node (lf 186922681647172) (lf 1080987063925211232) (lf 186922681647172) (lf 186922681647172)) (lf 8121147447) (lf 1008918475777507404))) (node (node (node (lf 1105927) (lf 4295409688) (lf 1105927) (lf 1105927)) (node (lf 368669) (lf 1144042956669141046) (lf 368669) (lf 368669)) (node (lf 9371950412022486253726) (lf 747680004066017302) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309867)) (node (node (lf 7674638256168252833928) (lf 85766202376220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1908935) (lf 9371900864724097204300) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 7674737335355692335136) (lf 1908841) (lf 1908841)) (lf 3391851)) (node (node (lf 1318945) (lf 1080949680529866780) (lf 1318945) (lf 1318945)) (node (lf 16040845519) (lf 1080980466855444564) (lf 16040845519) (lf 16040845519)) (lf 140203773485287) (lf 85770967646236)) (node (node (lf 26941055131661) (lf 8634103141776224976940) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101255893) (lf 1144042956669255786) (lf 15101255893) (lf 15101255893)) (lf 2105565) (lf 1035944471588290644))) (node (node (node (lf 352267) (lf 1080976068271767576) (lf 352267) (lf 352267)) (node (lf 1597507) (lf 1026937269984591936) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 8781442895090918227990) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 30238650343447) (lf 1026906483658850332) (lf 30238650343447) (lf 30238650343447)) (node (lf 129207314784459) (lf 9371954907919625748556) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 8560081977201117233194) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249)) (node (node (lf 123156108132496) (lf 954857684640202796) (lf 123156108132496) (lf 123156108132496)) (node (lf 15101206733) (lf 9371972927815693402198) (lf 15101206733) (lf 15101206733)) (lf 62129454063665) (lf 9060220982)) (node (node (lf 3288719399) (lf 119852807749686) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 882780298319003656) (lf 120410684874907) (lf 120410684874907)) (lf 1153061708849987774) (lf 1144031962157006934))) (node (node (node (lf 918820095555379332) (lf 117655797940248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 55531042086981) (lf 1053962166686400576) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 7674566195271317061658) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 120407194837147) (lf 8486457122796149047324) (lf 120407194837147) (lf 120407194837147)) (node (lf 1495237412451287052) (lf 8043744303011894837332) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15906726117) (lf 9060220939)) (node (node (lf 1368103) (lf 8633995055385167888428) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (lf 9445818463007429755056) (lf 119852807749643)) (node (node (lf 1450033) (lf 1035944469373550646) (lf 1450033) (lf 1450033)) (node (lf 8265136760400524181660) (lf 7231799293808627335180) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3383707) (lf 1080990361923141643))))) (node (node (node (node (node (lf 548869) (lf 128651921129578) (lf 548869) (lf 548869)) (node (lf 11216124826914795126800) (lf 981902372551442486) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332690034719) (lf 7305604284502109274124) (lf 53332690034719) (lf 53332690034719)) (lf 3326217)) (node (node (lf 1302673) (lf 1026943867054456856) (lf 1302673) (lf 1302673)) (node (lf 14295802051) (lf 1035951066443415616) (lf 14295802051) (lf 14295802051)) (node (lf 1062977070778040516) (lf 855771894291660832) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539285)) (node (node (lf 14698143899) (lf 8265105201110486532124) (lf 14698143899) (lf 14698143899)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (lf 16175177901) (lf 85770966892568)) (node (node (lf 10847144907794593103878) (lf 8043735273822407524396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 1053962167626055770) (lf 14430150867) (lf 14430150867)) (lf 811059) (lf 126452897726528))) (node (node (node (lf 872488965) (lf 1053928081825431576) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578646) (lf 123153356161078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 8781695091172493295628) (lf 140202833862815) (lf 140202833862815)) (lf 3277083)) (node (node (lf 5435957257) (lf 7527046286976412385308) (lf 5435957257) (lf 5435957257)) (node (lf 12027736546106338197510) (lf 1144042956669141056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 7674638256163890004000) (lf 127008828350631) (lf 127008828350631)) (lf 3473761)) (node (node (lf 2080595991) (lf 8634103132980131954716) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 8486529211176512684116) (lf 7449731147) (lf 7449731147)) (lf 69826438324303) (lf 85766202163211)) (node (node (lf 11611234467) (lf 8486484153190006341676) (lf 11611234467) (lf 11611234467)) (node (lf 1745107) (lf 8855491123045232099428) (lf 1745107) (lf 1745107)) (lf 7986798647) (lf 1053954470104891403))) (node (node (node (lf 1122439) (lf 117653516058648) (lf 1122439) (lf 1122439)) (node (lf 69823350956087) (lf 981896874993221696) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556703776) (lf 1044917583901655062) (lf 193520556703776) (lf 193520556703776)) (lf 3359031)) (node (node (lf 1728659) (lf 1026906483658768412) (lf 1728659) (lf 1728659)) (node (lf 1908945) (lf 963882478497087564) (lf 1908945) (lf 1908945)) (node (lf 132506789404901) (lf 936853181466918948) (lf 132506789404901) (lf 132506789404901)) (lf 3309935)) (node (node (lf 35736342732825) (lf 954857684640120876) (lf 35736342732825) (lf 35736342732825)) (node (lf 62127843418129) (lf 8634058128869695373398) (lf 62127843418129) (lf 62127843418129)) (lf 140203773452463) (lf 954857688062918700)) (node (node (lf 26941055082509) (lf 1035922480349102124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (lf 1720444884563640414) (lf 1080980466318344203))) (node (node (node (lf 81000834017446539126980612) (lf 1026937269984591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161584323) (lf 1144030862041055296) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7453367393773962166294) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 963857191810515078) (lf 1144000075715313692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1053955576194228418) (lf 9371972922318135263308) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407546245291) (lf 8560181067388035842110) (lf 131407546245291) (lf 131407546245291)) (lf 3539321)) (node (node (lf 3422855203) (lf 1035922479140831276) (lf 3422855203) (lf 3422855203)) (node (lf 132505178579089) (lf 9371999949413457674326) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107217) (lf 125353386082358)) (node (node (lf 7449468967) (lf 131948912050230) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 7674593206973476683784) (lf 999919527894007962) (lf 999919527894007962)) (lf 17248952545) (lf 1144034161180262490)))) (node (node (node (node (lf 1106053) (lf 139647037456504) (lf 1106053) (lf 1106053)) (node (lf 11879686289) (lf 1053959967663112246) (lf 11879686289) (lf 11879686289)) (node (lf 52232909938767) (lf 7674566187574735667212) (lf 52232909938767) (lf 52232909938767)) (lf 3162383)) (node (node (lf 1433735) (lf 1144037459110920216) (lf 1433735) (lf 1433735)) (node (lf 14295867589) (lf 1144037459110920256) (lf 14295867589) (lf 14295867589)) (node (lf 129757943210180) (lf 999887084515000352) (lf 129757943210180) (lf 129757943210180)) (lf 3490135)) (node (node (lf 18143888236557) (lf 8855401011470265925660) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793800333) (lf 8412697198885266473044) (lf 121509793800333) (lf 121509793800333)) (lf 8855504637150434525356) (lf 119855827861528)) (node (node (lf 15503581351) (lf 8634031084182186917932) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 8486529217773582450784) (lf 14698602707) (lf 14698602707)) (lf 2023635) (lf 128649974513675))) (node (node (node (lf 4630618117) (lf 94562295316504) (lf 4630618117) (lf 4630618117)) (node (lf 1556650) (lf 125352379449398) (lf 1556650) (lf 1556650)) (node (lf 140202699612367) (lf 6493974572352735019030) (lf 140202699612367) (lf 140202699612367)) (lf 3178789)) (node (node (lf 10805715085) (lf 8264916049926136627228) (lf 10805715085) (lf 10805715085)) (node (lf 15503777987) (lf 7896161338824648720460) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 7674701306558673305632) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 12819112095) (lf 8634112140179386712092) (lf 12819112095) (lf 12819112095)) (node (lf 14027448523) (lf 9371972926716181774420) (lf 14027448523) (lf 14027448523)) (lf 140203907735787) (lf 1008892087498440732)) (node (node (lf 129204361715875) (lf 9371927868729675431980) (lf 129204361715875) (lf 129204361715875)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975) (lf 963886874261880839))) (node (node (node (lf 1122313) (lf 128649974513688) (lf 1122313) (lf 1122313)) (node (lf 17114325151) (lf 1053954470104891456) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 7231871356900223533078) (lf 15101305041) (lf 15101305041)) (lf 3195197)) (node (node (lf 1745043) (lf 85769960472604) (lf 1745043) (lf 1745043)) (node (lf 58829979623499) (lf 8855419052257054507084) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145191) (lf 7453376409769309945894) (lf 16175145191) (lf 16175145191)) (lf 3457393)) (node (node (lf 53328528744465) (lf 1026915279751790636) (lf 53328528744465) (lf 53328528744465)) (node (lf 12396716473473078771728) (lf 8412724221582542372950) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9372026984762365821102) (lf 981879285827190828)) (node (node (lf 130303739125901) (lf 9371999926323713490988) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558297154224275482) (lf 6125039683181291503624) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 141304358887647) (lf 1008923973335646294))) (node (node (node (lf 112710479126669) (lf 116556286296088) (lf 112710479126669) (lf 112710479126669)) (node (lf 15235342531) (lf 1053959967663112256) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 8781541974282720559126) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 153933305790472) (lf 8633995046589074866204) (lf 153933305790472) (lf 153933305790472)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 8781650082664010203198) (lf 131407411765419) (lf 131407411765419)) (lf 3359103)) (node (node (lf 15235113123) (lf 1144008871808335916) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 8486511200076538052698) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081) (lf 112159246352448)) (node (node (lf 16040468655) (lf 981896874993221686) (lf 16040468655) (lf 16040468655)) (node (lf 14832853149) (lf 7674701293364533772296) (lf 14832853149) (lf 14832853149)) (lf 3195139) (lf 1053965467167572064)))) (node (node (node (node (lf 1204359) (lf 85766202163224) (lf 1204359) (lf 1204359)) (node (lf 1080961229026328720) (lf 1008926169741606966) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105784551419033653416149022) (lf 7305658327697637818380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293455)) (node (node (lf 1695919) (lf 125352379449368) (lf 1695919) (lf 1695919)) (node (lf 15369543813) (lf 125352379449408) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 7231871362397781671968) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)) (node (node (lf 88521223397517) (lf 981870488727535644) (lf 88521223397517) (lf 88521223397517)) (node (lf 8707854109071898132620) (lf 981901275053113428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856929871) (lf 126450682494987)) (node (node (lf 1908903) (lf 8043744281021662281772) (lf 1908903) (lf 1908903)) (node (lf 14698569875) (lf 9371972933313251541088) (lf 14698569875) (lf 14698569875)) (lf 8523817079) (lf 8053587979))) (node (node (node (lf 1155205) (lf 1026915279751708696) (lf 1155205) (lf 1155205)) (node (lf 12752076954) (lf 1144040757645852726) (lf 12752076954) (lf 12752076954)) (node (lf 8265145767599913156766) (lf 7453205264187376533526) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211559)) (node (node (lf 11879587985) (lf 8855211860285916020764) (lf 11879587985) (lf 11879587985)) (node (lf 8486466157489704943750) (lf 8486457149184428113996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 7674728328156437577760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359079)) (node (node (lf 12819095703) (lf 8855491083462813499420) (lf 12819095703) (lf 12819095703)) (node (lf 14966972619) (lf 8855491114249139077204) (lf 14966972619) (lf 14966972619)) (lf 132507192058031) (lf 1053928081825431559)) (node (node (lf 1417261) (lf 1008900882584829996) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 9372026979807314968678) (lf 14430134471) (lf 14430134471)) (lf 25233924214) (lf 1026937269984591879))) (node (node (node (lf 1187977) (lf 954875276826345496) (lf 1187977) (lf 1187977)) (node (lf 35738356162593) (lf 963886874261880896) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005126304) (lf 8560036930209727168534) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3547567)) (node (node (lf 116558702723204) (lf 963856087936139292) (lf 116558702723204) (lf 116558702723204)) (node (lf 120410416455883) (lf 8634085144969901506636) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908965) (lf 8781559997477323096102) (lf 1908965) (lf 1908965)) (lf 3506547)) (node (node (lf 123705863938193) (lf 94566053494828) (lf 123705863938193) (lf 123705863938193)) (node (lf 132505178595533) (lf 8634103164865969160278) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489) (lf 1053936879865249836)) (node (node (lf 129753983303820) (lf 112155286831158) (lf 129753983303820) (lf 129753983303820)) (node (lf 122610379350171) (lf 8560009900915381501960) (lf 122610379350171) (lf 122610379350171)) (lf 140203773386943) (lf 1053959967663112203))) (node (node (node (lf 112711552835717) (lf 1026938369496236056) (lf 112711552835717) (lf 112711552835717)) (node (lf 1613893) (lf 1008926169741606976) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8781587010278994346006) (lf 15772442787) (lf 15772442787)) (lf 3244369)) (node (node (lf 10404098780955983101962) (lf 7896161312436369653788) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535388872717) (lf 1080976068808933452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 8191291228506517274698) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473791)) (node (node (lf 1315075282931302404) (lf 8265060173910305767468) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6107603027) (lf 8634103167064992415834) (lf 6107603027) (lf 6107603027)) (lf 8892402629997261095088) (lf 117656804573248)) (node (node (lf 12819226791) (lf 981901273039798326) (lf 12819226791) (lf 12819226791)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045)) (lf 3482023) (lf 1035953265466703883)))) (node (node (node (node (lf 1597587) (lf 981870486713761816) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 119854821228598) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 8560054939110678544396) (lf 140202833862875) (lf 140202833862875)) (lf 3490073)) (node (node (lf 3288473613) (lf 131949449314328) (lf 3288473613) (lf 3288473613)) (node (lf 1630279) (lf 126451891093568) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8191102054232423186464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277151)) (node (node (lf 14832345229) (lf 8855446047466539712540) (lf 14832345229) (lf 14832345229)) (node (lf 5436465223) (lf 8634085149367948017748) (lf 5436465223) (lf 5436465223)) (lf 62129856897071) (lf 774704900767711239)) (node (node (lf 127555161342088) (lf 963864886311043116) (lf 127555161342088) (lf 127555161342088)) (node (lf 22817710162) (lf 8634112179761805312100) (lf 22817710162) (lf 22817710162)) (lf 8523800679) (lf 1026932871938015239))) (node (node (node (lf 73735) (lf 131948911968280) (lf 73735) (lf 73735)) (node (lf 173727132516380) (lf 131949449314358) (lf 173727132516380) (lf 173727132516380)) (node (lf 1843297) (lf 855766396733521942) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 1812127763) (lf 918820090991263772) (lf 1812127763) (lf 1812127763)) (node (lf 1630345) (lf 8412679180088710447180) (lf 1630345) (lf 1630345)) (node (lf 62129454243941) (lf 7674755349754201849888) (lf 62129454243941) (lf 62129454243941)) (lf 3441003)) (node (node (lf 18144022470681) (lf 9372026939125384740892) (lf 18144022470681) (lf 18144022470681)) (node (lf 8781650092566125297862) (lf 9372026969911710318676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131407411994831) (lf 1144000076319801372)) (node (node (lf 3020251173) (lf 1026915281094344748) (lf 3020251173) (lf 3020251173)) (node (lf 1761493) (lf 1144046255204139120) (lf 1761493) (lf 1761493)) (lf 1941725) (lf 1035944469373550603))) (node (node (node (lf 614411) (lf 112158239719448) (lf 614411) (lf 614411)) (node (lf 4765294659) (lf 1035944469373550656) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7231979443291280621590) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 47830836387863) (lf 1035913683047809052) (lf 47830836387863) (lf 47830836387863)) (node (lf 120410416439491) (lf 8486529206778466173004) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098538) (lf 8191237171017337569328) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633)) (node (node (lf 123156108116112) (lf 963864884029161516) (lf 123156108116112) (lf 123156108116112)) (node (lf 16174948557) (lf 8634112172065223917654) (lf 16174948557) (lf 16174948557)) (lf 1657386792662138960) (lf 116557292929078)) (node (node (lf 4228259887) (lf 123151745286198) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867210) (lf 6494001586253917896712) (lf 999920078253867210) (lf 999920078253867210)) (lf 1153061708313116862) (lf 1008926172358901850))) (node (node (node (lf 918828891648401540) (lf 1144031961552699416) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 55531042021381) (lf 1080983764853276736) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727339076) (lf 7305658335394219212826) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391829)) (node (node (lf 10537361555) (lf 8634031075386093895708) (lf 10537361555) (lf 10537361555)) (node (lf 1495239061920055308) (lf 8265105231896812109908) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 15906726093) (lf 116557292929035)) (node (node (lf 56628003266595) (lf 8855355984270085161004) (lf 56628003266595) (lf 56628003266595)) (node (lf 5839151171) (lf 8634112174264247173210) (lf 5839151171) (lf 5839151171)) (lf 974947) (lf 123154362794048)) (node (node (lf 62126769446959) (lf 1053958868151468086) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 7305586270103599759372) (lf 1826911) (lf 1826911)) (lf 3178761) (lf 126452897874022))))) (node (node (node (node (node (lf 286731) (lf 131950456012912) (lf 286731) (lf 286731)) (node (lf 11879702701) (lf 1008923970718318646) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701911) (lf 8191048000041778364428) (lf 69825498701911) (lf 69825498701911)) (lf 3178765)) (node (node (lf 1433745) (lf 1035951066443415576) (lf 1433745) (lf 1433745)) (node (lf 15369543875) (lf 1053965465221333056) (lf 15369543875) (lf 15369543875)) (node (lf 129757943210210) (lf 882793492458536992) (lf 129757943210210) (lf 129757943210210)) (lf 3359063)) (node (node (lf 14698111123) (lf 8412679153700431380508) (lf 14698111123) (lf 14698111123)) (node (lf 130305886871693) (lf 963886876543598676) (lf 130305886871693) (lf 130305886871693)) (lf 15906676941) (lf 9060220952)) (node (node (lf 10847144912192639614982) (lf 8265096202707324796972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698586323) (lf 9371999951612480929882) (lf 14698586323) (lf 14698586323)) (lf 679987) (lf 126450682822667))) (node (node (node (lf 2483101701) (lf 1080949679992307736) (lf 2483101701) (lf 2483101701)) (node (lf 11437512780695877238806) (lf 1035953265466703926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 7305604289999667413014) (lf 122610245099727) (lf 122610245099727)) (lf 3326235)) (node (node (lf 5436088337) (lf 7822194192156302082076) (lf 5436088337) (lf 5436088337)) (node (lf 12027736550504384708614) (lf 131949449314368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 8560081971703559094304) (lf 135805726941383) (lf 135805726941383)) (lf 3490145)) (node (node (lf 6375596055) (lf 8855464061865049227292) (lf 6375596055) (lf 6375596055)) (node (lf 6375989319) (lf 8634103163766457532500) (lf 6375989319) (lf 6375989319)) (lf 69826438291503) (lf 954848888546885639)) (node (node (lf 129204227498147) (lf 8634058105779951190060) (lf 129204227498147) (lf 129204227498147)) (node (lf 1810645) (lf 1053967665184194660) (lf 1810645) (lf 1810645)) (lf 7986667575) (lf 1080976068271767559))) (node (node (node (lf 1237127) (lf 119852807749656) (lf 1237127) (lf 1237127)) (node (lf 69823216672815) (lf 1008918473160097856) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321425) (lf 1071939182068531222) (lf 15101321425) (lf 15101321425)) (lf 3408183)) (node (node (lf 10403111059) (lf 1035913683047727132) (lf 10403111059) (lf 10403111059)) (node (lf 1712265) (lf 9371909871923351961676) (lf 1712265) (lf 1712265)) (node (lf 15638257893) (lf 1044939574134423588) (lf 15638257893) (lf 15638257893)) (lf 3375473)) (node (node (lf 53328528777241) (lf 963864884029079596) (lf 53328528777241) (lf 53328528777241)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (lf 9372026984762366017742) (lf 954857684640038923)) (node (node (lf 3020201997) (lf 9371981911925203976236) (lf 3020201997) (lf 3020201997)) (node (lf 52232909905995) (lf 7010438362724686807048) (lf 52232909905995) (lf 52232909905995)) (lf 1720444884563640382) (lf 116557293224020))) (node (node (node (lf 81000834017453136196747268) (lf 1035944469373550616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15235326147) (lf 981902372551442496) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7674728322658879438870) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 117657878806662) (lf 7896125283639350624284) (lf 117657878806662) (lf 117657878806662)) (node (lf 1053962173398221003) (lf 8634112166567665778764) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307900137643) (lf 8560199081786545356862) (lf 130307900137643) (lf 130307900137643)) (lf 3187075)) (node (node (lf 2886000675) (lf 1053936877918748716) (lf 2886000675) (lf 2886000675)) (node (lf 16175079633) (lf 1080981566367072342) (lf 16175079633) (lf 16175079633)) (lf 132507192107185) (lf 126452897726518)) (node (node (lf 7449600047) (lf 8053588022) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 8191102041038283653128) (lf 15101305051) (lf 15101305051)) (lf 141304291786976) (lf 1026943869403299936)))) (node (node (node (node (lf 1204357) (lf 139646433427467) (lf 1204357) (lf 1204357)) (node (lf 16174686381) (lf 1080981565829988406) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451415) (lf 8560009903114404757516) (lf 69825364451415) (lf 69825364451415)) (lf 3211535)) (node (node (lf 1695879) (lf 1035953265466703896) (lf 1695879) (lf 1695879)) (node (lf 15369609413) (lf 1035953265466703936) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1044923081459793952) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 2214830093) (lf 963856090218020892) (lf 2214830093) (lf 2214830093)) (node (lf 8707854109071898132676) (lf 8486484175180238897236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999) (lf 123154362794008)) (node (node (lf 1035923583015338118) (lf 8855392013067104190508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 8634103170363527299168) (lf 14430134467) (lf 14430134467)) (lf 1859795) (lf 131950455947328))) (node (node (node (lf 4630814725) (lf 918828887084204056) (lf 4630814725) (lf 4630814725)) (node (lf 1556634) (lf 1053968763756265526) (lf 1556634) (lf 1556634)) (node (lf 140202699612319) (lf 7010483406417541988374) (lf 140202699612319) (lf 140202699612319)) (lf 3195173)) (node (node (lf 11879456909) (lf 8412490002516081475612) (lf 11879456909) (lf 11879456909)) (node (lf 15503843527) (lf 8043735291414593568844) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 8560145022098342395936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)) (node (node (lf 10671579287) (lf 8855473069064303984668) (lf 10671579287) (lf 10671579287)) (node (lf 14966989007) (lf 8634112170965712289876) (lf 14966989007) (lf 14966989007)) (lf 132507192090799) (lf 1026906483658555403)) (node (node (lf 15772016811) (lf 8412724198492798189612) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672278) (lf 1144039658134372452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139654554501334) (lf 963886877550231636))) (node (node (node (lf 9739988966106397196292) (lf 131948912050200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 139650795946142) (lf 1080976068271767616) (lf 139650795946142) (lf 139650795946142)) (node (lf 17248821457) (lf 7305658333195195957270) (lf 17248821457) (lf 17248821457)) (lf 3277117)) (node (node (lf 1286277) (lf 1144000075715231772) (lf 1286277) (lf 1286277)) (node (lf 58829979639883) (lf 981896877006602316) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908967) (lf 7674737338654227218470) (lf 1908967) (lf 1908967)) (lf 3482023)) (node (node (lf 53330676293657) (lf 1035922479140749356) (lf 53330676293657) (lf 53330676293657)) (node (lf 12396716473473078755344) (lf 8634085150467459645526) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 9372026984762097385646) (lf 981879282806915083)) (node (node (lf 96768634470540) (lf 1080958476622889004) (lf 96768634470540) (lf 96768634470540)) (node (lf 1558297154224209946) (lf 6493974564656153624584) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 141304358887615) (lf 1026938371845161046))) (node (node (node (lf 112711552868493) (lf 1144030862041055256) (lf 112711552868493) (lf 112711552868493)) (node (lf 14161633475) (lf 1080981565829988416) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7674755344256643710998) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 1261025489527685128) (lf 8855355975473992138780) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 44535388921925) (lf 8855491109851092566092) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 8560289157077627813956) (lf 129207851638955) (lf 129207851638955)) (lf 3383707)) (node (node (lf 124256223805603) (lf 7822338316140471222316) (lf 124256223805603) (lf 124256223805603)) (node (lf 8855446076609906966672) (lf 8634085152666482901082) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419117745) (lf 116553870213127)) (node (node (lf 11745452199) (lf 1008918473160097846) (lf 11745452199) (lf 11745452199)) (node (lf 15101305045) (lf 8560145008904202862600) (lf 15101305045) (lf 15101305045)) (lf 3227907) (lf 1080987064931844192)))) (node (node (node (node (lf 1335431) (lf 918820090991050776) (lf 1335431) (lf 1335431)) (node (lf 3691405347) (lf 1026940568519524406) (lf 3691405347) (lf 3691405347)) (node (lf 105785658228184424664121374) (lf 8191102043237306908684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408153)) (node (node (lf 927837191354318982) (lf 1080990361923141656) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 125908377247941) (lf 1144039658134208576) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 7305658338692754096160) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 10537361549) (lf 8412724189696705167388) (lf 10537361549) (lf 10537361549)) (node (lf 8707854107422429315212) (lf 9371927890719907987540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856929839) (lf 131950455947288)) (node (node (lf 1450121) (lf 8412679162496524402732) (lf 1450121) (lf 1450121)) (node (lf 8043744303020015894674) (lf 8855473106447699329120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495) (lf 139647037456448))) (node (node (node (lf 13221601413) (lf 94566053412888) (lf 13221601413) (lf 13221601413)) (node (lf 532525) (lf 1080992560946430006) (lf 532525) (lf 532525)) (node (lf 9371954918371161129118) (lf 8560009908611962896406) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309863)) (node (node (lf 14027071633) (lf 774704905868115996) (lf 14027071633) (lf 14027071633)) (node (lf 1630405) (lf 8634031101774372962380) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266164902) (lf 8191237162221244547104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424615)) (node (node (lf 14966579351) (lf 1053928082765594652) (lf 14966579351) (lf 14966579351)) (node (lf 16040714443) (lf 1053958869091172436) (lf 16040714443) (lf 16040714443)) (lf 140203907735759) (lf 1053928081825431563)) (node (node (lf 26941055131685) (lf 9371954890327439704108) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038151) (lf 1144040757646000230) (lf 14967038151) (lf 14967038151)) (lf 25233924200) (lf 1026937272333533268))) (node (node (node (lf 106507) (lf 1026932871938015256) (lf 106507) (lf 106507)) (node (lf 4362477601) (lf 981901273039798336) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 7305676347593705472022) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 1237015) (lf 981870486714056732) (lf 1237015) (lf 1237015)) (node (lf 120410282221763) (lf 8855446073854818779212) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974505) (lf 8191291208715307974694) (lf 1974505) (lf 1974505)) (lf 3252619)) (node (node (lf 88521290514576) (lf 1144008871808253996) (lf 88521290514576) (lf 88521290514576)) (node (lf 15101206735) (lf 8855464093750886432854) (lf 15101206735) (lf 15101206735)) (lf 62129856913457) (lf 1080958477629521964)) (node (node (lf 129754184654988) (lf 116553870213174) (lf 129754184654988) (lf 129754184654988)) (node (lf 122610245066907) (lf 8781370829800298774536) (lf 122610245066907) (lf 122610245066907)) (lf 1153061708850118878) (lf 1080981567373705302))) (node (node (node (lf 112711552966797) (lf 1053959967663112216) (lf 112711552966797) (lf 112711552966797)) (node (lf 55530505150531) (lf 1026940568519524416) (lf 55530505150531) (lf 55530505150531)) (node (lf 8634112179769926238370) (lf 8560289131788860375062) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293521)) (node (node (lf 85232590831888008332066826) (lf 8265096193911231774748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1495239061920104516) (lf 9372026965513663807564) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1062978719843958954) (lf 3506559)) (node (node (lf 1315106069726666786) (lf 8412634126500250615852) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5704933443) (lf 8855464095949909688410) (lf 5704933443) (lf 5704933443)) (lf 9445818464107209818288) (lf 119852807749639)) (node (node (lf 16040452263) (lf 1008922871206674486) (lf 16040452263) (lf 16040452263)) (node (lf 14832803997) (lf 675616912335618060) (lf 14832803997) (lf 14832803997)) (lf 3514795) (lf 125353386246244)))) (node (node (node (node (lf 1597603) (lf 1008892084880637976) (lf 1597603) (lf 1597603)) (node (lf 34638307581975) (lf 1144034160575987766) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 8560081960708442816524) (lf 123710025195679) (lf 123710025195679)) (lf 3522841)) (node (node (lf 5435957261) (lf 139646433427480) (lf 5435957261) (lf 5435957261)) (node (lf 56630687883331) (lf 1144040757645852736) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214755541699262988326) (lf 8560036935707285307424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163)) (node (node (lf 990879889489084556) (lf 1008892086491807772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (lf 69826438324327) (lf 774704900767711243)) (node (node (lf 1400875) (lf 9371909854331165917228) (lf 1400875) (lf 1400875)) (node (lf 186922681647172) (lf 8855473108646722584676) (lf 186922681647172) (lf 186922681647172)) (lf 8523800663) (lf 1035940073541779532))) (node (node (node (lf 188423) (lf 8053506072) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 139646433427510) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 891795194289356822) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 5570224147) (lf 954848888547098652) (lf 5570224147) (lf 5570224147)) (node (lf 1712325) (lf 8486466156383682871372) (lf 1712325) (lf 1712325)) (node (lf 66527500755045) (lf 8781587015776552484896) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 35736342749209) (lf 1144000075715772444) (lf 35736342749209) (lf 35736342749209)) (node (lf 1712209) (lf 1144030862041350228) (lf 1712209) (lf 1712209)) (lf 131407411994799) (lf 94567060209708)) (node (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843415) (lf 6124949611188743929864) (lf 1843415) (lf 1843415)) (lf 17181802716) (lf 1053958870097805396))) (node (node (node (lf 42334217805837) (lf 963886874261880856) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033730115) (lf 1053958868151468096) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7305766419586253045782) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 47832447000599) (lf 1053928081825726492) (lf 47832447000599) (lf 47832447000599)) (node (lf 129206509461699) (lf 8634103159368411021388) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 7674728344649111994430) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251)) (node (node (lf 1335331) (lf 981879282807078956) (lf 1335331) (lf 1335331)) (node (lf 14027432081) (lf 8855473100950141190230) (lf 14027432081) (lf 14027432081)) (lf 1657386792662138928) (lf 117656804573238)) (node (node (lf 7449485359) (lf 125351036977206) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253867162) (lf 7231871349203642138632) (lf 999920078253867162) (lf 999920078253867162)) (lf 1148553160883421374) (lf 1035947770123173978))) (node (node (node (lf 918828892453707908) (lf 1008926169741606936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11953868503918561476612) (lf 119854821228608) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603338648727339044) (lf 8191102050933888303130) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424597)) (node (node (lf 14698127515) (lf 8855392004271011168284) (lf 14698127515) (lf 14698127515)) (node (lf 121510062301387) (lf 8412679184486756958292) (lf 121510062301387) (lf 121510062301387)) (lf 15906726061) (lf 117656804573195)) (node (node (lf 56628540137507) (lf 918828890037256236) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839151123) (lf 8855473103149164445786) (lf 5839151123) (lf 5839151123)) (lf 974931) (lf 125351036977159)) (node (node (lf 62126769446957) (lf 1080980466318344246) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034775) (lf 7453160222693544607756) (lf 53332690034775) (lf 53332690034775)) (lf 3211529) (lf 126451891093515))))))
set_option maxRecDepth 524288 in
private def p25119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371602e80571b8937466e887f51ba714246e54dd19b9e1fe427f8dca9b9f017402d8dbc9b8f017402b86c10cde371c6e6c50b1b971d4c11b87869b931b7435e4dc78f4237161a182f89b87174c1174d7f9afe37063498dbf8dba16d2197c32f06da025a6dec45b09c136ee1ba83d09b7316ac2ef40ad815a025a6dbc3eb07c536d6304865c9b670a946c6cd8d00a136c601480a300a136be23684f09b5b00c403d456b83da15ac198854a884f109c6d5c38d07b90f5e285831681930f5c064412f825e038a6cdc38d07ce10641ee44a78ad6085223ac4751b35128625084a70b2109b60f5821484d709b413585908c6718cc0c24da98a6e175a31bc637030d369e2d585e30842176a09bc13701c5369631681749b47119c242456f8ade15b62b685be9b0f0fd42df460783d604e43034d6584ba0a8a31bc637055118ae23684b482a318ac0a84d578bfa014245ac1f90a9d1bbe12e82a48dd7030407146e988b23432373c3670af51b7e1ae857a8daf13f42df46d58baa07e412746d183f2173c12746cf8bc63422362c5e30b5610842eb46b98d4e110204ec09d0056071435c46039ab6180c02846c38c6e0a9235fc60100a11ae602b8d6480cb015c03243838082355a1c0c381070517ae0ed85ea80a300f4028404f807a013a07ac05901e9060e020818280cf015c03340f780b203da153c043054d0a9602182a480c3015c03042a380860a8a154c0430551061e020818685a70174169406380ae018a35bc34305ed0e2e45a838a8d5f1b7c35b468b8dbe1a2a324c6df0c91186636f86188d531b7c357466b8dd619aa314c6eb0c51002e36b800a8cab1b9c6c345e98dce17a2329c6550ca5187e32a861e8d4f1aa435346978d521a5a341c6a90d0519be354866e8d6b1b3c35f46b18d9e1ae2336c6cf0cd91a7e36786b08c9b1bbc32646798dde1ad2328c6510cf11a7634f86c48c631a7c318423d8d8608f2327c6c30d3917be37485ee8bdb1ba42f6462f8dd218ba2c4c6d50b1119363688588847b193c11e45ef8c9a08f2005c5ef001517b62f6800a8bd317a4005418f8092063a071c04701c5039e02380e681cb011c0724cf9809233e26d0c4cf0961367e2f185be9b3b141c2df4d9b88e600826b1c50b03a118e66b18638856b012c15a4d998a5a17842ee46698ca219a26cbc35d061d188637386209b2b007414d461383e615420c2c0410309020630980808c0f02e4197809680cb181c0324d938416025a6c8c3bf02b5363e10680969b1b196c2fe4d8b816201e25b7c4cf0969183e04086650c1d2d165c38b6f080e2d126c1c65d0ccb1ba4332460d807a020430686e70bfa01440018d568cbf084404b4037806e01ea308c0810c1a184437386d70bfa197c6c182a286bf0d7c04b4d678a2224ca338c31b007a359a2f5c0a3064e12542f5434b8102183437386710695361601e8d849b1300dc03c45eb807a17aa6c3c60d01013616040860d0dce17f40284d579aae06126c1c00500a11b4e37586d30b11357e00580811abe17b231dc69f0c75196636b86589adb03046b646638ca2198a303c607010136060f685709aff0dec1ff83cc8343016c0d04d7d85620ee26bdc3751a9917de2fb86829af334942214d778b2a16ca6bac6f10d231bac34846dd8dbe1b7230ac61501011a3634686a90ded19f6375867c9ae7167c20385c89ae312fc68646ed8dde1bb46a34d6f9356103c4ce4d5d81563572366c0850d9935b6023813501c518ae31586018dae1802304c6e90c1118fe31f82048c0f183437386069abb00c403c45f18c2202022f5c0810c1a18442f585f10bfa197c6ae80509ad7020415286111ad31b5c32f46378c6e1a7c3304d6784c20a9205bc0b708a2056a6b2c061040618246b1c6e90c81190e19680968be717cc3214d5d800a0a92312c6c30c4918ce6ae86329ac31b9c319465b8dce196a6afc6e90c1d357637385fc9ab717cc31b4d598de21aee37586ba9aaf18dc04085f30c293556101863f810218fc373860c8d9b00d403c45f58bea1b326a9cd030b61354619f830e9a0f16546834d4f86b615c2325c5e10a6217622fcc5f90c9505ae0b585909a9b0e746a5c6830b6a17de2fb86e28bf717ec3764d49828e110a6a3c5950b9117ee2fd86d90b6935162ca85b49a87053c2214d418cfe0e7269fc5a10b91191637786449a7b161c1124d3b81be089233fc6df0cfd18762fb861c9a7319ec347c6ef0d1d1a1e37786869a6f006c00e84769a6b0fe40368155023d34ce0b681f3036534c62d38d2f81be0eba0f7c1ef03650e0e1ba83831a5b09fc00586570dce17a2695c4fd07d60b6c1874d298b62349e2208d258dba1b7c3514d238b4209141114d2186e60e6a68fc1f10365344e1348d129a3b347468f84bd09862baa68fcaf5097e2ba268ecae315c2130456e4d1b811e008268cc0c5072d099e13282670b211a66373869882bb0fc418c415982ba02140ac4d178a1616fa68ac0b50429344e19982e29a230fe42df4d0f859a137a686c5b308fe342e36d86ad8dd61ab2684c3f10b7d0da616683d086af0d5c1b480969a0f16cc682c5c71a071b64680c6ef0dd933fe2cc85b4819303240844cfd8b3616d24b4ca61046e263a45ac239047625a21c5c8e1046e22d21c4c3890716008267dc1ff0ac533e60b481ef031d33de1ff837b0795) (q (ReplayFast.packedGroup 6 0x1aa436546338c660142633c67b0d0e0eba5fdc4c70909192e2d4864a85e70bcc60082ef17f50bce17882f318cd392e68085c68b131624341839a9c9314042df4e4787f20c52722c2750911390e22d847e9c83166c6bd4e3f859a0f2a71ec375073934ee2d38d3a9c7716f408f4e3986f60da271bc3fd079917e62cd82250b6a17e43724e358dc633f2719c403079938c60b685909c5f16440b682329c5b33dc1ff86910d42110a715c05b03b21852714c04102c217a2713c2e505d638961f58d9c9c4705840ba4e218b3a171a6f1c0b51bc50c0e1f883030b7d387e5478237137138764e38237153d386e4df8237152d3866554823713a1385e54e8e15846e2712709caa71c2308dc4e746ed8dda1b62707c9cb1c1b08dc5514e0b86ea0f32704cd0b0b65381e4e98e05846e2aaa6facdf514fd380e5408237135938064c88dff846e298a6fec38d07a537ee22d84829b2304b46c84df994be37de11b898c9beb08dc4d54df38abe37c62fa86e09bdf1b6c6f6c67d0739363633f86bc9aeb116422e8a288b0335d41e64229863a36341544221844216041144deb83e2025a6f4c4fd09e5379e03e8509053537962f685fe9bc704b404b4de18bc6175a31cc1d9040618e40d04ddf89ba377611f819f0459149634b86f70d2a1ad428984db0afa1712208c4110a4a17126eac45908fd1aae1b9839c8cf319e43554dcb86e6372a6e9c4431ba31a9c37b4dcb9ae637161ce867f0de50fbe1f785be9b4716546bd4d9d871a0f7a6a0c5130b8d1ffe1478484815b02b43ff4c1b83e2093a602c4f90b7d200e058836e8ff31aa435e47eb8a0215ea3f0c0b100f91f4e20184428f7b19f4356847d0b060e6a3c3c3730cfa0e6a399c4d109091c0633f83a28d4b17942df42978d6a1382088c297091502b66ea80ad0fc203445fa87bc815b1a9408887eb07ce02b440185950f0e08e439980ff07be0ff438047a1835208ca352c0ad100616541b883871a9a1ef226fc51309bd044635287bd07ee044435287bd0fa62fd43f0805d00ae016c22083fd180a1b6c335867d0d760e742c182f909c21e843fc8c0787d60b6c1ee4c05815a351440147d397ea1f84056880306e20e341ce87d30cfa101c3fac6a108811c562228d250b69044608887bd0d4b02b440183bd0e2a1f4c2038cff0dc61a9c221814f0f0d10fe20183ce82230cfc05688030b2a017402d8bf50fc2044435086a30cfa1aec36e839d074616c42c1827509761a92088cbf50fc2044421f87f50e66352438a4bf580b201746dd87fb86ea1d4e6a086928d4b1d4c3d08d2b0d491fd621f80ad1006165407f87018e0216d23a9c27500ba016c1a1827b0ff613843fa85011b461fe2380c0ad1006165436c8d010b9208fc11746a589c21fe2088c443015a200c20387d308061f842ca81110c531b6c2da4111871a0ff402c80570c520444399865f87da0f4e07f83de815b1c0405685b90b76178c3c387eb0ffe08e411b87330ea60f4c3d0807703aa034406580cf034a1ef40108715029e0fdc222833f05060c621fbc6a10d4619f436e839d0afe16d21e9c0ad0bc61fac2f087fb1b8a19b435283430f0e1c541e8c14f08890db62358469004103961c383dc815b03942df80ad0d2a1ad46e842098412197a072c3f70fd60fcc6ea40ad80b201746e98371015a0f443f040ad9b3a0fdc3f583d31ba616342eb852d0a6e14e42ed8dcb0e02016402e805700b60e4c1c68395056a1f4c1b683e105ca0d8422a812d015a301c60283ad01ca2fd21b6c58d0bae14dc29c85db07b604c404b836d045611540568c1a9bb714e429b80971bae0db422a4dd782aa054c04b4dd39b3a0fdc3f583d31b9616fc6eb85050fc21d4c1ef823b01fe1cca1e9c05900ba0ff420e84210fc21f4c1bd83d29b9b07e42a54d9d87ee1fac6e5805d00b6375c3f0841d1b3a0f841ee8d9b0b1a1f4c2ed85d70a1e37343fc84df0d7a1b7467f87fe9b9b04c40fc83f70fd61c0402e805700b6150404b85bf09ca306c05880ad08a936766ce87a11bb61ef41fb87eb083a37346e985d709c616fa6e9c05d00ae164c3ff85b50db619ac17d827b0fea13ec2df4dcd80ba016c3fc8dcd0a1e0cdc26f854b0d7a07e436e85db0b2616d43ff4dcd8bae164c3ff85b50db61aec6e787f51ba616fa6cec3f70fd610743fd8dcd07ba37746ce85d69bbb0fdc3f5841d1b9a0f7416d82d50ff6152c0fc85db1b3b164c6ce87fe9b9b0fdc3f5841d0b1a176c2eb81f91b9a0b6c16a854a9b9b0fdc3f5841d0b1a176c2eb81f90a1e0dc46ed87bd00ba016c36b87f90a96137c19886bd0cfe0e6c13a8dcd061d376e1fb83c10fd5367616d87f91b3a1af436e85bf0a0e1fd426185b09b3b373c6ce87f49baf0fdc3f5805900ba36ec1e887bd06f60eec3e94dcb80b201741f383ef0fc236ec3de4dc7835213ca1fbcdc70b7e016402e8dcb0d821a5c6eb87e11b761ef41fb8dd49baf0fb46eacdd70e65372e6ea87f91b8e017402d84e11b9e115c3fa878704721ccc6e5848709a21fea6ecc467090d37566ea8dc70b7d37566e3805900ba015c6eb873307ee0fb41fc8dcb0f7a1f843d087fb1b7614b434a866d05f20bec19f827b1ba9375e11c87869bab15c426887f49b97016402e83f707da0fe43de87e10f4236ec6e2866d0d29371e6e387fb0a0a372a6e3cdc71ba1) (ReplayFast.packedGroup 6 0x3e1e28f8f871ab238827d7c37b13053eb632386db044616cc0bd84bb09653eae127822c9c13382472f4fa99e72397a7d3c3f3021208ca5a4c37506e62d227d2c33705cd3e8e13d8d389f4303cc7cfc19f04653e7628f859d0b893e6e13d87bc9f33116c6bb86db0d5a1aec23f81bd1b793e5e0d9822c9dbb16f476c83d3066e3b727cac19f1b793dde7bb86b29bf709ec6fd4f93880e17127c8c105049a0f7c2c685da9ae311642cb8d709b0336042bd4f8f89a615ea7c6c213012d3e2e0f9822c9b27084c6c94f3f86ba3cfa72ac2fb1caa120a739c26f1ce53e2626985709f0f117428f84da9f0b0d9c2b84dfb8d7a1b04354866f1bf6071c17d4f839a6612d27c0c37107393dfe0fd81d09efb12fc7304f7b951608e448f4f79816201ea7bbc68307453bde3de8ef69eeb09c423b4ec79d8e088a7b9cdad03ad3dc61fb84449edf119426284869edb0f9c2df4f6b872a041c1ef4f69865a0b927b3c27b1cd13d9613d8d209ec716b4257433384d20ccc1724f6193ea091458b4f5f86ea29da7aec5ab0b2122160a4814511093d6e20783ca9eb30bac19683189de73bcc46d4f578126093a7aac149104934962218d250b613d4e2038b429ea31af43548e5e8feb1a443fa4f4f847e36e27a6cdef0b6d3d0e00c8f429e970e3c0104ecb88b63b2c2704f49841e075a7a3c5a1048a171a7a2c0f9023d3d0e04782ea9e8309c41754f3f899a15c2731c5e31cc53cf613a8e8c9e770cfc2ae44b788ba165c25b4f3987423cde34186b2897316a425c4f358b2e3b2c7284eff89823c8c77f86f29e6713047304f038d6a08fc7814f31851e2fea797c5190982341a796c4c30abd3cae19b854c9e531b6c2db4f279b1a0e7273ace7505d53c9611f80f3045d394e3fd8e529e47167428c85c49e432a8428c8a989e3f100c2038afa9ca70dd47294f1d80420e461c885909a730dd46dd8d3907353c6e3de86da9e33179422a4d4d86e6353278bcd4b07453c5622d84c31a193c4e2228f119a4a16da376c6ed0b693c3e6a586aa9e1b1a0c3718d769e170a3c2454f098992121a783c5131a0d35362cc8d4c8bf716542fd8d7289bf137c2898f058d6a3c0e37a85c69a07340c67e4f0186ba134414782c89dff1b746bb4efd8a32388277dc4d3090d3be624a8d529def1b6c6bb47f98ff211fa77ac6db0b613bce0a388489de307cc2ba4eef899e12ca776c4d309193bae16282b909653ba626b86de9dcf08340eb4ea18d6a394218dc0a5063507be19b81ee9cd312fc734427f8b3a3a8212fc25f04fd08a605282289d77166475d4eaf89fe3aba292c5130a493b960138e229bc707ac6f146e78bca1b9a36fc5030dbd3b6e1f68eda9c5704cc7154e8d87f23a32771c4bd1ba937f61228d3e8dab04e436a412f87da37f2063c0c7025d39962f08e64819304cc0644d3389d634ca183c4e7060e073476fced51dbe01f21e9c2e705ca09bc1e94ee1832e066c2ba4edf8022004c0d9809505c93b762de85b90bae17742c6822b07bd3b6e07f83e09db303fc1194ed789ae0b2276ac087011206cc00f82e49da70cec0f980969da30cfc026827505913b3e2be84e09d9b1b242af4ecb9b9216d2764c46709f6121a763c58707353b162b18df10b6d3b0e12e82a69d830cdc0f984ed0a953afe2148d9c9d7b178c2ed4dfb84f637ea75dc3730761216e449885b04f621aa75ccb3304f62baa6d6c0ab1b593ade45288af04f6229a032c09f0642019275ac59104ce389e23880209aa716546a985c483df13b4713416982d207ba759c4fd08e60b642784eb187e615262f28e948a8f151c04a85489d5f06a40e84e698b2e116473485b28ccf12643334ead86ea0e6a755c3710771113e22786e29d5317ec2e24e2b87b2042231dc1a10c7638aa753c3970b21113e35384448247113c22685be809f048c050804e9d4b1b842d84151809601242d684b4809f03a40a8804e9d471b842db4ea18a32126a2fbc5f70b6d3a7e02580470b1e162c1dc4e9d8a3209147104e9b811a022c2f1824e8707059c1c14e99900e07fc3c94e978dda35da320c62f0c813a5628285be9d2703fc11744b78b62193436c44b3896e162c2594e918bc216fa747c5950b893a362858077063139ee2d48e7a8c1f183c1694e89811e00647444e8b84c20b4a2bbc1990aed3a2628184f905c9319e2d3837318ce0e7a6d9c009000636ca743c50109093a1622c847c9d070fac2df4d5f81b603646af4e818bfa196c1514db59b6a018a37bc5c90d731ae437b4e7f83f6067273ec5031b0d39ee02580490a6212da73cc04b009239de23284b48d7f163c0b7466783ca061218dc3490d7e19d213fc31b05de0b4c13f86590ccd36a62f08da8860b0c1413182e28c2b00fc09386149ceb0e3c739c2710b2115e601c83a9053515d62ba85b90af1109e1f582d5084d39c6465823913c939be1df8e6e89d30cdc274827105c939be2cc859b141d39b66eb8e5c8d2b1ad434a4e6b8596136a734c6db0d5a11f2733c45b08ba2b72732c5311cc716a42eb4e618b2e16c272fc45b08f939761f984549cb704b46f54525880614942c1857f1cb3136c6ac85c48a4b100c2928e529caf16f408f803500f92fee2328bfa9cab19bc3594e5388060f2a728c51108ba136a0e9c50b00ee074a6cac287052a0082007c00f1b29393e0fd855e9c9b))) (q (ReplayFast.packedGroup 6 0x403c00b80190eb203cc7fd87f50e9240243ff49b3843a0dd425d89b31e9a1d624d9c44f00e6265680688398a0e3c2a3fac5991afd1eae13a8d50843b10fc22784d506ea3f6c1fc8cf700e641c400b8019008e01240258ffb045a173c25982370f1e1e4c3c2875b098214448008c79043a3362227c43f089e33dc08c90228d733d744ca444f889e0344826844f20961ae42278799046e39044a547999c822772227c6b901a2113c3cc8df9087e1eac3fa88019c8225423fac2371c82278a3ccc9c9046e2a82227c6b901a210fc3cc844f208e1eae82880cf06860fdc22287ab046e053c41947ab8ef2276c8068cfd0db619f41ce86ab06e21ade7ae8a66889f1e6435c80d10f56414c06780d1059a0d0c35b8237128a20c40a7844f19f91ade3b889d7201a33f479a86db14ba19ac2648e450d6d1eae3cc86b90f561fd472089428feb0dd4166839d0d0219ec341866d0d1e1b8c35b90110b6e09d407984bb206d1eae35c83750f560e7411b86831c6a27523d5c6b906ea1e641668343073a1a04341866d0d6a1b8c17c85b503823b3a3ccd05901a225a435c87990f3739044a947998d7235ec11b859b13c91ae68348df51c1e034435c89910d7203446ff46b98d7220dc35c823710a11ae670980cf0d7225ac4bf8759029e0b341a1900d088a1fd4350899d0cfa1aec8408e5113891ae683180cf059a08dc3c9900d09aa122413a8e3d202a1ada2bec38f1eb9149626a8488887f41f421f907901a21494268850120ee403c3d987f30f361f743f680f30b2a37048084525887e412c21f906b087e26c421f90790a4a16542be89751b7e1a4c35e86f31a1d15f62ca8dbf0d261af43798d0f20a914964d98237151110fe21f83f9051e141c7a1843f0bce3f6a155c38f055609ca21fd07901a210fc824905d20da37e221fc0d120f2033c29284d10a0241dc8078017003203cc7fd822d047e10fc3a684c5846e1de221fc43f0f561f2416690111a721a4c13a8dbf098a165c400443f880641b46a387990de20b34348843e8a4b034483c852520b2380c2899047019e15f44af89730e9a0d0c80690270d7226944ca90810d0219ec2fa8d011fa915f6067857d046e29122bec343204e1ae411b8a670ef229e42d682b1201a131c80b452581a241e42928e19209e0b341a18f350fea3ff42be84c71c3915f679a9067046e20e44cf89c7029e0ac42228f630d421a8c28786bb0afa36fa833c0cf0f2e2a7c53985ad0562405e2c884b5071e405a292d06d12d2419c29250799c1e41e46fa50818b5a41fe7c08590a0f341a483c907d87f20a3c7ed85070bce3d0e1ae84d1061e3d0c83b5079a0f2381a7fec0cf200e3ff43ed900ca0f341e470984d120ee41ee3c982370eb141e629282cd20c941de067900d0a02121a173c33505cd41d62898fe0a0e708dc4c550718a0e033c8068486a0df08dc4e9506d880616546df86930de63c94719506b936e08dc5465069936a08dc5455067859a414a832c97f20c708dc5285061846e297a82fc993046e299282eca7b20b708dc4d3505994fa415e11b89a8a0ab08dc523505392de08dc5205051948a08dc4b9504f930208dc529504d930e08dc52c504b934208dc53a49b1950e08dc4d85049954a08dc4e6504794ae411611b8984a087299c11b8994a0830dec1ff8d309fab3d1c4a48fd513d940fe2898f469fab0d0c7ea503d983602140968e56983708cc60d822ea07707fc2af5039852a122281bd007091140d60f4822c8bef09d42fb50338a2616842e25031849e08ba817c33505c940b61fe812ea057144c0ff8fe0a053067c26e50279fbe37c47995025867e0ff4220502389a2140480750218a6e0d642b84657831612d22f4c5e90cae0a0280fc465091140761588f629edf14047b7501b8a02123280cc2b10969405e0c58ff285f70bec0df84e0a02b19b434050138b36352e6a58eac9a4f349c2da501186ea0da2807d007090d38ce1ba8e32a01b11ac2348ff2a01710a4097500988d608b47f985d11d3d0a662cd859713f501ce1fc8507002601cc14c8f588bef17dc1cf4ffd81fa03e407f846b08d2346c7fe8ff2a00f11ac68f5005866a10e2801c01702de06ac04b4ffb9ff63fca800c4c1096d28d62ca859b0b2e28d27ffc45d0a2213727fec4371d3d3fee04681b29ff30dbc1644ff78a26354a7fac3851eb93fce0108ff181fa347a7f7c9e513c639444f04fed8b3616644ec4feb82b6047a74cce990eb13d667ac83169fd307a40d94fe783e61762748c22d1a66164267bc5011d211cce28087328feb0ffc3fa8cf6947728ec2da4ddf88ba147c6ef8e208d73101c35c8e8e9fb3101c5334d0f8a260b346878fd909b6067c11f858304623f9607983689fc7103c7474fe19be635da7efc519098215727eec139045d3cc62838f309fb7141c688457d8afa136a7ecc51309b615f42e34fd780be0be27eac1ff0ac13f4e2d48eb49fa3101c6a44fcf84c60ba27e6c68b0d2528ee2ca859b14753f2e07183b89f9324dc11c8aa29f8f143c2b94f5388063d4a6b9c2451ae53f1650e8a7f048a2e2a7e1c0351f8302bc03c4fbf952a08e44944fbd82d208b268fc2331a3e08ba7ddc40f16993ee66bc85b49f6f11ac24344c58a02119426284849f6b16b42c84fb3866e15d269fcd011a7d3ec620186930de610fc792cf251a8d) (q (ReplayFast.packedGroup 6 0x402c071877b1833276c53e859b204616c45228f9b0db5038e3bb8fd5201616ac25d84bf1832265407185d51a1a03cc5fc90231cca27541fe859b1b82382a5fcc78f17f1343671782330b1e05a425845d59536408c52540e3a01630644ca83751faa143c68680e3149e14c452540e3849a408c3c78a9b01c61752686c233033e3c1260cc24b049a1de453e8a790a62399421890168eef402c3bb82370986402c3bd8a7a981735442a1833c8eef130c11f87770ef70dd47a64777898608dc1e385170a2a1dec3bb89db0b3616c468586db0dc21b640b98171038619f43de85f50c8a158c13c8347108e0e746af8d3c8383402c2d581c1045e08b40798c0b139626ac22d8c19139e178481185d91a1a25fa60cc5ab033e03cc4d58375139610043648169183237ec6dc85d907fa10c42dc85bb1c1639d434986a91cbe09d413d897f022e0c5a6fdc9cb08b626ac0cf80f30a1e341467b83810aba0b3413a833f12fe0fe46fd4c19897612f44e282b11f0612ca605c1c11816306470646978d2e38da60cd00b18313436287864e9817383411681691faa16ac11b8d0d097612f454e8c0b17830ac47c141c1a01607044e589ab1782273c8118d2d932a25fa5e0c1c11396402c4d583751a5a116c3ac824b049a16ac4ca8fa912fe09d41fc835f1c3a2f044e285111e1603cc67b82cb061e35442dc8e4b8862175a5e0c4cf17813876126824b06be0fe480585ab0a1e34147858dfb822e0c42696c4bb097a27145e0c5ab056218fc3ac900b1356272c1268fd5132a038c4bf85d5095e11c470e45d58562092c80585ab0baa34142a183b91aa2163c1c78291096a062c01041c19c1a2f0411b900b0b560704686c3c71faa143c2888c0b953a133c6054bc1a0162f0460cc2370383116c53f8aa720462944166827b1bf613840de81c0978312ec7ea85ab097a2f0411b8c0b8f262a745fcc2b1095e11c423780cf00412f0622d82370b56402c682850f04963f5453f8793153a0ac42a1863f01e608ac67b82cd14a2354414882831d6a00843fcc58f0e87062c0b7463f9c5e08cc2c7816909690f1e3fc86c90d5a1aec72181bd1d9d0e067a88ece82bf38041e1900b0b56057c117822d01e6067c1c0898d130a256c4a28831029e33f436d86e30d7610043538dbd078e110a1c0c2d120c2402c2d582370b3608b40cf822f01e61dcc3b78a5719fa1b6c35d84011b7a0b34520902314c23c54261817302e20e0470444018d221aec1e68ecf07fa143c2ef415fa01608fc823815f131a1d0c4ad894508b6166c418814f19fa392c36c86e30dca19143538653088a110c12c8401015218fc2c382250446036c1e384e102ce18ea31fc59b12b6116c3a1814f19fa392c36d86e30dca1b4c3538653042e11142218259080a1004054863b1b7a3b3c166855912de408c4b4463b83b218ea1e7c0a90ab2077c31f415f85a2057c83042d1846e275a0afc59b08b6402c11f90470b5608dc0af83710b0e38bc079822b17823c546869023097e290452e82cd1cca14c415883fd1f5a1a441e7415f846e166c0af80f304560b445e0c237037a071c0e180c7022e044c4218bf91832302c074819717810b4678a9023148237041b4415f846e1dbc3b9859b08b608cc68f819f02be33f436d86bb0da6138410c82cd05a229048118a611e2a130c0b98d2d1c11408e2f09008a02f025c80ac21306d615d2685c5b11a16390a807c4c3201b37bc2d850098a063442803c2371339401611b89469aff169c6bf5001846e25527fec5b50db619f4355839d06ea410a78aca611e2a297a7fdc4d703393fc611b89509fd7275c7edc237128939567d4839d04ea1a0418886b5059636f2725c6bd0dba33f47004d7f81be35fc1e649af935e08dc54146c79c961b1a327c2cd19ed0206040864f082907060e08e549fb319f43554fd580363fc27caca15048a2dc27a1c5131da9319e06f8c669e4f09ec7564dd39ba617223fcc45b0abe06e40e187f91d9d3c2e1198e2f033e0dc4782cf271d9d21c6201840710e13b7e2018fd89dab3c14767c45b09b938be7178d1e9c8b0fb407f865f07c63f748024e35846e262270ec0cf08de3fca70cc2150339354607c83f906be354404b4dcb885a0b541f04d7f9f9a0eba6a8c06d062110d619a84349a7329dc11b89a29a1f29a411b89969a0b0cdc73982ea86bf0d441af4cf79b76336634a84da938f007c1cb49b586e63ea24d9c23713752656166827b1d5a34e441cc68101e61ad47ca82328eab0ffc22146b79a3e08cc00d801f072e38c2039c07301fe401c41c80730d6e03fc11987550feb3f7460d475587da0f841e98edf1daa024c7f546b987fa0eba35bc0d107da03fc75f83c28bef08dc4e98dcb1339113e6e58a7087a30d0c1e8421d9a0a16d2039c0d1043a37e410e905d00e608747074073843a01cc3aa82370f1501ce1ba844f0a0e01cc838900d097617da262ca6d046e266210ec21d089e034403989950e8a10fe11b8770843b10fc227821d0a0e01cc262874d135641c480684bb0bee0dc41b986b8898b131411b9071097601cc806850714fe17dc1b883730d6d08762278073043a1fd43a889b520e2403425d83750a0e17da3fac7f50fff08dc3be47f5846e113c83884bb00e640341ba8507151617de2fb848a843b087421f844f1fb6141c03989b320e2) (ReplayFast.packedGroup 6 0x11c47f9875908463d0401c806c8eb3178c2eb8e5d0a86375a34bd02312aa16a44d88697100a1d6440383c70ff91a5e4ab80f901e616a403985e320461dec4c889cb139e271422d84bd0a223ea467b8275059601b4125822d033e07cc76785dd0d2e1b024d8c37506f62c1a3bdc5a920461dea4abc5a900e6178c81183f3045e347c119824b049a174c00b819f06a6397408d877b1322272c4e789c506ea12f472a477b846e1dec5534955a0f601cc2f18fd506d21adc1b186950496033c2c880f901e6408c1a989af1fe6044c72e83fd08463d0403689b104ea255c4c88955133a319c41b49b1967628f444e8b6706ea35fa4d7c26704e201b24abc59108e208dc3bdcaa3078e2a7234ace910bb10f1e25e8511078d183e1b48df486c703e42f1858d072e0064133826f00da04561258fe7045901b62f183f306a60c4408a806d1cba108c04b435386c60d4c04b436980e6178c1f980ff083a08bc68f8f911db616fc12580171dba34d46e58096837b1a541b44073837a01cc30745d59f0238ba039c0d100e5038e54b8ddf151d01ce07185d5037a01cc3bd89571a7208dc4c4906d137d255e52d8a9720da29da3bdc0e30baa06f4039877b131210444df477b837a01cc11b8a5b08222a5a071c0d101c517560de85d48eef16b42c8876f88de389a32bc503051a365a2e0c4710cad06f606881bd136217043b78777037a1dea31fc2b108de12d22e0c3c30ede1ddc2058595037a16d436d86d90d7634046ef8b6d099e16b4158863f01f229d42e08f951382171c116850f0f5705a42594799881e1d2a3bdc77b046e1e6452c477b9b46261a205c59501fe0fb41178233047e067c205477781a2255a346c59f01be37f434683ae8edf06f4834474f8a2610023a5c6db0db21a446808f2507991bb60cf86bb1d9d113e2ca86ec88571ddc23f440b8b6a1b6c36c86bb1a0236f46a382cb07fa0f82168c0ff025e10ac60d41bd81a2113c4ab81bd05a110262cc859b14090de68038a70837b1044836905d082241b42ca84091a1616c436d86d90d7634046ef81bd1292257c1228378837b10448368237037a29e476784cf0a261dba204c41120da12ec25f84c30ede1d3c3a5894912be091467e86d90dc61b944198d010d4e194c0a78dfd1e8e0964222840b08120f3a3b7c41120da16543b7823713b51dbe11b8a7914fa33f436d867d1ffa0e8c1ce85ad056209d413d83710c7e29142c881170232140c2378f588823165407f822f047e16d436d86d90cfa34041ce877b1a8d0b466fc89af089e255c22d8595208e100c1a582d10b623e647fb8969046e1b6c37182cb059a1ab43538a4108fa11041fc85030f550d2e4ad89451a0637f2168d04705a2100c2618595046e33f43b9876f10861b6437186dd1a021a9c7d88d470822110c22082cd048e09241a549af889e255c0718df901fe08cc0cf85950fea0fb407f83e105963b2a4abc44f01c626bc82f8e0306ea28ec11b8957178337bc67e4a3b9c8227a24e0c24f03f207d425949af81c6417c07f8233033e0fb422780e318363f7432f83e106e20b2c1ce86810d061ad43718dbd1475268e2818f3e889f113c83445f78a060c621a5c14d0695113e70080e3089e17dc4e989ab12d625542018dfd13431bc43fdc67d1c7917de0718e010bee08dc4f345f7889e17dc11780f31c0a08dc53f87fb1c6517de227823f1c0a08dc53f8e3d080634fc33d444f81fe08bc60d823f1fba04bc2fb844f1555253e28990331ab213723bdc3fd06e2197a307c073135d038e30780e300e61d5c3bd8073129a33f436d867d129e38f44d1494fa0161aac4cb477b8c1e01cc0718757046e01cc4ef859b0ef635ec53b494b84d60ee23bdd00b1e1e29a23abce3514b5183e07185d580e6057e4de82371529038e071860f1296057c071860f0786402c4d08e410ba9183e2ea815f0786038c11b900b0f3229d22eac0e32099057e83480e38786038c0af440189860f1a0e0c5e10a6239942b986070ae1038e80581c101c617543078401134e272432589c1097e1dea200d00b0382038c116822f0baa183c0cf80f30b561d5c1ba877b080212fc36d8cfd12a6192c4a747579352178432590230bb2269460589728c1f402c116819f09861dec4d3845b0e961d3c4af84c312920de42cd8cfd0482090c12886db1c123b1435d827b04f20d1c1a0860f09c1175611b81c101c61d5c8058d3d0eae08b40b4819f1faa402c2d58d0d132a1dec25d84bf0baa192c5e08bf89a1b29f42f0864b2046176453c8a451817143c25f827b07011d5e11b84c30ef6402c53d84c3045a0f1c28785110ef6402c0b48a7905623bba071d00b01c635443ab89a712a2272467e90230db625ec33e8f268eaf402c6a8823f0b560de425d84bf1abe26543ab897d128625e42cd85311cca36fc68683fd0d2603cc7054757849609342d590230eae254c4e1859b19fa0ac41af8dbf0db618fc349867d01e636ec7058ead05960ff413a8c0a9abf12fc25d900b129226a44d2859b19fa408c29882b10db61b644b984b30cfa191413d817b1d8d354611f900b09860de43bd89a686f31dec1bc47778d3e3a8a1bcc9490e9e166c67e8d0b0db23824322827904fa3d342c38379044638a40b08da481c7402c3bb80e3046e34f653d8aa113c6408c2cd8a4d04f6352a071c2370eee)))) (q (q (ReplayFast.packedGroup 6 0x2a7e11c88c894cf107422a4a458292110a508c087011215324edc091012615324e8c20b0a6a15d2055c0ab00f90a2e234828b090927362548590871f0e3c13949c98a5613ca1c8c5ad072126be2808efa92a7254c2ba49ad86aa3eca4d3c1e903da13ca4d2c2630041267e174846904c6122a4cdc339077126562078a70932307e42a8498585ae0c3a4bdc48708d211ac4aac0cb0041254e04380890aa1220e1c686ec843b165410e487f8b2a3aa2439cf1f10e51a961f986a490fb01dc723487395fa103c585487190e221fc20788729003220c1ff887c8f3716bc2c8475994fe100c545474f818a16423a6c59514211d2e1fc83d68ddb0fb41ee46b78cbe3b6c2eac39305c910462888a9e8817169c1bd82cd081e07c47e683ca87a7067c1e9440182a6044c60d43d3859613821bcc087010a093a1b4c45b09b501b60368363878201ca0f8c40f07a507ae51a85b080db0de403681f103d637e403985e520120d8c4e6897b0b2a09ec2088d4b134d0d8e11b8aa5149a165413d84111a9629ea0f5c1f100da0de40f580730bca0fcc2df900908020d8c2f29009046e0da41ba89951302250c67e874b081e0efc4b8436992e60da44a4440180e6179480483f30b7e0d8c2f2900908020dd44ca8a530b2a16d43a5840f077e290a200c9db148a0da62cd827b1e2d0d2e36d867d074507ae0f8806d06f201cc2f283f30b7e40240f58363208a08dc4c9834b081e0efc4c1436381fe40f411741eb80e61794804845b14ca256c52085950816295c1668f9909760d9c2da86db0d7636f426d819f0a1e08b4119857501f207ac12741f180da0de41b480730bca40240f883630802416c11b897b12a209ec80944018bca40242008375132a08dc5e089428803179480489c5046e100220fc31b01d910064b9874d04f639a419789a486c701cc1b48df70bca4024822823708010cbe732864b099a0d8c125832e880325bc4a282cd19fa1b6c34886bb1b7a067c1df82330ef63f921b1ce650a620d8c32541f180e61794804836903e2100453d8a4d13c609ec2cd8ead0d061b8c2d884bf153239941df83fd14da28ec426440180e627141b4840100e6179480489951c822752200c55318321de425d84bf080229e20f8c5e52012271452b8a5f0ee229044eb859b03e21b6c2d884bb097e2974200ce650a62192c1b38363884615d41258f8c83e30b3434886bb1b7a067c1df823314aa03cc71c406d86f201cc1f981f100da14342df85e306c6100420f875920ae265411b897c883f130c20f8237139a17544bd441f898608dc20f8375132a403c2ca898088031adc2008aa1132a293a200c4c30802293455285d584f63bda200c375132a403c2ca8a5286c70d8c6fc406d80da10042ea46b7950229ec53e85130986341c6bb823f0db61bb411645d58baa1adc3a789d1135216546df86f312a601cc6fe840f077e266a3a7c2370ba91ade03984c30d6e08dc4d389cd06ea35dc3a5840f077e266235bc4c300e608dc20f8375201e16542cc83bf133d107e20f89ac8bab17545548da314f9175603984c30baa2a9453d8d7706ea1d2c20783bf14d917562ea896d1b46257a2eac74f15020dd48078599077e29ca200c40100da1adc2ea4759846e272235bc2371002269a2eac40100da29ec55089e306ea130c2cd900c880301b403984010baa1a563cd89a88bab17544a48375201e16641df89468bab166c807837506e60efc821440180da01cc200823700e639bc0368a7d06ea40344f28a7d0f1e271403984bf153616a41df86b714de264442780f307fa35fa200c4010a1e1b1411b843f1fda403a21fc37506e6299a036cdf900da0d8e1b1898f12b6264c261841f8a263c1c1288fe086c708dc530874f14c901b61b1806c87a70dec697430b84ea39a2036c9c500e6178c4c2898f0e8a2514261859b19fa20c470486db0db21b8c13a86bb0d0e187418584210d8a16ac4aa850f1a0a3b3c0368f9e861725143a289c50bc60fcc3bd898301be0ebc07583fd02762644185811e86c701cc1e983c70802143c36283630b5208dc52e43d3846e29821b1c0730bc63f5435b83630d2a092c2c889c50986100428785d708463d0421f89af00da1d6413a82991c1107c61bc80ff06d208bc11981f1083e0f4c818441f81fe08bc11981f100e6106420d841f0cbe16346338cf70db619f42ea4cf78b6a16dc2cc859b0986283a633cdf906d2102c82f430b87e616fc1858e5c9817107432f4419883204ba1bcc37917f30efc039460f82aa36421bcc60f06f238045fc8df520ca26547074bf981fe306c1e9c07307e6024c20f83d31db50de6307837896db03e47ee4a3b86e6169c06f83af1bda1a221bcce0f00e60de42f2900886f3381c5b68df51c26144c1bc859f14752db6703807301fe08bc68f8233047e067c0b481f102da106c049841f0a9a197c76d858d05963e1c6de86b50dea28442e385131b422eca508c59f0b42284251dc40f0b02171407986f10dda08ca2c0c59f081e0dec2c085c4883701cc07f8d1f1a6a005c04b82d508363b6a502c4990441271612680f9045d26462f1895506a6044c72e4697849614e42ec460f8d2e183c4e289911a5a272a4e2ce0d0c1e1a5c6ff899520c5255e2f183f31bb6175a4aac24b045a07cc2ee477b86ea3eba34bc6970c1d1d6603980f906a6) (q (ReplayFast.packedGroup 6 0x19f4348833513de3cc451084c31446140c27d80fb1b4228541658f5a89f727bc28184fb00ee3d2227dc9ef090b140c5e0433586e60e6c13a827b1442121427d850900e503ee2d685a90b1a25cc60380fb066910e62c685a90b5a39143124335866a10e2312c5a90c4a1b6c33e8b7101a238f459146258b5a16a467f8b50879313fc0d484f6862f16ec2dc830f1b160c5a169c50b10f907162848976837f030c6154063863e027c17883c901ee189c31286690c160b4c0028062837706ec66d81bf198506ee0e281bb1981129e0f684a68c0713f46d743d580520e0a102c3d5021107660ec8204830f061c01386028ddf0c7437743df89fe075a175c2eb05ca0fac1ef4e75894a12b42c849cd894627322f8c5d70b1613c20f3c32103ce17c2249c1e509253956052831f1b090aa61d682a88c6702946c2433983ee0ce42a5460d804e0e0e0528050840b06dc102405b80b60e0a249c4930c1a000400386329c9b141410781d09c8f08e445b4dc38bc2370a71fc3f9061d38e675c8ba09b53108c6d4460d83ca18323a9c105045d04c6119813104590f2e1ba8753079538de27c89a70a5e15ca719c5bb0629389e1a18444856b0efc15a4e1d87e6367a707c0a91b2138362f0835d0a0615c266cc2cd19b20f2a705c50b1a2138160c984b49c070e341f24107820e069411641078042041c1174dff83523abc6fdc1d5015e01ea6fbc88b0686217244bc4bf112d266e4cd85d6830f05840c34df189ae083c36f4309861200da6f2c4311b5114e629c85729bb72ca425f8b3090e30dac2bd480190e220044464d4b8a22352c7284dd9833e3dfa6e5c1fb1005371e3de8ef480ff00d403f44878a12121a6e1c5ab0866176a6e0c5011f110cd619d83351b5d2f260998fdc83bb00f401f80431791028605280a11949027612a81dd013936e626189229b6f100c7474d298b320ffc69440ab846e0182018c031015536961bd8e3e9b47144c26e49c988da2722283c507091936862958dae8c7f16b42e0863f0041026e04d80509b2f151c2a5833b0bb533ce2698ec899ab161c1d8462b8c5633342488cd48c5712542498cf28a9f1534315854e8ccf0ca4333472d8e5a158a152c1f90a9909861308323054936460b181b70c712b1656280df13e535fe48c8823029e2372546c407108b21140a7814910352116422814711a925f64be8a8d10a6051c472497d92fa24840a2888c92fb053c0a4882a92f309c41f183df0912098c817497788ca3c224bac03f0082089a4b9c2db1b6d25be1f3841d07bd039e06080e68dd3165c374482f92fe250c25d882f12f212fc260897712fa14042468275052625bc1a5c34b19f920be6bf8977098620bc4be4971848a0872417c959128625cc4b783c1105e25d40a78cfd0dc618741de89711303037c07549738b3633f436d8fd912e20efc4ba882f029e3ee44b983fd1cca26026bfc943097611942448275052625bc67e86db0cfa0e7c1b883730b2216b44b84d5f86e63c341ce4d57818e0ee24b9c95904722294417814f1a8a1b8c353844307fa100c2038973025e25c2138c58f07be0f8c138902e9aab16ac2eb8429066a0b8a6a8c55d1c9a11f26a5c2ef0ab9341e054831f1aa9200e35a8d0686030c0440148838852220a681cd031a89351e0d781a300e530ae08b810898330c8c13082a28fff13ec26a8dd88fe714ec3f447f18a5a15ca3f7c6a707fa110a3f6cc6708891fa602580491ddd1f9e2368cf68fbb163407f8dc30cbd1f360c0849c8f671dd4122875e817f02fc1ce477d8dc63cca3b1c08f011a138c2a5475189323be2399c5ab0096011c1c687e68e1f1c3c3e687630fe21ccc3f487510fde13042cb85b30efa1b6468087b30b563a743f947b38fe21d443f787330fd213042cb85b30db2340438787cd0096011c1de87b30fda0ee41fe8f230fe610a43ee47ed8e1e1f343f887330fd2165c1c687dd9af61f723a8c4d7009201143a8819c8fcf10a41dc4751841e1ffc3a847338e1e1f342d687f10096012402284cf0966054473c850f1d3e1f9c1fe8c190fde130c2db86e1033a17d4727472d9be216ca387c72d0ec6037c387472d8ec6012439684bb00961ccc3f484b30a1e1fc42cc85b50db234043f6473387560f0c3f885990b6a1b6434386db0cfa1cb4615804b008e011425f84c1092612543f387ef18da0ec41d98f010e660dc41bd83fd09d235423f6cd4b00921cb425d804b0966143c1d583c30fe216642da86db0d761b646158e79096a1f9c2c7846d09861fb43f783691832351c16583fd06f635463ee83e907b9352e2d487f31e8e1df26a3c0490976012c259850f1a021fc473c84b50fce115c261864d0fde086c73d85c70fe51cb63f885990b621b8c30e83ab0e1e0f0c3be80eb028a03443964d3f89aa311269ec0271c52355a69ac0a5014e03ba696c327082d30ae1d583c30092011c387808b010603443be815b0e5a05146154d0d9bca0142683cecf033e0742682c3a50b211cce3e6873304ea0a4c69087b29a071e1c36d4cf789fe371a633c275067e0b2260cc04b0092132c2598e7b0a1e21fc3f94bfb85262fea4e4c4f91391274626689d08d2f178434b474b80ee1d2a32bc3f50cad044628381108d8714247db43138bc2376a188c3130b7a0c42333c4990d86199a5e0c6a500e5299e2f183e714cd) (ReplayFast.packedGroup 6 0x1dc406f8a051d751bee19a85110f16165c26085b30dc61a9c36d867d07fa1c1c39f877507fe1de42308387180e1db471381470aa703443914461887a0f0a19ac597098216cc36d867d025e1e5c23083350ee9118624786fb0b2e13042d986e10bea1b6c33e84610e1e1aac1e0877088c3154c046808f0a960ff45b883ff0eda1de460383870ee2348413a8f3b1a55117e22f84608df7165c26085b30db219141fe812f0f2e1bec0258047008a1c1c3f385e30d8a17743ba823f0eb6037c69d8c7904422f2c636821903320b1414f8c5b18ea311c0548d3c8fcf165c26085b30dc217d436d867d07fa1c3c5b8876d0e7e1dd41ff877907860e1c0728c0705963cd43c5473f825e1e5c19ac733077a1de471e8770825f005400683351e4a1c3c39f8775077a1f9c1fe84030ef204bc06a47e78fd20cd239fc70f080e1e4c743887f0e46143c289851904761e2c3c287e70e7d3c9679283bf0ee93c961e087710f2616547874ed7805218ca67ac275052634843b847e98f2616542da86d91a023c8c2e2850f0fd21e12653c459097a11f219ac78f066a329c3c98595077e1dd43c985b50db619f41e0877107e617945a88e490eda3d943c04ca78f1e1e4c3878595066a33d47438ca70ee93a1e6a680d10ee133d61ae876d067e165467a87710b6a349c36d83fd080e1dd474f82c5057e054474387850f0212fc7cd4cf58b2a349c20383bd0ee90cd63c78723066a1dd43c983bf0e1e33d419f83bd0e0e1dc40a38f7099eb1e4c2ca8ca7809601141de85b50ee21b6c33e83a304ea3b5a19ac78f194e0d9c02580450f260f0476b83350ee1329e391870f080e1e4c6bc81470e0d32065ff81b104650cae2888f250ab90c96190832b064a33d260fc40f121d04366538c1f021a32026b5c2cd1f45284e2cc8a128653010c1948d6a9e930dec52b4c6f8b222ffe1ca839300410bce179809f17fe0bd46374d918a1618a266cc45d0a2233620dbc5b30db61aec6f981b709b91ba62cb85111efa37243748df30dc236442fa80a90ab90c3618680369e7f049c6834f37804e0c6a793cfbb17293c9617784da9e3f34ac8128c069b933ccc6e48ffe9e370e1c1ca80d49d8b2edc5de84bd175d173676285cc9b070c8c6c18c18862b17941f883610af60c540578d888fe317843f844d18a12134424686c31b293c5613d8f771429362618a8d89061d3c4e0d3816e9e23167420185c89e1b13340e04e8b841e406c74580b103ad32a66d681ce994b32a46528557197d32a62ad8555195137f61b0857a8bd317a46fe4d8f840e363a444cf09150e246c0a28888933b267411d890e9427166c2ca8a1289ef167427b4dd19a223742745c5011f1d0aa619382a89d13167c7c9406d88f201b20e0c1c10c950c8e1918e8a851f142c14740b3808a02ca741c31d1ac92c8e2858e8292ef178459144a78b5a25da19cc4ab0671028e05c84a68143028c050409b804a026a180c32d06011d8e74487629bcb135c80a45438bc6150a072c3e901c904ae089812a9b4316ac6f2430989f23682058c0b106110c4e1f98312879f0c841e741f18b3e07c2168d00b05a1070673d81c09e170f9c7d3498587d6261221ac5e1204108162178f9082670f6421a41198266030c08c82049e133c240a3814f11bd3c267aa884c9b8f09ec6e34f079e223522782c5970b693bee12b8f129df33c6c2db4ef783fa14742af456383f60cfc2b14e0b88b23d9425e8f3714291bde20386f69ba3382c03945e99ba22912230c45908c217a277ac0df13dd21c628084d110e135e66bc8cfe9ddf3f6436d416b82d60672585c4d5161537ce6f985b29dbb0cec2a6428f851e25823bec6830ef93b2e13d8d029d8f07d467c822c9d8b3b145d9851f17713b162898519176117365db8bbd0a222eea27bc45d0a3e127227ac2db0b7616e427b84f50b1e17341ee4eb986ce0f0a363c6c70ab936d60d8816e83eb07d40c741bd859a06f426d4d1189fa3442632c429071a301a077c03f007a03ba5edc3730b3240322bcc579059115a62b485670b7d258626a848c8a8716a421185430bad141e14785068ce308ec11c8960813f0bcc632402d813e00946da867080570094015802d17b50046008801b01a93ad606780cb0edd3aa62898ece816702cc72d45db8b52176a740c383063a3a02751c27b1f5136be0628f4a9b17184c4c8822c9aef0db42454d5181860422684c0351ef104ae061812b0211336e01a807a998717946024cc18a5a16ac2f085d8985713e427f8214983b0db42444c1389fe06a40ea4b71868615725a8c5030bca34221f7c5e507dd2d062828f48964714b42ec45398bc2082c29c4b0b9f6e36542464a1584f611f2263c465098e40e24d1c4fd0a560d744d185bb0631281e106819c93df16dc4bcc0eb0c3a1b8a4bbc46f056612ba43ec20f10c714143734799856239da334c50b03ad06ee0dd8c1f182606dc60e462986b6057221ac1330869189e25e84591aa1016e0f0805a89171424245462586f61e6207dc0d101f510e6764897881f7164c31485a90b5a10e407d86250b1a39142d685931fb235ec5a046258b262bf431386251615189e2c68e448c4b351436c868703e2218a07dc0d101f610e46bb86db0b5a281c7ec89f689f706a44e4433584ea340a07dc0d1097616b450384390b1627dc1b98d450db6))) (q (ReplayFast.packedGroup 6 0x76e62182c51889016600a808d0106012c0238117187e309c01380591b0a076c0f081e518b2315c6368569099513660c084678b2e25e42da4181802a034400b87fd030204bc38c814f0e1e0efc3ec846701be1daa233c7c7025e060438c814f0e1e0efc3ec83730b4601240238467067e0b141b388070d561a0433d85f50d0e0ec426c84990922315226cc2570ac1119e3e3812f03021c640a7870f077e1f641b985a3002a0fcc09d84670cf6340434383af07fa3c6472e88070bc6203420785191c421f8c11f8e9288cf0efc35587d88303060438783bf0e321f1c3ec876b01be119a0c0c015011610f41e187c703021114350867d1c7a1f8c209c73301fe306a0c0c08b010610f40ad812f0096012402283ab0302325c5e68c83004e0e0c74085ff001218bc11b81748303022c041843d02b604bc025804503022f4c6448027070617fc31783c9846e3b920c0c7030116020c21e815b008a0c7424c8497092a1dac0c083c90826323c5ea80270c65104e18e87030756022c041843d02b60054022803b0332135426b87f7100e3c541a387a90c2219a474c8bce87931dac38c808b0106056c00a8017025e023c04680470032090c06d8c2f187230dc12786d50da2066426b87331d3e3744616854b1d320b8c1e4401588260ef400a800d01a9104e00a800d01aa005c097841304721cc2209c12f0aa604bc1e0870f0b2e16d4371861d0e421bec395870502a3037c0a780ea802f01240258617099e12cc287812f011a022c023804502a2005c38c87030fb220143f9880d0e9a1dac12780df048a3d1c6318bc71896317c37986f90c921a2c3298d3b03e2161c3f183af082617ac7498259028a1cea00bc617099e005c26c8049009612cc047808d0fee39dc2d48f6f0a99005e0a887110e2e054430b84cf025e0f043ec873f0aa61f1c37884d90092012c259850f025e0234022801707e6169c3b581b31e8e20340ce81cb1b3d169e1f983730e321bc434484d9025e1dac2d38f4701be20341d78d9f07fa08cc036865f01e6142c3f18d6b0f511c5e0a8804b0c2e133c022867d0e2e1c3c1e087d90f8e0dcc7b287a906b60b2413a839e8e2f054421e87118c2e04bc11c83c301a21cea0a8c0490096185c26784b30a1e04bc2d68151077e1c6473c846d1d3e1c3c3fb880507fa350c35086bb1d9e067c36a822c8c2f133c30b812f00960124259850f0e2239ec38b81511d3e0ff443f871b077a0efc3e4870f029e0fdc22147178092012c259850f0fb61ecc10e47118092012c097873d0b5212d422b8e790e2e1c443e783bf1d3e1c3c1fe814f1f72166c3b2473d8092012c259850f011e02342a785ad0ebe25c43ed47178092012c259850f025e16a425a873d0e2e1f5c1df8e9f0e1e0ff40a78fb90b361da239ec4c30b6e1b6c37086ad0bea1d8230bc0490096133c259850f0e7a39ec2d48e790eaa185a3b0c04b008a130c23e8c670ab91d5611f812f19fe1b9432986e10bea1b6c33e8049008a1d540ce81fb04b2053c38786ab07821f0c79687b68eab012402287548c2f012402585a91cf21fcc73d84b30a1e33fc37085f5008a185c3aac7170e2239fc7964617825e33fc37186a70116020c02580450c2e0f04387815b029e1d543f6804b008e0ea461883ad19651d56097814f1af1185e67f86d90d0e1b6c33e85990756012c02283c31d7a0ff4223841d059209d43aa87b70f7e185c3e1475586e63ab41d780df0ec11cf6024804b099e12cc287812f19fe1b6468086db0cfa1cfc39e8e8912e21c3c1e086ab0eb91cf60978cff0dc61a9c1d5871b1a9a1f241e0870f029e1d543f28e4504721cf23b6c1451de91d6e2cb85111be51cfe2c7858d009601245b74723841e01240228ffa8cd301dc3344721825e08e439046fb847204ba30bc4c31c11154e11c873a8997072410a446781d63f6430b4335867e1cb2185c9c1045904be0978797066a1e3c26587850aa61dd423385a306161c3c1e087930ee215b677785b0861704bc3cb83350f1e132c3c2830b0f25132e2658e7a86170cd43c7804b008a135c37d87810ada0c2c164456d8df61e0419a878f09ae154c3ba8cff0db619f4233812f0f2e17840248045067e0d743b68f650ee234a43bc819d07d215b237dc3350f1e135c2a9877519fe1b6c33e850119ea1232233c3350f1e04bc3cb84bb1cf61e14233870f0df61e4c25f87810e0f1404149896088cf0cd43c7812f0f2e12ec73d87850aa61dd42f0808d0116012c0228015002e0d9c1648793097e1e0478089af1b821fac67a876d0b1e115c23384e90a1e083c340878b03661ad426d82cd0ef23c2c20e83dc8df710f41e18553866a1e3c0978797077a1e4c3b885530d061b8c2da85b70b2e12ec73d87848bbb14044b04553825e1e5c3998e3d0ef11186288855c866b04bc3cb8793066a1dd42d586fb0982154a19ac3ab066a166467f86d90dc61a1c35384610e1e0f04383877106e60ebc06f875a88c30cd423045538bba1e12230c70708c235242a946fb825e1e5c3998779077a16dc3b887fb0db50cd63c983350f0a133c19a8785025e1e5c2d485dd07fa012c0248045096612d42878e9f0eea166473f8df28bbb012c02484bb098639dc3c0433587fa04bc3cb8597098216cc36c86450d0e0cd428786fb0e1e178c36285dd0eea08fc3ad83c10e0e) (q (ReplayFast.packedGroup 6 0x17fc04d8005197632d46068c19022e32f463d8305024a02f401d40058756012c1c18005004e322400cc31d054500261d5812f0e1e053c045808302b6001c00c80490012000c0b08e8119150126003870f0116020c0ad812f029e003400c804919160c7402c8c87092a0b046474059877a0eac0c080170c6e0d2c3dd4049800e0f240974019825e012c00c400d825e1c3c0a7808b0106056c003804b008a00345e98cbb07aa17fc317801987923222006c12f030201140258275059212ec2db86e30c3a1c3c0a780f1002a0094014825d025e0604022804b04ea0b2425d85b70dc61a9c387814f07563a04222400780020054097808b0106012c0248045000e1c3c0ad814f192e2f340068c9b00323254014825d1d020eac012c0d107850066045808302b601240228bcd0096325c0c082c10752327c1e183ab1906009c30682291d0217fc25f80090c5e05e2006c08b0106056c024804b192e1c3c0c0833f057e325400685fd0cb600642cb871480333b0c1548d78801b022c041815b00920afc64a8045179a0054047808d013636c46048c93023a15bc1b783010e960852003c0010302005c045804b00920efc00382c5016e111c1b3800d01d2325c0308c9c801b012c024804517c22fa45f383ad0fa213043eb40078002001c00a83f307820efc21e8181002e04bc0258049008a009409d813f01d22f8400683fd075a3c643e887af0fae1df402c400d808a0124000802501d20f045ec8be5025e052c09d8007002a0fcc21e8181011e020c00c8be7089216fc0068be300ba0bb417282e309fe0f6472b405d8092011400b801507e62f9c22485bf17c61d8c5f5804b17c210f41a486750cee35a432c85f30d3a01743cf86ef06062f7a02ec049009601145f0812f0302165c24885b517d21b6c16081990d762f7c5ee825d005e0a0412a81df0ab207646de8e970a510036024804b008a2f8400683490cea19cc6b4866504c23064191859701be35ec3ae405183fa011e260875a801b020c02480450032003417682ef05e22f7c6f38bbe804b0004003801507e610f40c08017025e0124028806100c6009464d8c9d014a11242df8c83004e0c6c1c182ed0bfa181432d8651069a017464c8c1901ba011a02ec08f011a020c02480190ec60b946508c2b0ab2324a023c05d04c236142cb84c103fa14746f94025887a042c04780490032112c66b8113023631fc60b8125017a009404d831b0bfa0bb41788621008e334a031c049008a2f342258be680c3000400383c1077e10f40c08017024e0eb43e887af0b2e16d436d867d00b338f420a869b1ad235941518377073d014621e810b011e012c02480450032333c5f08c9708963344089811b024e31f460a80bd004a026c031831b0bfa33341768621008f0b8c01dc3c501ed001e0258049008a001c01d831d063e2f8466880e90896325a01dc04b009201145f28ccf01d20c9c64d844b19ad001e045804b009202dc223800701d2325c1938c9c800f012c024804517ce0c9c5f04001825e012c02480470002313c02c814f0e1e001c193831d18a6111c62840078092011c0228001178a04bc02c814b029e1c3c61d802700a2181432885ff0c5e17f432d813f030200ec2cb85b50dc217d436d867d00c231441a684c118aa3bdc0cc8d851892001c0ff817480c30f040258049008e313c16282bf06ce315462684c11aca1aac3e140598302119c01dc059002e0124023804500022f140258c4f025e06040a7814b027e1c3c1df83c10fa21eec61d8cff0b320dcc01387670db235ec02886450d0e17f411083af0d3209146964001825e060400b8001007601840a7870f077e0f043e887bb19fe16641b986d90d0e3aec19383ae80c3000402cc979002e060467e8766807700040c0808b0106012c023803b00b2056c6198c2902c225e467f8cfd0c6d0166000803b002e06041df87d112f233fa01dc12f0302005c0a7870f077e0f043e88d4d0f7500060c085970b6a1b8c30e80ed025e13640a7870f07820efc09f814b027606040258047000205f401d8027187e011c24a831d03b500ee38783bf030204bc00a810b008e01442ff86050c1218bc3288061015600ec02c8183064e0a843a887db0f96107453382c518ed060e02580471c4630fa02cc70f077e060409785970b6a1b842fa80830096011c00681b500fa0bb41ad805918d60c8481d834e82fb165c2da86d90d0e35ec3d782a1081a0eca030c1810096011c25f8495187e05840bc405989320c9c150903b0ea21f6c3e587d706ce299a01dc04b008e2ff424a831d18060b146004001830204bc2cb85b50dc217d400a810b0096011c000803b00a217fc30286090c5e194402c806117fa126424a8c031dca0b1481d834d1801018602885ff0c1202aa02cc181025e165c2da86e10bea0054085804b008e30fc5fb8499092a01840ed903b069900ee0238027004a2fda000c0150e1e0fcc1e08181025e165c2da86e10bea1b6c33e86ad00b2125c24a817d0002009c0148481007608dc77b83a30e8a1c8c3e1403b808e00ec3088d3f1a421eda0bec70f078200541f98059092a12641df8181025e165c2da86d90d0e01442fe85ff0c0a358434c862f0ca205f46c280070dfa1bfc5fa818306e625c420b83ae82fb060409785970b6a1b842fa804702fa08dc77b8175069a) (ReplayFast.packedGroup 6 0x14c61d985308ad304e451a84bb0b6a1b6c36c86bb1a0215a42fdc5010bab0c047db85998186347a2b4c43b097e377c3218a90887710ec458823711b910ee11c860c82a7278411c88c68273166415481390b320fcc2f28367097627441df815316da093c74985d50ad210ea0a9c3f30bca0d9c25d8e5d0692054c2b4824f0ba9166603981388b2b0ab400b41399ede04e21d9c239076514c6472823b12d9147611c8237114222b445482450bf504e628e8e650c9604e42988de5097616a434b85fd012e15d40c885688a3b1c142ca8b5107820efc28e8709046e3adc2cc88a68e13236c46888d31d9623522cac70509760ca6194851d91ca0ece11b88b886530ca411b88a1115a091422785fb080622a438488aa8653165424787251176236440a8cfd0db21b8c343861d0d4e1c2c46983bd11aa17ec203851d01be091c12484411a620ecc69a837d06511c2e83688d70e12353446a47098b5a0ac41c68e2f020a27041168e910f551c16382823b0472258c4b68b51078220bc1df895b1d962572382c23b0ce208e44a0896d105a33f40a386e30d4e35243e983fd080e257c4ae838d0b5a0ac41dc80c71c5d0e261c482c88b33340c45445378b5a1e62233c50105ff033c17f44258b32166c50540378a0a083c776842503ae178401b44258a0a3a2a1b0c5e50976168c1b084670a6e0d2421283568e07142c6c345df843a3a3c2ef82451ea6288237fc03901a91bf61228ed4830712ec0c146fb83ae34242bd46f993be08dc4a644b1865e12c2377cf7303391b763a780d48d47025c10988708d3b108422a469b885236aa33ac2930ce91a6628489608cef14240eb4675897619ce244866588d211ac29f40b1818608ba01bc0b1006d07a60d981e91de10d964af823b11ad00de01b80af12a505266bf81450292221a1aac36506aa025a32ccd370e9d0c562d185030cb20c522b1c6430ac5197e70686570cb3143c7354651847223ea321c239046e22ba31fc239104118de5418239122d18be54b82391255189e11c89068c4308e447c461784722422306c23b12c9079625d850503ca15ea304ccdb03ad181e7938b6a8c0b07642c84437810a022421b45ff870e16422fec35906d6025a2fcc7870de117c613a8d208bd700d40eb45df950636dc53b45d59d2a3ef229fc0d30a7d169e2c784a50771168e2f285031a9d15ce2ca84031a4d15be2de85bb0ae515a629982af0965158e46d823b12c515861ae85748abb08e4544455384722a4a29fc0cd004114f611c8a8e8a530154503451d880e21fa27ac34d1f69136636c8d010db61aec7548ddd1a81134606180d489970b6418b44ab828e389a24cce0f0ab9125e79e87bc890303fc749805d08eb04e460d44678a0637f2224c3f11a2d105e29e853f012d013e013804e809714b427c8cc112ee36642c5804b045d10561668e2c8827365c2ec43d99e7e03aa0ffc385064504360ff810c87af02240498156879310c404b43c586620c421d6c5631d190e7e2a585de871312ac0ce42a99cca10941544001800232021c1c0011da50dde0008c6e86db00046c7435f800213421abc0011b250d4e0008c1c869f00046bb434d800236ba1a4c0011cd90cbe000876e864700043bb432180023ad2189c0010c85041e0008106860f00041b6430580023c72181c0010c7d0c060008b0a85ff00044bd42ed80022692154c001065d0a8e0008352850300041af426f80023f4a130c0011b2909560008e5a845300046f542098002378a0f2c001041107860008dd683bf000418940978002025a0edc00106ad0086000802083b300041c441838a0a07020c0c3f31d62330c036417d80020fcc2f0841d0fba08144ab417988e615f20adc41d011504ce1ff8d78825f06a427a41278b3236fa092cd171a2201b208dc41d12de17541f040f7833e07ec0e940dd8986023205ec52d0a06178404d82ff0ae102de285807703a902ae2fa8dcb0abd026e00084f90a5a17842b880490be213c4303858b12ed023e00085a90bc6398c2a18ebd0a1e07e479d8e6c811b3e6c794408b800203fc32f80cf1901020e13d862680c7000423a4061883a378202ec0cf007501661f586d6809704cc278404989f21fc2022c1a507f201dc022826504de0f5a022c001018a008201dc0011db2197c0d28bfe802f00040678954802b17947c2400d87fa3aaa004c0db025217e2002c31f1e6d00060008015000a03443844005800200143858181002e1c4c2cb8f0e800f144481d4005802a00041de87090302005c38985970b6a1b6c33e808b1c7a104c38640018302005400b808d011600141df83c107e6002436d867d000204ec00687af1c7a1f2c74980ff049e08cc08f841d1b3e0c1c1f04001802e06040978005077e002437286530db619f41e0800700020054047808d011600343d78e3d0ebe1f2c10f823704b23a4c3a481fb049e3a6c3918eaf083a1f742a585d6801b060400080050782037c6a6875c801316d467f85970fa100160978181002e1c3c0a78005067e00241de84450d460fdc36e8f050f7500260128014800b0054012800d025e1c3c0a7808b0106056c0038181002a005c0258045077a00145e98bd105822f5424a87bb0ece166c8098fb9205a1f7a002c3ab001a04bc387814f0116020c0ad8001002a042c047804b001218b4317865b0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x1be426180fb0782166c2da8d0f0db619f42ad84c3046e1aac4c4436386c6130c2cd80fb07820efc2da86db0cfa0b962ae82e4872b062c1ca40fb81f601a42178a2308c620f417584bb00e603444f28183019e0c841fb86371a86283c1fe83ff00ba286a231c0691ce110be26180fb0982289c1b18069097603440678183064218dc1fdcd4d14110d8e26188c50472277a07dc0fb07f633f436d86e30cfa1a9c23184bf00d210bc1b1853d125e01cc068854d1bb6350c1fe8e3d00ba2dfa29ec2391535118e03483fb01f60d8c67e86e30d4e187436d867d08c601cc068854488c7154c1ac43fb8982130c07d888f19fa2e3423180690dc61a9c30e86db0cfa0fec1ac8073151e034431a446381f633f436d867d00d2130c26083fb06b20b440688b731c7a2c921fdc4c1098614f20a8c18d13b63b747e540fb82a2166c03484bb07f6034403980cf064216d436d86e30cfa187435380fb0c6e118c321886b0d5621e2321c14f088603ac1fe80df00ba2c1471e8b468c6f0ac42d685c109e915164498a93165218d471e82d116ed03ee07d907f163d0fee0a8859b098601cc06885b50db61b8c33e861d0d4e0fec2a2855b0c6a219435588748c6b053c22180eb07fa037c02e8aff0c2f38f45a1454596321aac5a643fb82a212ec15885ad0b82033c19084f482a301a40a8859b0a8a0fec2f6c5b50db619f4231823907c21aac486446394c21aac53743fb8b36130c231829d0b6a1b6c36c867d0d0e17b447c882107f6241a2f6c4c30abb08e42adca5b0d5629a22a2c1590b360eac158846306fa16d436d86e30cfa1874353855b104e238447f8927029e15141a5455b847229844278a930746051c2a2c27d08f609e422280f11d023222231c59b098618dc2da86db0dc61b9433e861d0d4e194c23188f910421cbc46d814f088a0d042ad82590482090c0788ed70745118e26184bb0472296c4248ef3088a03c476883a282a301a41de815108c633f20a8c59b098618dc2da86e30c3a151441088db02a2241a2a2c59b098616d4371861d047221245348ef31301118e37186a70db234041c580cd01a60cbc1b585910b520df42318545109e2aa47e888e08a8b08e46b9893c88c729bc11c890c86fb157448e42278c8a037c69d822702c2078c0c286350bda118c1be864c8a6f150c20e86b6857f144c4b84287898e119429b818b09e9046e2a1811a84df12ec1a98287057e09bc2a283968c1b1b0c0658261069d18265d684bf1769181e5d28b9f175a177e28f89708a8b10742a185e31cc615141a44551865e17fa2a6ca93097e2a6a248cb57097e2d7a217c89711250fee06f8eba87c308e447f435986b213046dc4395834a05ba1b5c1d303b10d8e5c884bf172d0d862148d571b390d6649784bf124d0afe25d82bf203d0bae51584bf14610b9647c86ab120d0a466d38dcd0d890a3e11c88c4846308e446541f38c2e29aa0e9c1a50ff1060e4ff84c313f10406198854c80d301a40688101030601a425d81d30bc239f411a41d3897604040348183041e393411a835d0cae15d44d68612837f16441de85ae830712ec03481bf051a04041ae83f5074a03347268505063201d410785750a1e195c1658e8d03060ef4509887d17f606944e68021033a16d44c2804d0db61b6437186bb1a02187435381d312fa03c4400882b10a6291444641d390fe177c400836901e22d147848fe3169d06fe03480d1020206fc10780690a0a12ec72680d3019a075c0d280211b5a0ab414282c8837f04041b5820f00d2141406981d701a201ea058c35d05a6083c6f881d30aea26b42f0861280d3040425d823103e601a4282820f00e239342bd857503ae178430980930da202c40df822e846307cc08084bb041e393467c82c70339084671e86ab169507ce08080690a0a1a940678e4d034a07a619084f5078507967a98606838308bc11680f91a8e025a058c03b01fe0cec36a86130461016e02d8ece80e301c45a0406981620224043810106d602140f285e1097608442ba855110c60154034819d00220f0c25184f480d301a45a040b183d2070404980950202141425d843506b2093c1078df1135a16ec1878291016203520e0c4bb020214140f981c10bc237c411ac20f0a0a08d47264037838a0a3c01b41f38202083c25d81e906ba15d46f885bb0a0a393430981f303ae025c03a80d51792030c00e80c505d6273418782c3033908d667c86ee83d3040410785050c1104e60828bc907c1040608083630c860402081c42f01c904060f484bb0272140421a81030dce0d5c18085e106ce36047db81b30201040e09c85011782040a0bec2b70771040612681010469040e25d81e90bc204e428084350a0e0c0429c801d05ca39241fd86a3072a10bc08183e4827304e4306870503d20efc1b3836100da387c0be85690b6a1b6c36c8d390d761a1c3848237105e253441a89bb132e1dec24847099092296c53489df14922a4421f849181be117416683b10922136a1b0c5e10976140c6c083608e0b01cc3064697849a370a2b4c597084907a60f485690c9714045e041e983d215a40368e1a83d315a409c806d1a8a1b6c36c86bb1a0207a411b89bb1bbe26e20f4c06d1a8a1b6468086db0d762a3c6ef8a9081fb08b41178e9303d238c407e89c68c8719d4306c139087612fc2b145698ad2) (q (ReplayFast.packedGroup 6 0x2a1c46f8aa5109a29b4093c4071e0d023e069836b019a0cbc2c885a900b616dc36c8d01038a003c11c808f024a245c46289071ae618ba092c0d306d6033419785910b2638241ca853f0b6e133c13a845b0b2216a436d86bb055a09cc16584e1033e03ee098830a811f232448589391ae6246a007c00f00b604945a883c11e6203ec036859907f6023c7f68a5b0ada29a2047c237131220d44a6899719fa166c06f82bf024e0dcc36c89bf0d961a1c04740fb824a3cc40078563001e04945a8838b03e20f0402d82611fda16c470484d904ea14c400885a90bc6109408a8d1f0546030c08480d500c2299c01984cf01f6345419c819c84c308dc11c88a91142185c4534125801e016c1e0853700da04947f685b10db619f42ad84c908ca12244d7827501963c5c1308a61031615f41ac4125801e0f0429b805b046e18942648465091226bc13a80cb0b6e1b6c130867d03160e8c2be8945024a263a312c06d131225344cb86179dde33f22ccc05b0c2e3fb45488a5f14da16642d84617846e25444cc89bb131a33f42ccc4c908ca1b6c244867d0be114de02d81f108f2158c264846500221224248c5990dfd11e617284091fda371c217c95b081b08ec469440988f208dc11c88a91d6e26d445342e585ca234411d895885cb08dc11c88a483e307c44b3823b11bd07c611b82391165003e02d83c105ca07c42d485e30a8604542128097041a01bc007832107e6078403585910a6e047c0e7837101e608ac75e83fd0b6e1b6c36c867d0d221a1c1ce83cd15f610244308d2f13e9003e17281f10782178c2d481150a86109404b806f05ca133c00742e58a0a13341078b511d62179437d41f18782071424781f106420e5400b825b05ca0c8e28580770c510b96240805b142616cc36d867d05ca0c8c20682111abe185a206cab310ca2cb457f89f908162c32191c481142616cc36d867d0646136421786ab0c4a2c4a191ca130b661b8c30e86d90d0e191436d86bb0d2219f4108886f14062c2458b8a651576037c77a8da506f60b3407683b10296094c20683691b66199c11042e58db619f402d832305ca08446af8dc715810b9659c8b030c4a2c420f8c05b142616cc36d86bb0cfa0b94248850b07e20d6c0f88e0908b609d46c8830f00ea0b2c06a84e101863e7a0f8c05b142616cc35c81f10aba11d2248c05b0b6612443518e0904de09ec368449189221ae2351c4d90d4608e453280dd14a51a8e4798dc71205124602d85b30d461b5411c8a4d1b8e124236ac05b11da371c47e43ef8a0a0fba0f8c6d90d0e07c411c8aa514da189453d46d1949e08e447746b9926a08e455046a3924a08e45484629850618a2037c50b00de3b9a1b0c3eb06c1190e2d680d5069a030c0608c1b179235f231bcd17077e179a302c07500723d622aec50b00ea00e40eb8319066b07ec19a447581aa00740618f6b08ea041a191cba916aa18945ba41f192722094464890b03e2244a0e9c2730b1a12d2062c4f503a60c8a007c5a9038a178c2a18425022a076c04b820d00aa067400780d5007200d416480bb0672112c2eb400f818a003c2ae45ed82623eaa2edc2dd01c915f62d480cb064214dc2c884b5055a0e5a2aece750591154e133854d80720a6a29ec5a90a79089e01782268a7b0cbc30244c788de15f224cc499128912ae06985ff1ed60cba24cc9d72056280a047c6b9011d124e2cd85b10dc217d436d86bb1a16116c28990750932368a248ca5f09b22992231c0df19aa34ea1b0c5a905620e341b04425849a2f242ed43f79e92295207dc35b099e0b246ae8311099e0b2402985430b5201a42c78f41065e030c4b74069899e3814164405b80b601a425d867501f60fdc06780cb0c1a0d4c039896904ea39bc78b43f781f6016c33a806908c60e2c2cd869904ea0d8e78b826f91fe08e453040fb80b612ec33a84c101f6033c065860d06a609d41378073077e10942da86db0cfa0e8c143d07314b909be25d805b01f6032c067835304ea183433a828700e609bc50985b50db619f41d18359046e04944a243598db2340452f8a5514ca3504312823f1d26295a092c237131a0afc4c940fb8982016c25d85070cea03ec21d869904ea054c2cd8125077e07cc67f86db0cfa34843288a5c85d708e44114125898216d436d86e30cfa1a9c1d18b1b10ce2ad425588fa81f700440e284c70b32035202dc06900b60d8c07d854d04720d641e08ddb07e639bc2da86db0cfa0bac1df85e309220fec0928f651a390bae034805b06c603ec2a6823906b20f046ed823705d639bc30384bf138612046bd8b7e80b703ec1fb83c100d20d8c1df848f1cde0fec03685b50db61b64371867d0d761914343861d085e1aac4ff886b166a037c07580ed14c2037c129814b027e34ec1108587075e0ec4193849300b510be73785b50db619f45828d7b073a2d1c1b880ff12de12021fdcb291a9a2d5a1fbc0fb00d20d8c73783c1077e17b21b1c0fb0982130c1b18a270b360f0459285b50db619f41df86ab16a50d8e26180fb00d20fdc1e083bf06c60fec0c1436389860d8c07d859b0b6a1b6c371867d0c3a156c21786ab164e219415f80df165a03ac07685a90bc6150c08a89c50276013404b81db00d6083405d442f8b3616d436d867d16aa2bfc15f839d1af62d6c1b88c0b16850fde07d84c3077e) (ReplayFast.packedGroup 6 0x3f46858e091b9e06e411340fd961a2cb43ee80fc8373166c67e86d90c8a161c37086b10c1634ec12086e30c3a1b6c35d8d0b1c12373c0bfc02f0c21010667e86e10bea1ac42cd845d0c16001c6e48511008e1274100804102fe18ec09f8ef4836f140c3528314829b016c0a689d900ce275c7f6856c829b00347f6805b0b621b842fa86b10db61aec0a681b714d629bc22e85231b921444728804708c2126c60c80a90cc217cc0dc8202836f05347f68067036d097e1958d20836f016c2d886db0cfa06dc3558a5c836f016c2d886e10bea1ac422e81b71b9214440238461093a02a40bf8231837218e20dbc05b0b621b6c33e86ab14c105de22e85231b921444023846102c606dc05482030c8205da0a6cfed00b616c436d806709ae053418582310a02123413a86a5067219f4690842e8463135c0a6830b00ce3fb4118805b0b621b6c52e8a8f1f360eca118cfed00b616c436d867d00ce11742ad8fed00b616c436d86bb00da0c5423c414d80ce0f0a01bc4d7006e04f6065835e80cf053409e829300ce034454f4067852604f4068828f01a20a4c09e800d00b60f040a98067026708e411b88a080cf15a42d886db0d5a397c721802f08b61b8c35386d91a021aec1cc823900ce23044618ddf088a04cc467825f0c4a39441184293827a00342b4805b0b621b8c35386db0d5a20ec4f089e313b2277c6ba8e431cbe00bc14983c113b90a4e06888bb13c61aec1cc805b028e3c1c11d84450266101c4a0825f13d218947f7413d81a204f40a6c4d502830a4c339413d801a15a402d82eb029a169c31a83390ac616c437086b10c16148c371861d0db61aec3568e431cbe373c01783c1028204f425541418282205231ac5a7029a0bac006805b0bde158c2b485b10dc21ac430585230dc6187436d86bb0d5a390c72f8dcf005e1844317c239046e20422f7c239046e22a22d3c1f1029b0bac006805b0b4e17bc317814d0c6a21220a6c45d0ad216c436c8d010db61aec3568e431cbe373c01783c1027a1ba46ef884f0c4a214a09ec5b10dc21ac430585230dc618740a080df1dea03b409e81431b09050606f88d91dea03b40a681411b0918be22e85690b621b6468086db0d7629a43748ddf14de189453945ef8bde18bc31f86358782023c77a462f8ad216c437086b10c16148c371861d0db234042fa86db0d761ab47218e5f1b9e00bc1e086110472117440f8d73105618944138dc9008e0cac314c19f03f6358c40b462589ae197c11a461181be3bd4076813f02963612305c45d0a420a8424d45ef8ad20f0431382390b621b6c3568e431cbe00bc35d8dcf0dc21ac429186e30d4e187440d8905108a03ac07880db088a3954692452388ba148c3e645a780b6169c2f7884d0782222477a45ef8b4e0f04444823900b63bd441245a7921608e453645998b621b8c30e86d90d0e037c77a83b101da052c12e803c85d7003402d81f305d623744258ef5028e0f0454242eb80b600340f983c102923bd417543d3932e001c5ab40f79b9203dc02341118cca04421d9cb5114950d3e06680d3069d0a2e284828b0d8614fa047c08f110a3bcc54143618bc61a72194c58b0b4d0c2e26b887c85e3010c308403d807a3432016c2f100590a9e27f8dfe84f30b1c2ba423d859a29da06bc0b707a61d2a047c8db1042053c48b40679186053c409400d8616019c039830b00ce003c2d6805b011e133c15885c11a3e031c006835907f614dc2178cfd0db61b8c6f6861d06e20dd406183b901ae38ac08c88d70d360ca2006c2370472204445688a1114e33f40a7859b0db63ee40068dec818b132480f4067801e0314185808f038a016c2db86db0dc619f430e86a70b32019c54188db1092296c1ce837101ad019e02d800f018a0c2c2db86db0dc6187435385990cfa1ab4047801107663e6c3de827d04f238f41ce837100ce08f406b88410c4a211a06bc5ad1e0e051c06b423d811e03140088a470c4a29d2033c1b50756123c2f7823d11a2235c32e860b06c2133c15882a700ce190c03a8c228767296452f88d31086397c0a383b28b3319f4062808f038a08e42cc891711f220841ce83710c5d166611c867d0d5a023c06280110b323e6c71e839d06e218a431788170c4a2072317c5ad1a86053c06bc3fd01d6035c6be4629811e031400888e9122218961b083eb0c8618dc03a8b408b3308e447e88f71032397c0a783b384ea03c4222804d067e133c15882c8818b033c19080cb01890c2e1df800e83ff08e440c408f81a603340ff400f811e003c02d8073061609847f683390b621b6c7ec842e8617003c047807300b60c2c1fd83b30a6d15f626484650752122229bc815095708ec41643fb917608ec4a043b3811e003c039805b06163fb42d880cd01a60cbc1ac83390db21a1c8208ef5028e235c2ff85a9099e0ca21acc67111b10ce64ae823b11a90c2e11b8239114222b440888a90b36053c28e8d2502660ecc1fe88ab0b520fa4255416590ea2d3431a8a08811f023c0078024824b016c58e89fd024a21a2093c59b005e16dc37186a70c3a1b643228afd0f5a217c0a78d25088a03ac07880a5063e036c06c86331a7a343412081650445023e007808f078504960a78ef4811f0714007805b01a603341b5832f0b2216a4047830b024a2a0c46d8a691092049c317430b80b6))) (q (ReplayFast.packedGroup 6 0x87c1e78258851f016c0068cfd0b3608d436d86bb0162001c1d583bf051d08d611a86e085270b1c770428f8b36342c704802f19fa1b8c353861d0dc217d435886db0d761ab40da817f03422cc455a83d1163506866e7845b0a460a3c76783690936058c0d08c190cc618f2147c5110a422c7c0a7827781d603c422280db0c650986107850509ae17847e3880284bf166c52d8a5d08b616c436d86e10d5a1aec2fa8e5f04ea035c52082350656298211ac20f1c9a141426b880319f2143c0f9c2790339053609282bf1ace02aa092c93d0bbe24ba056ca4b0dd21b42033c4d7046901061de8006801f10cc1e44007801e001c506806713fa0dcc02d8f4c801f001c02084c50082016c0078569000e16c436d867d00ce1aac6fc40418082001c0928a6d044e02b2092c067000e003c02d85690b621b6468080410a12049436d867d0be21a62092c05b10d2297c5818b2f024a3bd40a288fd1d620fcc59a8d9f01fb3a7459c40ad8472242a020c067000e003c2b480ad01fa01040f8812780da26ca020c05b0b621b6c33e804081fb016c593886914be2c0c036876d11f902b60338007001e016c2b485b1015a1b8c353861d0db2340437085f50db61ab409380fd029a2d7443b87d516aa2d847cd8e9d1dee329c5608b6504fa142c3678b4f029e350c222831f068e03ac07880db1b0905360338007001e016c2b485b1015a3bbc093c05b0ad216c4371861d0dc217d435886db0d5a2c9c3e0886916062cbc22c812506162cd477b8ca71dc600bc30882a10a36126a056c6db0cfa297c020c6ab14d9001e0a68041024e04cc09380ad000e053402d800f0ad216c4370804103e6142c0ff823902a6232c13b88c483e715a42d886e10bea1b6c35d867d0472054c46088cb117a117412f4127800e053402d800f0ad216c436d867d0082049c0f941ff89aa141a0f9c2370d56251a093c0ad000e053402d800f0ad216c436d86bb0082089c09380b70162067c5158fff144d049e2b4856d0ad216c437085f50d621b6c0ff8a08815b0534020806701fa04cc03380fd090a019c0a6804101fa401402d8067029a0104007800701fa135c2b485b10db619f4056805b0ad216c436d8237129a3e6c4a14007829a003c0208067000e08e445f400793f6117402d85690b621b842fa86db0d76049c4ff8007128a089c07b89f913d60cac70441279fb603f618583c28163116c704827501ad0106020814d19fa1b842fa86db0d761ab4033805b001e02c409380fd03e617bc67e86db0cfa0906120869883e7003c67e86e10bea1ac436d859b00b6098414781f30472243400388a8851f142c11c890d1212241c13bc5110155098602d81ff0c4d03f602d8067029a33f436d86ad0d761b842fa8041001e02c409380fd09aa33f436d867d019e032c1a9824184ea0e8a113c4d50407142417f40fd99fa1b842fa805b040603f45ab8b5301ee0f4a07eccfd0db61aec2cd805b08b6382413a80fc840733f437085f50d621b6c35d867d0b36016c0ff8b5716a62af415f845d0a2239441958b71059a2d6c165839b169a2d0c1b8841d0dd907fe35d8d0b08b638247cd827d15862afc0038dc90a2239440b1849b183205960ba86310cc1049e5828b0108ba001c6e480471306067c0fd8d6303a22ab4284832b1cbe2bfa058c4d7016200dc2fd40b180ce0534020800f0162049c67e86db00b6059431384d70d76116c1e1830b0629059611c89071f36239a093c127006e192a093c067029a0104007812719fa1b8c353861d0db619f4687830b02c9049e26b8cfd0db61aec2cd805b1c1209d4093850306ba0fe418782cb06d2143c2d183c2824f016c67e86db1f361b6468086bb157e135c0368ddf0a0a083c56384350a72075c4e2806b012d02c6058823911e902c626b80b108ce2bfa058c4d70b36016c6858e0900da049c0588aac824f09dc3d88181024d03f606b806c8083053467e86e10bea1b6c35d867d0d5a019c02d800f008203f4355817e837333f437085f50db6016c11c8827104620840038dc9008e3e6c314881082ff219c435845d000e37240238831033e07ec6b181d110aa14241958e5f10c903f630b886703fe135c2338cfd09ae1b6468086db0d7621946ef806d10de141410785e1138a14e42fe857a815b17c480d404199fa3bbc06f814d19fa1b6400786e30c3a1a1c37085f50b36019c02d80fd02fe135410181b907620ebc1938041015a2cc4067860d01ce262c77a80ed188a33ec81d813f004e145c319404181be33f4371861d0dc21ac42cd852300821f14073861101da009c622420387c2010432841b999fa1b6432285871a7608fc1bd81b90082080a0dcce93162505fe0dc8cfd0db6166c0bf80ad164a342c22d8e090da600bc10c82170b3105fe2cd80df19fa1b6434383af07620c9c371861d0dc21ac429180410f8a2ca4685817f1c1106e667e86d90c8a166c2c3837f12ea06e412080ad164a342c1138e088483010413741b999fa1b6432285871a7608fc1bd81b904073a4c58741b9808206e459440fd80ce053426b83c31d720c2c07e85010d4a06de11c8237114d03f62f280df19fa1b64343859b00b603f41d783fd04c2397409d8ef481fb33f436d86bb00b6160c0db80fd08121d5a07eccfd0db219142c38d3b048a08fc2cd897506f60dfc36d86bb00b6) (q (ReplayFast.packedGroup 6 0x2405681b7071610ec22e8f3508c214440b282ef093638f46c140ad80a2016c2cd81630b621b842fa86b1001a03bc2cd838b087611840238511015202b2004c05100b6166c0b185b10dc217d4004800d01de001c0888125046e08e41c5843b05ca11841dd8343115904960b1800900a2044402d859b0b621b842fa86b1001a03bc2cd838b08760b9423080470a220d14056405180b6166c0b185b10012001c28481b90db605dc35d867d001a03bc11c8051024a121c246827500723c5c183826f034223ea092c509001a05fc245819908ae07440cf84dd0a1e1b1409282bf1ffe24ca0bfc00d04ea086c09282bf0746240a028c2390a1206d42cd85b10dca194c37186a70c3a1b842fa86b10db61aec35683ab09aa121c246845704ea0d8c78b817f11f61ca439388f700a202920dcc1770012166c0b1800d01de06e210dc5090522367c044830d033219da0dcc50909aa121c246827500723c5c1b1830714ba06860618f9f1b9105de004816787520d3a0b1c59b01de00242ee8275006e058c38381659e2e06da0b1c0ef0012177413a80370e0e166c78b842e829b25a471e89a881ef01cc058c3f31b4e1b14058829081df0024003822717f1038e20c8e3d14f2377c54040b18662183c1b040ad88ba372424e81670461002600480b10ac6016c2cd80ad0b621b842fa86b10db61ab40588009000e0eac22d8e5f1c86038c11c805b046e0e2c00681431161038e02d80ad01620024006843b0dd20e2a058c00917f2001a056c009015a158c05680090342001c02d800d0b3602c42d886d91a021b6c35d843b1bbe14c2058c59b1b8e135c6d085e105ca1a5c1ab86de815b00242cd800700b6003405680b10b621b6c36c86bb1a02038c11b89b90bbe26fa058c00900d902b66d085e100e6369c36284210d4a07e42b283488013001c02d800919fa1b842fa80ad001a02c40778607057e08e45d1892b0a223cd407b82cb02c62dc41668b951b362dea077c0b1001a02b400481b50342001c1d5805b029a06e41df8cfd0dca194c37186a70c3a1b84358859b011e03bc11c872f1246245c22e852301490536058800d015a33f437186a70c3a1b6c33e800703420efc0b2814d01ee37bc805837516e505361cc814c82cb02c400680ad001233f437186a70dc217d435881b50342166c00383ab00b605943ce88571cce2b745708ad302ee144479a8dc908c208046a18341093612740b38d83080a18ea0b2ccfd0dc61a9c30e86db0cfa0e640b28257029a389c5c6900b1e6a0b345b5417795ba011c570416599fa1b8c353861d0db619f41cc859b029a1cb40238343171905362a28b908163003405680091c9a33e4058819f041e33f436c8d010db61aec26b814d0339058e57285df15b905360a6850f04f105367a384dd08ba2e8a058c00d04be08f2056c00919fa1b842fa86b1000e06d40d0859b0756016c22d8dc71a16382411c800d015a08d40dc80b10a1605341d5859b036a33f437086b10bea116c6e38d0b1c121b6c11c80b10a161aec6e786e50ca61b8c35386cf02c624bc0a48919015611146a1850f0ab20ff47a7825882c733f437286530dc61a9c30e86e10bea1ac42cd852302861ce4052837c816323ac0a188ee815b166c7048d0b1b8e116c67e86db0d7606d41d580b1015a0a3c0b18aed057e2ba20b1ccfd0dc217d4358859b0bbe050c57b40ad99fa1b6c35d859b0162373c7048d0b1b8e116c37081b504c202b48058ded06ea2b22056ccfd0dca194c37186a70c3a1b842fa86b10732166c1d5852302860efc0564143805e14446e484610936058c0b28e82815b1e9c42d80a515ad00260d0859b000e0eac02d80ad10921e0c2d886db0dc21b64371867d0d62340430e800d151e1174291821b11b60e742c38177152e3e7428f84f70012388424d821f064e03ac076814305e105de05681a11092016c2cd85b10db619f4003821b1c7a29dc21486e10d62003454785230dc618742fa877f0f0606d411e8a93077e05dc023846102b2023c1ec8c8c847b083c2f08ee900cd086e0068a8f00b6166c2d886d91a021b84358823d152e147c27b8e21047e086c7498f5f096d08f60068a8f047a097c549423d9e6a03dc1658a49110608f212fc20f01af1414175811d03ad02b60d0859b00b6003406b825f051e166c6e3859b0b621b6468086db0d761b84056850b04ee124c20880aa84ef2a6c6ef8aa884bf035c00381a1001a166c02d825f073200442cd805b0b621b6c35d8dcf0dc61a9c30e867d1c1209f43708dc705fe02b428580ab0d9e144428b851510962a1446e814704ed0bfe5278e3d14fa0fac1c6869b1eea3d7206bc00d0342016c2cd80d7051f08d42d840d788b6166c2d88dc70db61ab435d8e5f04ea035c52786e91495097e1308ea4834301040d0825f1c6a01040d0825f00da06da12fca5b12b601b420641a18082097c14781a10c410bae2f08e94834333f437085f50db61aec35681b5001a001c02d823502fe016c2cd8d0b1c1200bc67e86e30d4e187437086b10db61aec1d5823911f60efc0d0428f808200342cd805b14b616c452e82350dd2298212fc05b001a010412f8cfd0dca194c37186a70c3a1b8435881b50b36001c1478865164a148c22e87b90f6a0eac05283bf163102960a780eb01e2111422180db014a0c7c178849f0936) (ReplayFast.packedGroup 6 0x6840a884a6848309044e9425796ce2ef437b8b9a81c32bd45d58bb301c22cea120c23b127d08f62dd85b91aba0b1c1618318846b130c2608b251af62dca118cb811c7a2cca07ec0fd127508962608cfd144d086e2d684b307720cec2a741f7966e2ec40718ba683e32d9c5cd8e2d171107ae15d83b883730edc19980e4834311b427a417f8b5a11b480c40e999722fcc0748c6882ef01cc0d8822c82cf12242358469002d05960e984e30965058e5bc840f16b1054e6b789d2828731cc63482f5180504f603184f2803b00e436e4013803a004c06a41338a1a3f04188412781be28b2092cb0701be2802088c59f0bf2350207ec23b139d038e25e80e188b23c5205fc1f70bb102b62f185a90a860454102809680b70d0c02d408d84860384112405b9df61cb2028c43f07ed011e0d28041846604c46a8403794863e6c52a4029829e261a006ca611b8e293a004ce8d05da0b4a003c009000e278c54f8009000e00a44f1800d145e00dc1138ff0806f165c51b805b0b6e1b842fa86db0d5a28a4653827501a227f46e389f11fe20eb433440298012001c4f18029006e3fc2014c009000e278c5148ff10012001c4f18a9f041e0024003805b001a28bc334859713e2371c06889fc800f002400380290101001e02d800900820034003850900a200a40a98239119637246ec804680a327844f28f330a223724370819f0bea393c0e84007801201040068029000e016c0da83ab00a2277c4f089e508b6165c79985111c121b6c37080ab0d7617d4285832b13a9020609983fa80a316dc36d86e10d5a1ac42fa823902a62314465859708ba329c0a18ee280830034004802900b600dc02085b7047208d44624041801a00dc02d89e113be08d473040298012001c02d800d00820eec028808d016207ac36d86e10db219f435d85f51a0202b41dd8419010202a471e8a1b005240ea056c49913fd02a64a28e3d12910236028800700820034004822700b602c40f58a350db619f41dd8419011a38f450d8a1709b2287a046c9ff13f2136450140818776038c4eb405180823ac4004806d01de1be2020c07300a20104004800d000e016c113811105a216dc36d86e10cfa1aec2fa80811c7a0e7450b89ed0afe371a040c9ff053227ec4fc89eb1a963822028c07300820024006805b006e083c282825f03ae19a40f586d91a021b6c33e8a350902045c117823f00a238f450b8dc713d901464fb89fb14063c444fa40299436144450c4009801202340f8808d0102002402880070756003405483bf11121ae40da805b0b3616c437286530dc61a9c30e86e10bea1ac436d867d0472209449687350e6e246c47e80f101d63bdc713834b005202fc22f80a48153001c1dd816700120144040808d000e1ae400681b50756016c2cd85b10dca194c37186a70c3a1b842fa86b10472209449687350e6e246c0548924811b0204004805100b6166c2d886d91a021b6c33e8007011a00340568073016203f409284191c7a2e1c74e8b7c824b016c2cd85b10db619f409e408d844e0034068800701020024028805b0b3616c436c8d010db619f404680b101fa049c6e381250cd207ec09e872d067e125a09ec4191c7a2e0a093cba5173a3a745d4412595de2b9c74e8af281fb2cd407e8b2e811b00340da83ab011a04463348207016e033c6e880cb034a179c01085ab138a099c1408e8c811b016c2cd85b10dc61a9c046811111222e945c783d115bd044602d859b0b621b9432986e30d4e187437085f50d62371c42c87a315de2b9c3d28ad501533bdc22c80a4811b21a459a8ab707a22c72040c009010207c4004805b0b3616c436d8081001a0144550867d000e02340b3824114bd023602d8a91077a297c6e38d7b149a29ec1c683eb0aba11d406a8d371eb90206028800915421e343c4805b0b3616c436c8d010dc217d436d867d000e0eac046800d01a22a6452f8073087a02c45528f211dfa3c8c7ef8fe1048e0924054831f1c7a0202046c05100122a842cd808d044e2a42046c00d1532016c2d886db0d5a329c13a80d114be371c5268669066a3a32028c00900a202340f840ef8a02134c2ea408d80a2192c0048051024e0232056c3bb00e50236028800903e20024028808d0143134c233408d80da2a42028c009000e014404680a1061602b206cc65901a902b6008820f0a0a075c726805b0b3616c437186a70db6222433e823911fa209448d8d43088a00d406a83fd067e38f41a6801d0186135c2ba891303de0f92050c00d006e39340468051000e083c02d859b001216c437186a70c3a1b8435886db0d5a0eac1f78159111208e44128925125a1cdc050891a811b0144107805b0b3600242d886e30d4e1b6c33e813d0cd2034412f830b015a120471e805b16ea023456540ad90d22c7459c8481029e1f4c5884051841e016c2cd80090b621b6c33e8007001a393401b8a9100a2297c6e38e3d149a29ec59184270bc2184c26b856080a3001c1078009109a016c2cd85b10db60144006803715222a64726878d0dc61a9c30e86e10d621ab41d583ef150e22240ac80a1888a0cfc22c8e851baa0694017853f01d603c412d80d901423a0469e849e80a3002409e8a91041e016c2cd85b10db619a45268f9b01a2297a004c59b000e0eac02d80ef001a058c2d886db0dc219f435885f500a2)))) (q (q (ReplayFast.packedGroup 6 0x41400280d1099e00b402a819300620af40bf84b307860fcc2008f45082d00b60028085031616540c6819102f6041406880cf021611b4267848f05a6028c1c984f5078610f41f98401056608bc079811701f2076c05d82c9082e025c13a826704c60cf42c983fd009e00b47e284191362060c1e686930d52192433f847d07463fac2c28b3f1a46298a016c3c90059013e02785b50db61a4433e86ad07461d5c4b484c308fa160c1e68f6114ad013e2da86db0cfa00b4027812d089e15541088b3c810b041400280d1019e133c247819d010a05fc0fd802305d60f0c1f980b904ea0a6c132826704c60adc186859309660554057850f023e03cc0858e93028605947e289b102de3ab433d868f079a054c11b8aab0b0229c20b7cb070b022cfa0b2c5b50dc217d436d867d07461d5c7968968828700b40968df50776060a096c5b5043a1b6c33e83a320bd02e600284cf010a0b2415680a2809f33145f68c61009e32b2051c09d002d0216267819d014602e41568085002d0416002846d07f21b5c2f383b70822005a002c46d099e00140c9810507820b0c15e83a70bce12cc2df816509ca05bc29f4105800a064c0cb805500a611b426786dd01aa13442c985ad020a36b41ef82bd078612cc147850f045e2f2411f833101ba090406485c716923712082c005058611b400280530dba16b402a840d00f205741e1408588da062c0b781ad1c310016002809d010a03a6142853e813b11b42084085800a00e413a840d08da133c0098011003a134414d84f50b1a164c60d897305d60674254860305960d8c0db833507590016206846d099e02141df80050592028c1e08123088e1144226833f06b6109c0c6801303b603a468c85910b26037412080c916920e74340867b0ac60b9419a866d1a0209ec17e83e1196e332c2e4823b013a3372074c10504ee04e2002c2b9055a133c04283bf081a0f041d28d2b000a0374172824101d20204122810d91c608ec4b540e9899e0a7423680e91cea12840ce80230716158c0db837f04f6155466f40e98e9a16341768081036e41fc33d86450d0e118c4ce40c987c62402002c40d099e02141df82ad07820e9469582d3000a39d40ce8fc3004608b40d78d1501ba0b9417a814308320bb409680e880470de41364005881a133c04283bf055a0f041d28d2b055e0b4c2368f1b006a001411f822f045a1d4c06483db035e025c06e842f0832050c17f80230b72114c27880bb0a1e07ec2af86c91f3606da011c3f7083234ac2178f6d09ca0bbc092827b19e2170c6774005899e103404283bf055a0f041d28f1b006a34ac169846d000a16e4229802305ca0bd40a18379079e06740c6824f020a04340748fbf025b09ec0924023899e021420683bf055a0f041d28d2b01b9001678d803500460f9c21e840d1eda04b4117822d198e2fbc67482f501920f6c2728005064a0c6a096c37904da06740c6824f179204b422a43a59a3239d40ce82eb07a10216206846d099e179c2198427033a062c21a83d3019a0e9429f83d901090f4e23683c30b5a3d8c2c8850f06e20e3422f8e0120fe19ec04083d30a61117e298845f1a89119e2228f7a88bf1b6c33e843f873a06da21ac2b9086711b416482ad05620f0c1d2853f1cea36d20e8c4ff03a110be4f98a51048a2be2207c40f1475109e05c826d206a085220cca95145a09145d743b39546091451c4095812a0ecc7cb4411831636d2206c46d1d5e33dc0d4820d0262105a086c829113a214408688368147067405184b285ff0bfc44e440984722332203c3f707de0bfc26f84059472037c5b143ef91360fbc76a889487ef2da41fb889e88070e341fdc9db02110fde06f8a3e87eb08e449b43ef91362274289889e87c708e453143e1916e08e44b543d987ea1b5a1e9cd010b420d821e8cd51183500165f88ceb000a33b21e7c9a704290f2e4248843109e2104071884a854b02541528f8a879337d40c1c9b1079a1a4c33f839d10da060c59f8b070d1a298a1ddc153046e265455543b7850613f416c835b1c7d0ace1bc89c100fa3d120f6c4b3142207b2016cbef19ce3394674802d184105461598150872703fc1f6839305c20f8a1d9c0951ead0ebe3ab8e3d1a710eb61e58df483f322d40fc8f568737116424d867908fd0e662c6858b04e50dfe671847b19910bd66108ce905ea33820e9c46f03a507b60f6821486fb16c46a986db1bda21ca1b1cf17036d0d862e385c51f8a1d642018f4714490d7e11b8e468307060c5004357964224045318b3f0bd228021a9cb3b0a262cfa1a7caab069708e449f43459bf607421a0cddb16750cd60a985311bea08ec60f433187ce3daa06ec38b0ac60b9406e81b7836e10ba148c2911d8905761ad84fd02b90cae49d8239154d0c9e0a3814515150c6644c80e310d90c5623d808e861f3b7c1ac430d88e60a3c3cd408584e60cb4170836f010a0422181c4d118350bfe51e80df16cd0bbe414823910a10bb6317853685130a242658d8685d7024404282148213042460d42d3818e35b411742bf90f621b444a889910ba382c44e42998b56150472542918c1213042618ba2851f105c259427986ea3a8a130c261173509de273823283cb07946e9426f8d5a3b8a0fbc1f715e109865908ad91726038c5cc41a1947e280450e8e53144905461a683030b5a) (q (ReplayFast.packedGroup 6 0x4665d38ba1145a117481f8d591b4503f62f68233010e081c6b181cf022e336a057c00715462a7454a89e70f221e5425e80af0de21bd435686bb0bea3b8c7ff84611c1e157a057cddf1dfa3c8c35d8249048e1b242308d070abd00b60038e130132001c70b8023046e08e403688b680472a8c1e3896a801b040401180d10202008c021800d000a057c057802c8117033c065801700c603f2016c1010046010c0068e010202008c021800d02be001406780cb00c603f400b802d1bea0dd470b845920ca09ec79c8a14805b00b4688404381fe1fd4045400d800a28d40808023019e032c03180fd002e010c0068a35025a010c08c83b7021104b65bd8d7b1659046651a80430b661b6c33e85e71a220ebc084c5b30db61ab4084845920be35ec50a8ad0808708d41a08d7b16fe12fc5bb400d946a00341db85b30db2340437085f50d621b6c3568119021235c422c804312d235ec50a8acc825309ec56441198b66043e36d867d075d003651a85b30db2340437085f50d621b6c33e85e71a220ebc084800d008635c2006c00d046e0532021c4591dfe146413f8fdf1dfa04a4796849d0086078c0e182510e82341a084c5b30db60a1c6bd8f9b159104060d48eaf040e17b2011c005004603ee07d838701a6033403181be81fb36d40d881890bd903ee06680d30212018c09881b1021d02be70b84bd1c2501662d986db0716158c137843a80a7031c60d8135045d008e057800500223b1c02c80fb0046014c06e824080a7014c2688c1b1792035419883bf045e08fc06e80c902be1d345a481511a3a09ec1d0867b1a020cd42e4402380223b1c009819d084e008c117822d09a206bc01c82150592022415a40fb87e204e436b84d118360bac11e819c80b314c42f38005023203240af80fb00460bac1178d5100b203f41c540fb8bce001408c815f0192004476380af033a014c02a84d1183608bc049823f03f203ec02c836f02020e2c0ac84bd194a052454e4119946a16d408c805901b9046651a86d91a0204b2057c005032a02bc06680d300c636d4087c1d9037d02be0578531028612ec08c810e82a30b9421d8df504f60dd479c8e84828704e42688c1b0d9a0b040ae4139807200d40ae411981ba28d425d85b30db234041ad83f1023204b61c58081036e10ec6bd8e9d06c9046616d8d2b027200e418140af8a6212ec05780dd021f03242b1810181c203f617280e3087502be2f38059015e032407d8fc51c7a19ec1c58081087634042d0851906c103ee07e843b1bea268477e40af946a0e2c04081b708763cbc1228d7b06c9013e5e48119183500760cb8ca8800b050c0278005000e133c04f801d01a2120400b82ad01f6067c1e180af064604045b48b3f17762be45c586ab08b60b3414b86808203001c0578101047e10bc7e283b3045e26c4166845b01e606f47d18352820302bc3a683ef02023b542898a3d16ce2e242058af4820328e459b8b63081e2e12057c895165628b45d78b5902c628ea00ec04f013e050c0738005000e133c00e80cd0a7e034c07481d9078202bc156846f04e6179c25980fb0b220b2c0c9819f0b260b241d3833f065a345c1b7837902ca0404217815308b61384360866f0d4e0be4233810f04a6238a080c159000e101c12b8c2f02a225f200ec143009e001400384cf1f7e007407d819f03460f0c08084b303260d3c0aa823f076608bc07984d1007200d41648d9103b610bc3a98169019104064ed81011836134402980390591027e2388394803b0ab4027814301ce00140038fbf025a06440c684ad094a39d42f6801d0dba34640cf803503ae16f42858333027203241e181db069e41fc0aa86811f9210bc35a827b013e3aa417f412d800a001c0a18fbf055e013c267812d033e0af415b83c3033a0db40e48d9101920d3c0aa823f085e0ecc117875301e605a66b58fc482ab001c7df8151065504b6119813109a20db40964151800e1d347a18fc882870ac426785ad0b82013c002800705a605441de83bf0bce05540c8818d0bda067c0b2816f06520ff45e48c1b1aa205a41ab8143164610bc13d83a3047219f44288a8b0d420c9c221416985a605541948bc91382128c0ac800702d225f45de8ca3195e155c658416f8b5a40741c884030b2105a6169815502b2001c22b832907fa2f240a18c1b1382134401c8169064e3214657847b195505a644d889d129e20fa0b2c0071f7d05562d684b50966163c152821a82a70ecc5dd4151819e032c0a8801682671bc437986bb0c320da420280ec825b014c0ce404f800a0264036804e8133001c0af404f800a00c41698007099e123c08280cd01a6013c2c9812d077a08fc20c822d033e02bc25982ad0a7e06ac77582bd056e0f041d3819d0bce08542df809902660b2c17685310766116c6de86c10d4e054c72c81430a2635245cd415382b2170c0a98327151a247a0a9cca119222f5c61c821f030d050e49b88cd127624fc22d894e825b133c0028031020a0334069804f0b260b4c1e083a9074e0ef42f385bf0a1a04b40ce8d5d058e0af418884b3054a3caa096c159000e109c0118133045a0b2c0cf8407185e318c62e8315187904160088d1f01731344029819d1fd2008c11640af854a276c7958edd010b0394084404f865e17fc1fd84b0806306340b485ec805b0edc2f34005881a) (ReplayFast.packedGroup 6 0x361463282f11ab6000c01383bd001a0e6c0c2401b800a158c1c584c30102166c176835900360334069802b028e228c02181c300b2027429e404381a60334031872d1be60d0c28782e51d6637a40d8853e8057158c1c584c301023bd41de83388037158c1c584c30b661b8c35381b701ba3be48068d7b04ea0dc478f8364802b172c759400b829e051448f40058016040400a80051c9a33e4282820f03ae006c08b8c1b045e024c4c884d703e5006e0058005002a019c00580b9003614fc00a8005077a017c32b401b80160014282820f03ae00d4080801509a2306c11780931322135c03f400b800a006c05080050036002c03981810131002e00d80d1003601340158473000a13e4352804300ae057c005850f0a5e38042f684ed00f2021413a8ead1be901e633d8d01010a099c2c983611c0d014e71e83a304f62b3a005c00509ae00ac23984f91bca002c278402b8116006a005c01b0086344c165800509f21a94085801500a6032c067808b034204f403e825b04c60b7c73981af012e07042c9812101f2095408f856f032e077470b8df508b238041ba8e3d17ea19ec347864d1b76085c10c80f50c46002c015827d1822009c5e1404d800a013429785ed09da01e2042c2ab0785015e00d8043000a13e435280570a5e17b4276807909d6143c00a8a350b6a1b84358808b010a01c422c84bf1cd2126c0848275053a0e3c139837106f9021608785b480f3001427c835d1c7e0a0c04540578036010c00284f90d4a01346f284d7002a28d42da86db0cfa014c06780cb011601f4031813d09e206bc165826905be39cc04b81c10b5e03e411f82550756047c2dd856f0ae2065c19f81dd075e01c425f810900ae0872038c5b50db619f41438f171c7a04a202bc5b50db619f402b8e3d1b8e414202bc5b50dca194c37186a70c3a1b8435886db0cd60a1c7f584591ae2149c03882f900ae071c4ad8987014a20c2038cab10ae62aba02fc5af1ce50136759808a80370054002804d003633cc02f401b9b16024c04a83370676006c042801080bf023c016801500f2001426b804d0a5e17b4276801519f213e41ae805f033a15ec6ae8e3280bf28d429785ed09da3f0c188827506c50136002804d00be177476487070022124202fc05f000a023c1498070811f005407d4071809a00146f2801500223b1c0ce820b1f8617b4038802d00f328d42b1843b036e0b9425f8dc680e313e41ae85710b7636242fb84ef04ea00e436e859306c600b2027c04102da0062026c4d70009006668f80191aa100c6428832711c50056002804d002a01c475880b901a207a200ac04d000a0054266803100e62f042f2804f0a6a14cc2b285670bda0d240ce81b31a662f2402a9002809f0014026801500e6179401884cd09660d9c6f282af13a2025c5b68348809b00147b78015000e133403c820f0a0a393418580b903ae067c01a807f0a1e013c1e1836b019a14fc07489cd09420cbc0ce81d30b2201346d682cb0b260b5c04780af06c20d3a057c6f102661aec767889a811f023c5c9841903ca2eba027c0530b5a13d4158834d08de0ee429f8bc90706013c23a843680ff37942ba835d19b501e600a805f800e00b200cc091036604c200ac00509f6005400c802d87c208dc0864015800a14ac23684cd203a13e400a8024803311b4002852b099a407450984f9002a379418482cb139206c427d801901a603a429f807913460ab417084b3032215d419f85b50db61b8c33586a7005a25f422289b715b63f5c490402d942614741878d2706b1006623680050a56133480e84f9002a0f0a006c67d046e02a41118587087d0016016800d000e00145538bbd147a2ee42e68bb31e8e117437886bb1c2240a407e4005801a001c002805f00fe135428382270032173483780071c2a02bc2ce85c70de21aec11b89cb12fe3ffc7c3819f059a08cc07f89aa8033001406780cb060e149411384d5001a0062061cfff166d02be122900080ff017c00680070696001426a81410186001426a805f001a00440578ec7052a01fa061c00509aa00340e2857d0062041205cc1a501f902be00384d1045e08cc11f819f015e3bf437886bb1ffe0fd2057c007011b08e4498407f800a00440068489091a163c2c58509017238ba02fc005001a001c5518aab0a2600b454e845d00be033c06880cb060e298c26a85070a4a294413a807f047e08bc74980f30c9e29fa03fcf8702220b3453882d114fd017e0068007154600b454e845d0a8e2aac4f385a10a26001447184d50a0e2944046896b00fe017c612867500223b1c082408d8a26142407e8301033e030c6d18f03045d00b60068005099203140e2801980620b0c15b81ed033900363ff8005800a003400385cd005a03f40cf801917722ecc5d58aa7147a2ef42ce86fc80330014006802d01fa067c0da80070b9a02bc1488bbb176e203c5d7880b155628fc22e8ecf0702169435e86bb0d52192435786c91dc6148c24d849d08c2157c017825d063a058410081750c5a196c71486550032086404640af800a003401680fd034a067c0da80070b9a02bc08c812d097a1674003813501a2033c065813914723aa476a86bb04a23b3209cc4bd08b216741228e9d1daa1b1c3788b37067e1ab450a800915e104d600384090b3a091476a8fc8825b28cc5d885a10df9))) (q (ReplayFast.packedGroup 6 0x1f6070805f00e101ee2f1819d03ae00cc2de84d1045e09342e981db08a9019600285e300060054033807901ce008c28486c3090e0a2c246899f08ae162c13a803900ca13441a2805d0a520454117819f19b608fc12681d7012e07ec21185d70a1e01ec03e885080f701ec57a8aa705fe24ec5c48bb9028a0b3461a407b80f6191c34486c90abe01f44f38a9d14e2169423180df092a088203ecfc90472137448087010d7901ee33e86bb04620e8c061407980560052032c18f03ea02fa02ec04107ae04ac11782090166067202bc007154d013649884bd125100c60938b588047001400184bb03320134011803101a2035c02b80b1044e038402e885d113237dc436889b112a1444041405d809a000c0028199004600c406b805700ca045c08e8ebf0162034406785ab044e014402e823280cb0014011803101a2033c0cc80d700ae16ac1138003009a02c402884bb039e402c02e885d10da226c44a82791101017625d80e1033e01c425d826103ee001c0a7807b1c7206947ff834d0d821fbc0f540578062008c068800500ae045c1e18e1d039a08ca02bc00309760194011803101a2038400380cf009a066400281cf03ae067c2de805d057e09840a780570fba069407f827106ed015e0fb805700f638e403c8ffe80f70e0472f85110d661a0c118407180e22e9a02ec1990046073c0cf81d7000600c4068806509760384026800505820b1415d81f700ba01c403d845b10ba3c54436405d883a017203dc1f70b72067c038845b0346069400b807b0732104c1158e3b02760784225833d0a1e137403cc0790d7901ee16582e71b7a397435e813b00f3186433f80eb00a60492038cb2b16f22e8471e8d8d1ffd01960188227004500c6011804d0332001401885ab077a019426985050bd60362032c031077a12ec00180648063135c00184bb0062019626a80e1000e3efc02fc239126223c407189008063135c00182ef00060f040ac80d3009a017c03d8d09010e02242a58071154e2a8c54e8a5100620194545407182b2002c7e48239126223c449d891f00cb14441a18cbe80bf0f040ac80d3019a008c0cd8199000a073c0eb85b90b7a017c10281a3034a008416280bb012e10b42ed405f80060f04026805980b22a8c5288a7100622a2c20a8a7e80b3002c7e48239122a23c44878415123d015e5718b7916b22e9c20a8b928047135c01140518dd635b406081370122024c1cf40238006013402884d5004601cc1af4051809a001400a8e1d09aa1432011caa7152a008c54e404d809a0664757404d89ae000c25d801501a21ffc0708007006f380470b823712fe038c4de4015800600b2003ca95153a29440718a62800700dc00a8003000e02dc0d3801705b20a0c3a540158006001c01b801500ea304a00ac003000a001c00a802709a21e8200ac003000e13fc00280370d9e0f0c0018007000a00dc06680d300c601340c88f13002901360018037000e034c00281d1034e005638180cd00c6008400a8d04806f000c0038037007f1e8408b8c12806f000c003802b854e00d4609400380061ffc003402984ce3a9a013c385019a034c0144003800e000c1e080268053018c7ae4027800e00140018043004e13e435282a9007d009e002800300b2056c02f8059000a000c021805b004e08dc0148e6f135235ec4c74029846e130c2db86db0dc21b64371867d0bea1914343861d01520134032859b00ae01c45ed80df1dea39a46b88ef70e8e03b4129814b027e00bc23182a11b09009e002805b0796009c0148a60804f009c06780cb00c6001402d84c30b6e00ac36d86d90dc6005c30e825b02f215a4028803700e2403422c8d711fd61dcc32681c302e605c406f8ef504321cb407680a7007901962f185ab08421b1414c81150a1e3cec1a4405f8006016469c875706ea001402d839d0d061b8c2da85b7044a39ba02dc0cf0196018c2d4853b014609ac25c8195095d0166002800301ba010e27e86ce80070014001804b049a092c2f08c0500360e9c025824d09f23c34296803f019e032c031813d09e206c400b82df1bca08a201fc43b05ca158c7b381b6803713e42f0852d017a0d542bb40038006001406880cb019e018c000801b12d200a411b8694805327947208a7c8037000c00280cf0196018c00080d10036130c02182370b6e1b6c37086d90dc61ab433e86b10bea191435380a9007e05e402680571dea2f6c0144057a08638f44c1404d906638f4418403f8b3608dc26180cf0196018c0688021014636d40d8817702f60654119823f0446088408981170b0a161c01f847d08560e7401789871062262c02d814f01b63bdc24e844500ca303a021c005019e032c031800101a216dc36d86d90cfa1a1c013802b002e05e4028839d1fd6210c52c8a5720822952015cdb5036206440ca8233022e06ea013c94112be39044ad401b875e1a0c37185b50b6e33fc2cd82251412027427a40018fba03fc00085908007000c1c585630102006c17684c30486166c129823704a208e42d9871f0e3a1cb46f988ad0dc60d1c0f380430c3a18040db80f107aa3be2006c0d30a7e13f414440038102166c2b1838b098600142d982ed0db61b6437186e50c8a18743538653003608dc11c88ad0e3e053c69284451c4e096477a80f113de0c7c1a3855905ca07f445480db0c2a) (q (ReplayFast.packedGroup 6 0x12e40ca8f628003001c00285a900120c8406789c500163a4c07f83ed00020ddc125809f00e6106c08d400b800e00142d480090642164406580d100520e5c135800b078627142d485430bc638741b68115012e07840358e3b039e08ac75e844700d1002e006800b00e5003602d80068017001c2d48e73003e001c2d485e3022a387415489c5018a016c68f850d022e0a8c1884009800a002400385a900160f0c00385a90016004400985e300c210741f38115084a0cc405684cf03b6008402a8a67007202d41c4400b800e034c0668550801300241e180410012004400380050b52004c68c859108da00640d184650a86178c22484250aa6025c26781db0a52015425282c88013000c003800501a6033429e809f0059001e0048007000a17846f88007000a00242f085030b7e0fac73e9023005e001400485e1000e140c2df8b5100960934125801a8013001400380090b56002c4e2800d019e01bc03b8669016e304c065820706da06940228051001e252c68d400d800e002c004800517f213f402181791a22033c065801702ee06c42e7813c8017001400485ab003a001c00a850b00de002c1de80110026036423b807500723d740eb81d5071a081c302800f0b76104c2eb824d012e3b041e2400b98ca06a40204009800a001c00589c5001a033c33480b701960db40d2835100110036005801d00060034036815e8017001400380150a161b3c00583c3000e01bc14680228017001400380150a161b3c00680030082067c005885113ce2a745388a8b154e29fc5518fff20821a2c35e400b8006003400a8005000e142c367801d0015008e06987030046093412585d1012e0b5407240238a1608b4083875303460a044c2400b9f9208e449888cd127620a44878929009a144400580df0156186c075400d801a001c0028043004900360028007001a005460987a100ea1342006c00707b20a3400681a9025e0102006c3d901a6003418b81b105b6010200ec1ff000f0014011801d0b56009c01582d3000e033c01b80331d8e005c1a6826b077214a4218800f04960702019c9c50b560694119822d022e092c0e781d5032208341b685b90d7e003c4cd4007804e0b4c0158005003a16ac0038429071a01741dc8f5d037209ac0088476800f009c03382d30056001400e85ab0046000c02380411d8e067c0d1803d00260ba401f80d90aa611dc01d80331eba06741da82c90ad6012402f800680932bd45d98bb901c22e24166862a807f16ac2848487091a163c294800f02f900f61de801c807701c45d540379d6202c2015c027007e00aa013c01d004e0b4400a4027803a00140138031138a01cc07b86c50842077a018c04f1fea00be0088018804f0074011800502f2009c6d082e30135009e0018005004600740138ec9006d007601180050006007407380d1019e00bc018803b007e012412f82bf00ae09840a7803c80930fb43ee80ff046609c40d28376807b098415f8059007a2bd45c48bb9059a07c201ec1f7007a014c342867d0c3e1a840758e27158900ee0178005003a271406580cf004601cc031803b0bc213e4024809b0a5a38dc10983130ae100ee00e802f0006008c01880d1006f015c01b8e1080633b241018072805f007406780d101ce008c0028003087a0fcc70e80310406152427f802f083a00ea017c059005e2bd45b38b8916762ee416686ab107235aa017c02f06322172017c1f708b600f402986810d0a1a7c33686b50bea187c0178b8115d638e41668f1505ee155426d402f81c612f46538ee31ca22b3c5628461005e0b3c20f403d962a049455c8b33059a12f42888c711f4a31e2018c005003a3874018803d083a056c3ee86b71b52143201ec031000a00741f985e301a2000c01e8c05030201665958ae316b22e9c5d08b79059a1aac22e86810cf61ad434784e11f42404201ec003003a03440188057006e2bd444e8809147a2ecc17f8b67139e2eac59d85a508b20dcc029827b0b121a0433d8685042e086434f86870c3e120c1d880eb01da05cc14f814b007900c600e8023000a3b240778031083a1f7476c8edb1d820182018c01d0046059c13a80d11d9203bc07380031f9e01e40328a9d14a229fc5518059006101e657a8bb305fe273c5c48b3b17720e8c166845d0d02310433686b505f501967008e171bea08dc1d1897f1396016634082cd1d4100c653886ab14c5007600a803100b201e41e1805d004600141f4807b0b72081403e801d045a092c03f853f1d8e14a40ce809705ba019203fc01f00fe0ccc7b4857880ff0e1c07280650ba605aa03ec38707d2001467c81a3034a14a404b853f085a0b741ee407b81a6019c0118005068a33e40d285290a7e03a466d81d7032e019419982dd1ff101960728103085a0db202ec023000a1424361848705161234763858f0b1611a401c852909a2041c1a28439049a08a42dd842d07ca13a42eb40598062005401180050bc60f9c20e8f6b040a0f0400880d51d8e00cc294819d02ae081c0ed8a6680630054033800300f200c402c889d10ba226443d88811116226c1bd83ff19b100c603c80e7002a019c0118005000601941e080110026015c2a68d1905d211dc2c880411d8e067c0d1805d0a52336c03d81cb024600c444e885d113221b40718894806301f468e82f305fe049401880e30119) (ReplayFast.packedGroup 3 0x5000e000426380090006002c04f80168017001c0028001098e002400189c5019e028c190801700e61d0c0d58da70842150c2f18e1d0c1e08ac1a48e3b05461f82004c007000a00042638429001208cc75f8e0303de38942dd8d5480130014000838d0852001c2d480c71af9000e00380050002131c2d4800305a60104004840d038a027c0d1853f077e002c2c78d7d07fa003c03785531f7e133c158805505920cfc06480530cfa1a842208f7a80170714020809f033e131c2d48305006a133c15884b5203a064428781d70a163efc7e480c91d9e36340294009800e00c4236853b0562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25119 : (runProg 6 (evenMask 217) (s25119,get4 s25119 0) p25119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h82 h84 h90 h93 h96 h100 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s25119 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1202,(R (R Z5471 u91 91) u124 124),Z1202,Z1202⟩,⟨Z2403,Z6912,Z2403,Z2403⟩,Z3353⟩,⟨⟨(R u7 Z317 7),(R (R Z4881 u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1735 u36 36),(R Z5631 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2584 u58 58),Z7351,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3712⟩,⟨⟨(R u93 Z637 93),(R Z5019 u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1954,Z5756,Z1954,Z1954⟩,(R u126 Z2809 126),Z3955⟩,⟨⟨Z935,Z5267,Z935,Z935⟩,⟨(R u57 Z2100 57),(R Z5830 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2941 57),(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4745 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1362 u28 28),(R Z5488 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2433,Z7007,Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u7 Z339 7),(R Z4922 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1782,(R Z5647 u96 96),Z1782,Z1782⟩,⟨Z2651,Z7422,Z2651,Z2651⟩,Z3759⟩,⟨⟨Z705,Z5041,Z705,Z705⟩,⟨(R u7 Z1987 7),(R Z5772 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2837,(R Z4062 u91 91)⟩,⟨⟨(R Z1044 u29 29),Z5285,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5855 u124 124),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,(R u57 Z3031 57),Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4827 u76 76) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1558,(R Z5598 u96 96),Z1558,Z1558⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7209 u82 82),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4957 u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5721,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2671,(R Z7510 u82 82),Z2671,Z2671⟩,Z3808⟩,⟨⟨Z765,(R (R Z5209 u91 91) u96 96),Z765,Z765⟩,⟨Z2038,Z5789,Z2038,Z2038⟩,Z2865,(R Z4203 u96 96)⟩,⟨⟨(R u30 Z1084 30),Z5303,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6719,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3211,Z4575⟩⟩,⟨⟨⟨Z268,(R Z4860 u76 76),Z268,Z268⟩,⟨(R u1 Z1672 1),(R Z5614 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z7260,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩,⟨⟨Z512,(R Z4988 u96 96),Z512,Z512⟩,⟨Z1914,Z5740,Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z7774,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R Z5240 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2070,Z5811,Z2070,Z2070⟩,(R (R Z2902 u54 54) u64 64),(R Z4338 u91 91)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5438 u91 91) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2345 u125 125),Z6811,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3292 126),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4723 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1212,(R Z5475 u91 91),Z1212,Z1212⟩,⟨Z2409,Z6933,Z2409,Z2409⟩,Z3373⟩,⟨⟨(R u71 Z322 71),(R Z4885 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1743,(R Z5635 u96 96),Z1743,Z1743⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7404 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3718⟩,⟨⟨(R Z647 u69 69),Z5024,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,(R u126 Z2816 126),(R Z4010 u76 76)⟩,⟨⟨(R u84 Z944 84),Z5271,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u121 Z2117 121),(R Z5835 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4453 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4749 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1366 u28 28),(R Z5495 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2439,(R Z7188 u82 82),Z2439,Z2439⟩,Z3452⟩,⟨⟨(R u7 Z344 7),Z4928,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1790 u36 36),(R Z5651 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z7443,Z2657,Z2657⟩,Z3763⟩,⟨⟨(R u7 Z725 7),(R Z5045 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1996 7),Z5776,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2849,Z4083⟩,⟨⟨(R u93 Z1058 93),Z5289,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u108 (R u74 Z2177 74) 108),Z5859,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,(R u121 Z3055 121),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4832 u76 76) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1572,(R Z5602 u96 96),Z1572,Z1572⟩,⟨(R u108 Z2486 108),Z7216,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3575⟩,⟨⟨(R u65 Z431 65),(R Z4962 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1867 100),Z5727,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2696 84),(R Z7538 u82 82),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3827⟩,⟨⟨Z774,(R Z5214 u91 91),Z774,Z774⟩,⟨(R Z2052 u36 36),(R Z5794 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2873,Z4218⟩,⟨⟨Z1105,Z5307,Z1105,Z1105⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,(R (R Z3234 u61 61) u64 64),Z4586⟩⟩,⟨⟨⟨Z285,(R Z4864 u76 76),Z285,Z285⟩,⟨(R u65 Z1698 65),(R Z5619 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z7270,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨Z551,Z5005,Z551,Z551⟩,⟨(R Z1922 u69 69),Z5744,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2757,Z7789,Z2757,Z2757⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5244 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z2074 100),(R Z5816 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2913,(R Z4358 u91 91)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5442 u91 91) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2380 126),Z6816,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3317,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4734 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1224,(R (R Z5479 u91 91) u124 124),Z1224,Z1224⟩,⟨Z2415,(R Z6951 u82 82),Z2415,Z2415⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R Z4890 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u100 Z1751 100),(R Z5639 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,(R Z7410 u82 82),Z2619,Z2619⟩,Z3735⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z5029,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1972,Z5764,Z1972,Z1972⟩,Z2826,(R Z4026 u76 76)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5275 u124 124),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u121 Z2125 121),Z5840,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4461 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4774 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5500 u91 91),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2444,Z7194,Z2444,Z2444⟩,Z3495⟩,⟨⟨(R u71 Z364 71),Z4932,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u100 Z1799 100),Z5710,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2661,Z7460,Z2661,Z2661⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5049 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2013 71),Z5780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2856,Z4102⟩,⟨⟨(R u93 Z1067 93),Z5294,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2213 u44 44),(R Z5864 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4555⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4836 u76 76) u96 96) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u30 Z1608 30),(R (R Z5606 u96 96) u124 124),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u108 Z2498 108),Z7222,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3613⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4980 u96 96),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R u100 Z2704 100),Z7615,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3833⟩,⟨⟨Z780,(R Z5218 u91 91),Z780,Z780⟩,⟨(R u100 Z2057 100),Z5801,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2877,Z4226⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5311,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6785,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3247,Z4602⟩⟩,⟨⟨⟨Z290,(R Z4868 u76 76),Z290,Z290⟩,⟨(R u65 Z1704 65),(R (R Z5623 u96 96) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7281,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z5010 u124 124),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1928,(R Z5748 u124 124),Z1928,Z1928⟩,⟨(R Z2766 u125 125),Z7817,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3882⟩,⟨⟨Z871,Z5259,Z871,Z871⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,Z2925,(R Z4430 u96 96)⟩,⟨⟨(R u71 Z1169 71),(R Z5460 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2388 126),Z6855,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3322,(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4741 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1251 57),(R Z5483 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2428,Z6971,Z2428,Z2428⟩,Z3434⟩,⟨⟨Z334,(R (R Z4896 u76 76) u124 124),Z334,Z334⟩,⟨Z1757,(R Z5643 u96 96),Z1757,Z1757⟩,⟨Z2632,Z7417,Z2632,Z2632⟩,Z3750⟩,⟨⟨(R u74 Z685 74),Z5037,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,Z2830,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z5281,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2136,(R Z5845 u124 124),Z2136,Z2136⟩,(R u57 Z3021 57),Z4514⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4783 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5504 u91 91) u124 124),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2452,Z7201,Z2452,Z2452⟩,Z3519⟩,⟨⟨(R u71 Z370 71),Z4936,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5715 u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2665,Z7466,Z2665,Z2665⟩,Z3789⟩,⟨⟨(R u71 Z751 71),Z5053,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2022 71),Z5785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2860,Z4109⟩,⟨⟨(R u30 Z1078 30),Z5298,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2241,(R Z5869 u124 124),Z2241,Z2241⟩,(R u126 Z3201 126),Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4855 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5610 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z7241,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨Z496,(R Z4984 u96 96),Z496,Z496⟩,⟨Z1903,(R Z5736 u124 124),Z1903,Z1903⟩,⟨Z2719,Z7632,Z2719,Z2719⟩,Z3858⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5236 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z2062 100),(R Z5805 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2888,(R Z4246 u124 124)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5434 u91 91) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6793 u82 82),Z2336,Z2336⟩,(R Z3259 u125 125),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4873 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1720,(R Z5627 u96 96),Z1720,Z1720⟩,⟨Z2560,Z7292,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u93 Z628 93),Z5015,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5752 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2800 126),Z3886⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5263,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u57 Z2093 57),(R Z5826 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2929,(R Z4438 u96 96)⟩,⟨⟨(R u71 Z1175 71),(R Z5467 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2394 126),Z6905,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3339,Z4695⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1203 u20 20),(R Z5472 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2404,Z6915,Z2404,Z2404⟩,Z3357⟩,⟨⟨(R u71 Z319 71),(R Z4882 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u100 Z1739 100),(R Z5632 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7398 u82 82),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3713⟩,⟨⟨Z638,Z5020,Z638,Z638⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,(R u126 Z2812 126),(R Z3967 u124 124)⟩,⟨⟨(R Z938 u20 20),Z5268,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2102 57),Z5832,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2945 57),(R Z4447 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4746 u76 76),Z35,Z35⟩,⟨(R Z1363 u28 28),(R Z5491 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,Z7020,Z2435,Z2435⟩,Z3445⟩,⟨⟨(R u7 Z340 7),(R Z4924 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1787 u36 36),(R (R Z5648 u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z7435,Z2652,Z2652⟩,Z3760⟩,⟨⟨(R u7 Z710 7),Z5042,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1990 7),Z5773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2838,(R Z4070 u96 96)⟩,⟨⟨(R u93 Z1051 93),Z5286,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z5856,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,(R u57 Z3032 57),Z4537⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4828 u76 76) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1559,(R Z5599 u96 96),Z1559,Z1559⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7210 u82 82),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4959 u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5722,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2677,(R Z7520 u82 82),Z2677,Z2677⟩,Z3823⟩,⟨⟨Z769,(R Z5211 u91 91),Z769,Z769⟩,⟨Z2044,Z5790,Z2044,Z2044⟩,Z2868,Z4213⟩,⟨⟨(R u30 Z1087 30),Z5304,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6723,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3231,Z4578⟩⟩,⟨⟨⟨Z269,(R Z4861 u76 76),Z269,Z269⟩,⟨(R u65 Z1692 65),(R (R Z5615 u96 96) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z7263,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4989 u96 96) u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1919 u69 69),(R Z5741 u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2748,Z7775,Z2748,Z2748⟩,Z3863⟩,⟨⟨(R u1 Z817 1),(R Z5241 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2071,(R Z5812 u124 124),Z2071,Z2071⟩,(R (R Z2904 u54 54) u64 64),(R Z4342 u91 91)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5439 u91 91) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2346 u125 125),Z6812,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3293 126),(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4729 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1215 84),(R Z5476 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2411,Z6934,Z2411,Z2411⟩,Z3376⟩,⟨⟨(R u71 Z327 71),(R (R Z4887 u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1746,(R (R Z5636 u96 96) u124 124),Z1746,Z1746⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7406 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3719⟩,⟨⟨Z652,Z5025,Z652,Z652⟩,⟨Z1966,Z5761,Z1966,Z1966⟩,(R u126 Z2818 126),(R Z4014 u76 76)⟩,⟨⟨(R u84 Z947 84),Z5272,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2119 121),(R Z5837 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121),(R Z4454 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4750 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1487 93),(R Z5496 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2440,Z7189,Z2440,Z2440⟩,Z3471⟩,⟨⟨(R u71 Z361 71),Z4929,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u100 Z1793 100),(R (R Z5652 u96 96) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2658,Z7453,Z2658,Z2658⟩,Z3775⟩,⟨⟨(R u71 Z733 71),Z5046,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1997 7),(R Z5777 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2852,Z4086⟩,⟨⟨(R u93 Z1060 93),(R Z5290 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2189,(R Z5860 u124 124),Z2189,Z2189⟩,(R u121 Z3056 121),Z4550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4833 u76 76) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1594 93),(R Z5603 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2487 108),Z7218,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3579⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4963 u91 91),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u100 Z2698 100),(R Z7543 u82 82),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3828⟩,⟨⟨Z775,(R Z5215 u91 91),Z775,Z775⟩,⟨(R Z2053 u36 36),Z5795,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2874,Z4221⟩,⟨⟨Z1106,(R Z5308 u124 124),Z1106,Z1106⟩,⟨(R (R Z2316 u46 46) u61 61),Z6763,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3242,Z4590⟩⟩,⟨⟨⟨Z287,(R Z4865 u76 76),Z287,Z287⟩,⟨(R u65 Z1700 65),(R Z5620 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z7273,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z5007,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1923 u69 69),(R Z5745 u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2758,Z7790,Z2758,Z2758⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R (R Z5245 u96 96) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2075 100),Z5817,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2914,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z1163 71),(R Z5454 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2382 126),Z6817,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3318,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4736 u76 76) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1227 84),(R Z5480 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2420,(R Z6957 u82 82),Z2420,Z2420⟩,Z3386⟩,⟨⟨(R u71 Z331 71),(R Z4891 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u100 Z1752 100),(R Z5640 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,Z7412,Z2620,Z2620⟩,Z3737⟩,⟨⟨(R u74 Z679 74),Z5032,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1973,Z5765,Z1973,Z1973⟩,Z2827,(R Z4030 u76 76)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5276,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2126 121),(R Z5841 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018,(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4776 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5501 u91 91) u124 124),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2446,Z7195,Z2446,Z2446⟩,Z3498⟩,⟨⟨(R u71 Z365 71),Z4933,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1805,Z5711,Z1805,Z1805⟩,⟨Z2662,Z7461,Z2662,Z2662⟩,Z3782⟩,⟨⟨(R u71 Z746 71),Z5050,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2016 71),(R Z5781 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2857,Z4103⟩,⟨⟨(R Z1072 u69 69),Z5295,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2214 u44 44),(R Z5866 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4562⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4837 u76 76) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u30 Z1609 30),(R Z5607 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u108 Z2499 108),Z7224,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3619⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4981 u96 96),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨(R u84 Z2705 84),Z7620,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3835⟩,⟨⟨Z788,(R Z5219 u91 91),Z788,Z788⟩,⟨Z2058,Z5802,Z2058,Z2058⟩,Z2878,Z4235⟩,⟨⟨(R Z1126 u94 94),(R Z5312 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2321 u61 61),Z6786,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3256,Z4603⟩⟩,⟨⟨⟨Z291,(R Z4869 u76 76),Z291,Z291⟩,⟨Z1706,(R Z5624 u96 96),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7285,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩,⟨⟨Z599,Z5011,Z599,Z599⟩,⟨Z1931,Z5749,Z1931,Z1931⟩,⟨(R Z2767 u125 125),Z7822,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3883⟩,⟨⟨Z883,Z5260,Z883,Z883⟩,⟨(R u57 Z2086 57),Z5823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2926,(R Z4431 u96 96)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5462 u91 91) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2390 126),Z6861,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3326,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4742 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1352,(R Z5485 u91 91),Z1352,Z1352⟩,⟨Z2429,Z6976,Z2429,Z2429⟩,Z3436⟩,⟨⟨(R u7 Z335 7),(R (R Z4899 u76 76) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1763,(R Z5644 u96 96),Z1763,Z1763⟩,⟨Z2634,Z7418,Z2634,Z2634⟩,Z3753⟩,⟨⟨(R u74 Z689 74),Z5038,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u7 Z1981 7),Z5769,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2831,(R Z4046 u76 76)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5282,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5850 u124 124),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u57 Z3022 57),Z4526⟩⟩,⟨⟨⟨Z88,(R (R (R Z4800 u76 76) u91 91) u96 96),Z88,Z88⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5505 u91 91),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2453,(R Z7202 u82 82),Z2453,Z2453⟩,Z3524⟩,⟨⟨Z386,(R (R Z4953 u91 91) u96 96),Z386,Z386⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5716,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2666,Z7469,Z2666,Z2666⟩,Z3803⟩,⟨⟨Z758,(R Z5054 u124 124),Z758,Z758⟩,⟨(R u71 Z2023 71),(R Z5786 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2862,(R Z4114 u124 124)⟩,⟨⟨Z1079,Z5299,Z1079,Z1079⟩,⟨(R u108 Z2269 108),(R Z5871 u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u126 Z3202 126),Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4856 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1659,(R Z5611 u96 96),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z7247,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨Z499,(R Z4985 u96 96),Z499,Z499⟩,⟨Z1905,Z5737,Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z7641,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5237 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z2067 100),Z5806,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2897,(R (R Z4318 u91 91) u96 96)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5435 u91 91) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,(R Z6798 u82 82),Z2339,Z2339⟩,(R Z3260 u125 125),Z4618⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4874 u76 76) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1729,(R Z5628 u96 96),Z1729,Z1729⟩,⟨Z2576,Z7302,Z2576,Z2576⟩,Z3707⟩,⟨⟨Z629,Z5016,Z629,Z629⟩,⟨(R (R Z1949 u46 46) u54 54),Z5753,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2803 126),(R Z3923 u96 96)⟩,⟨⟨Z917,Z5264,Z917,Z917⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2930,(R Z4439 u96 96)⟩,⟨⟨Z1182,(R Z5468 u91 91),Z1182,Z1182⟩,⟨Z2396,Z6909,Z2396,Z2396⟩,Z3341,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4714 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1205 u20 20),(R Z5473 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2405,Z6925,Z2405,Z2405⟩,Z3359⟩,⟨⟨(R u71 Z320 71),(R Z4883 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u100 Z1740 100),(R Z5633 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2607 u122 122),(R Z7402 u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3715⟩,⟨⟨(R u93 Z641 93),Z5022,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,(R u126 Z2813 126),(R Z3974 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5269,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2112 121),(R Z5833 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2946 57),(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4747 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1364 u28 28),(R (R Z5492 u91 91) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,Z7036,Z2437,Z2437⟩,Z3446⟩,⟨⟨(R u7 Z341 7),Z4926,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1788 u36 36),(R Z5649 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,Z7439,Z2655,Z2655⟩,Z3761⟩,⟨⟨(R u7 Z716 7),Z5043,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),Z5774,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2839,(R Z4071 u96 96)⟩,⟨⟨(R u93 Z1054 93),Z5287,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 (R u74 Z2166 74) 108),Z5857,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,(R u57 Z3033 57),Z4539⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4829 u76 76) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1560,(R Z5600 u96 96),Z1560,Z1560⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7213 u82 82),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4960 u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5723 u124 124),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2693,(R Z7534 u82 82),Z2693,Z2693⟩,Z3824⟩,⟨⟨Z770,(R Z5212 u91 91),Z770,Z770⟩,⟨Z2046,Z5792,Z2046,Z2046⟩,Z2869,Z4214⟩,⟨⟨Z1088,(R Z5305 u124 124),Z1088,Z1088⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,(R (R Z3232 u61 61) u64 64),Z4579⟩⟩,⟨⟨⟨Z270,(R Z4862 u76 76),Z270,Z270⟩,⟨(R u65 Z1694 65),(R Z5616 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z7266,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R Z541 u76 76),(R Z4990 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1920 u69 69),Z5742,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2749,Z7780,Z2749,Z2749⟩,Z3864⟩,⟨⟨(R u1 Z819 1),(R Z5242 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2072,Z5813,Z2072,Z2072⟩,Z2907,(R Z4346 u91 91)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5440 u91 91) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),Z6813,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3304 126),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4730 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1220 84),(R Z5477 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2412,Z6941,Z2412,Z2412⟩,Z3382⟩,⟨⟨(R u71 Z328 71),(R Z4888 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u100 Z1749 100),(R Z5637 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7408 u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3722⟩,⟨⟨Z654,Z5026,Z654,Z654⟩,⟨Z1968,Z5762,Z1968,Z1968⟩,Z2821,(R Z4018 u76 76)⟩,⟨⟨(R u84 Z950 84),Z5273,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2121 121),Z5838,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121),(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4771 u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5497 u91 91) u124 124),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2441,Z7191,Z2441,Z2441⟩,Z3488⟩,⟨⟨(R u71 Z362 71),Z4930,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u100 Z1794 100),Z5708,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2659,Z7456,Z2659,Z2659⟩,Z3776⟩,⟨⟨(R u71 Z739 71),Z5047,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2007 71),Z5778,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2853,Z4094⟩,⟨⟨Z1062,Z5291,Z1062,Z1062⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,(R u121 Z3058 121),Z4553⟩⟩,⟨⟨⟨Z141,(R (R Z4834 u76 76) u96 96),Z141,Z141⟩,⟨(R u93 Z1595 93),(R Z5604 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2491 108),Z7219,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3599⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4964 u91 91) u124 124),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1879,Z5729,Z1879,Z1879⟩,⟨(R u84 Z2699 84),Z7612,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3829⟩,⟨⟨Z776,(R Z5216 u91 91),Z776,Z776⟩,⟨(R Z2055 u36 36),Z5796,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2875,Z4222⟩,⟨⟨Z1112,Z5309,Z1112,Z1112⟩,⟨(R (R Z2318 u46 46) u61 61),Z6780,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3245,Z4594⟩⟩,⟨⟨⟨Z288,(R (R Z4866 u76 76) u124 124),Z288,Z288⟩,⟨(R u65 Z1701 65),(R Z5621 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z7277,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z5008,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨Z2761,Z7795,Z2761,Z2761⟩,Z3880⟩,⟨⟨(R u65 Z856 65),(R Z5246 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,Z2920,(R Z4426 u96 96)⟩,⟨⟨(R u71 Z1165 71),(R Z5456 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2384 126),Z6851,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3319,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4738 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1232 u96 96),(R Z5481 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2423,Z6964,Z2423,Z2423⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R (R Z4892 u76 76) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u100 Z1754 100),(R (R Z5641 u96 96) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7415,Z2623,Z2623⟩,Z3738⟩,⟨⟨Z680,(R Z5034 u124 124),Z680,Z680⟩,⟨Z1974,(R Z5766 u124 124),Z1974,Z1974⟩,Z2828,(R Z4031 u76 76)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z5277,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u121 Z2128 121),Z5842,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3019 57),(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4778 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5502 u91 91),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2449,Z7196,Z2449,Z2449⟩,Z3500⟩,⟨⟨(R u71 Z368 71),Z4934,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1817,Z5712,Z1817,Z1817⟩,⟨Z2663,Z7463,Z2663,Z2663⟩,Z3784⟩,⟨⟨(R u71 Z748 71),Z5051,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2018 71),Z5783,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2858,Z4105⟩,⟨⟨Z1076,(R Z5296 u124 124),Z1076,Z1076⟩,⟨(R u108 Z2217 108),Z5867,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4565⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4849 u76 76),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1614,(R Z5608 u96 96),Z1614,Z1614⟩,⟨Z2504,Z7225,Z2504,Z2504⟩,Z3620⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4982 u96 96),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1899,Z5734,Z1899,Z1899⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7622,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3840⟩,⟨⟨Z799,(R (R Z5220 u91 91) u124 124),Z799,Z799⟩,⟨Z2059,Z5803,Z2059,Z2059⟩,Z2884,Z4238⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5432 u91 91) u96 96),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2325,Z6791,Z2325,Z2325⟩,Z3257,Z4607⟩⟩,⟨⟨⟨Z292,(R Z4870 u76 76),Z292,Z292⟩,⟨Z1712,(R Z5625 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7286,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩,⟨⟨(R Z620 u29 29),Z5012,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1937,(R Z5750 u124 124),Z1937,Z1937⟩,⟨(R Z2769 u125 125),Z7834,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3884⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5261,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u57 Z2089 57),Z5824,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2927,(R Z4434 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z5465 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3335,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4743 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,(R (R Z5486 u91 91) u124 124),Z1355,Z1355⟩,⟨Z2430,Z6980,Z2430,Z2430⟩,Z3437⟩,⟨⟨(R u7 Z337 7),(R (R Z4901 u76 76) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1765,(R (R Z5645 u96 96) u124 124),Z1765,Z1765⟩,⟨Z2635,Z7420,Z2635,Z2635⟩,Z3754⟩,⟨⟨(R u74 Z696 74),Z5039,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u7 Z1984 7),Z5770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2832,Z4053⟩,⟨⟨(R u84 (R Z1019 u82 82) 84),(R Z5283 u124 124),(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z5853,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,(R u57 Z3029 57),Z4529⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4810 u76 76) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R Z5506 u91 91) u124 124),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2454,(R Z7206 u82 82),Z2454,Z2454⟩,Z3525⟩,⟨⟨(R u1 Z398 1),(R Z4955 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5719,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2667,Z7474,Z2667,Z2667⟩,Z3805⟩,⟨⟨Z759,Z5055,Z759,Z759⟩,⟨Z2024,Z5787,Z2024,Z2024⟩,Z2863,Z4118⟩,⟨⟨(R u30 Z1081 30),(R Z5301 u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5872 u124 124),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u126 Z3207 126),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4857 u76 76) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1663 1),(R Z5612 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z7257,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨Z500,(R Z4986 u96 96),Z500,Z500⟩,⟨Z1908,Z5738,Z1908,Z1908⟩,⟨(R (R Z2741 u54 54) u61 61),Z7709,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5238 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z2068 100),Z5807,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2899 u54 54) u64 64),(R Z4330 u91 91)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5436 u91 91) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2342 u125 125),Z6807,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3261 u125 125),Z4622⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4875 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1732,(R Z5629 u96 96),Z1732,Z1732⟩,⟨(R (R Z2581 u54 54) u58 58),Z7325,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R u93 Z631 93),Z5017,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5754,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z2806 126),Z3935⟩,⟨⟨Z930,Z5265,Z930,Z930⟩,⟨(R u57 Z2097 57),Z5828,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2939 57),(R Z4442 u96 96)⟩,⟨⟨Z1191,(R Z5469 u91 91),Z1191,Z1191⟩,⟨Z2401,Z6910,Z2401,Z2401⟩,Z3351,(R Z4702 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4722 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1209 84),(R Z5474 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2407,Z6929,Z2407,Z2407⟩,Z3372⟩,⟨⟨(R u71 Z321 71),(R Z4884 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u100 Z1741 100),(R Z5634 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z7403 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3716⟩,⟨⟨(R u93 Z644 93),Z5023,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1960,(R Z5759 u124 124),Z1960,Z1960⟩,(R u126 Z2815 126),(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R Z941 u20 20),Z5270,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2115 121),Z5834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2947 57),(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4748 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1365 u28 28),(R Z5494 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,Z7181,Z2438,Z2438⟩,Z3449⟩,⟨⟨(R u7 Z343 7),Z4927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1789 u36 36),(R (R Z5650 u96 96) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,Z7442,Z2656,Z2656⟩,Z3762⟩,⟨⟨(R u7 Z723 7),Z5044,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1995 7),Z5775,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2843,Z4081⟩,⟨⟨Z1056,Z5288,Z1056,Z1056⟩,⟨(R u108 (R u74 Z2175 74) 108),(R Z5858 u124 124),(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,(R u57 Z3034 57),Z4541⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4830 u76 76) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1571,(R Z5601 u96 96),Z1571,Z1571⟩,⟨(R u108 Z2485 108),(R Z7214 u82 82),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3574⟩,⟨⟨(R u65 Z424 65),(R Z4961 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5724,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 Z2695 100),(R Z7537 u82 82),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3826⟩,⟨⟨Z771,(R Z5213 u91 91),Z771,Z771⟩,⟨Z2050,Z5793,Z2050,Z2050⟩,Z2872,Z4215⟩,⟨⟨(R u30 Z1093 30),Z5306,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2306,Z6755,Z2306,Z2306⟩,(R (R Z3233 u61 61) u64 64),(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z272,(R Z4863 u76 76),Z272,Z272⟩,⟨(R u65 Z1695 65),(R Z5617 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z7267,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5003,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1921 u69 69),Z5743,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2755,Z7785,Z2755,Z2755⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5243 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z2073 100),(R Z5814 u124 124),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2908,(R Z4350 u91 91)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),Z6815,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R Z3315 u96 96) u124 124),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4731 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1221 84),(R Z5478 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2413,Z6944,Z2413,Z2413⟩,Z3384⟩,⟨⟨(R u71 Z329 71),(R Z4889 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u100 Z1750 100),(R Z5638 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,(R Z7409 u82 82),Z2613,Z2613⟩,Z3733⟩,⟨⟨(R u30 Z666 30),(R Z5027 u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1971,Z5763,Z1971,Z1971⟩,Z2825,(R Z4022 u76 76)⟩,⟨⟨(R Z969 u91 91),Z5274,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2123 121),Z5839,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121),(R Z4458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4773 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5499 u91 91),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2443,Z7193,Z2443,Z2443⟩,Z3489⟩,⟨⟨(R u71 Z363 71),Z4931,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u100 Z1797 100),Z5709,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,Z7459,Z2660,Z2660⟩,Z3778⟩,⟨⟨(R u71 Z742 71),Z5048,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2012 71),Z5779,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2855,Z4099⟩,⟨⟨(R u93 Z1064 93),Z5292,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2212 u44 44),(R Z5862 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3069 u91 91) u124 124),Z4554⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4835 u76 76) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5605 u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u108 Z2497 108),Z7220,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3602⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4965 u91 91),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1885,(R Z5730 u124 124),Z1885,Z1885⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7613,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3830⟩,⟨⟨Z777,(R Z5217 u91 91),Z777,Z777⟩,⟨(R Z2056 u36 36),Z5798,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2876,Z4223⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5310 u124 124),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6782,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3246,Z4598⟩⟩,⟨⟨⟨Z289,(R Z4867 u76 76),Z289,Z289⟩,⟨(R u65 Z1703 65),(R Z5622 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7278,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5009,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1925,Z5747,Z1925,Z1925⟩,⟨Z2764,Z7815,Z2764,Z2764⟩,Z3881⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5258,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z2080,Z5819,Z2080,Z2080⟩,Z2924,(R Z4429 u96 96)⟩,⟨⟨(R u71 Z1167 71),(R Z5457 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2386 126),Z6854,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3321,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4740 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1250 57),(R Z5482 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2425,Z6968,Z2425,Z2425⟩,Z3433⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4895 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1755,(R Z5642 u96 96),Z1755,Z1755⟩,⟨Z2629,Z7416,Z2629,Z2629⟩,Z3739⟩,⟨⟨(R u74 Z683 74),Z5036,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1975,Z5767,Z1975,Z1975⟩,Z2829,(R Z4038 u76 76)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z5279,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2131,Z5844,Z2131,Z2131⟩,(R u57 Z3020 57),(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4782 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5503 u91 91),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2451,Z7200,Z2451,Z2451⟩,Z3505⟩,⟨⟨(R u71 Z369 71),(R Z4935 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5713,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2664,Z7465,Z2664,Z2664⟩,Z3787⟩,⟨⟨(R u71 Z749 71),(R Z5052 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2019 71),(R Z5784 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2859,Z4107⟩,⟨⟨Z1077,Z5297,Z1077,Z1077⟩,⟨(R u108 Z2220 108),(R Z5868 u124 124),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4853 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1620 30),(R Z5609 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,Z7231,Z2507,Z2507⟩,Z3632⟩,⟨⟨Z493,(R Z4983 u96 96),Z493,Z493⟩,⟨Z1902,Z5735,Z1902,Z1902⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7624,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,Z3854⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5221 u91 91),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z2061 100),Z5804,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2885,Z4242⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5433 u91 91) u96 96),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2334,Z6792,Z2334,Z2334⟩,(R Z3258 u125 125),Z4610⟩⟩,⟨⟨⟨Z293,(R Z4872 u76 76),Z293,Z293⟩,⟨Z1718,(R Z5626 u96 96),Z1718,Z1718⟩,⟨Z2556,Z7290,Z2556,Z2556⟩,Z3694⟩,⟨⟨Z621,Z5014,Z621,Z621⟩,⟨(R (R Z1945 u46 46) u54 54),Z5751,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2770 u125 125),Z3885⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5262,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u57 Z2091 57),Z5825,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2928,(R Z4437 u96 96)⟩,⟨⟨(R u71 Z1174 71),(R Z5466 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2393 126),(R Z6903 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3337,(R Z4686 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4744 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,(R Z5487 u91 91),Z1358,Z1358⟩,⟨Z2431,Z6990,Z2431,Z2431⟩,Z3439⟩,⟨⟨(R u7 Z338 7),(R (R Z4903 u76 76) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1779,(R Z5646 u96 96),Z1779,Z1779⟩,⟨Z2637,Z7421,Z2637,Z2637⟩,Z3756⟩,⟨⟨(R Z702 u94 94),(R Z5040 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2836,Z4055⟩,⟨⟨Z1023,Z5284,Z1023,Z1023⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z5854,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,(R u57 Z3030 57),Z4534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,(R (R Z5508 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2463,(R Z7208 u82 82),Z2463,Z2463⟩,Z3545⟩,⟨⟨(R u1 Z402 1),(R Z4956 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5720,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2668,Z7482,Z2668,Z2668⟩,Z3806⟩,⟨⟨Z764,(R Z5056 u124 124),Z764,Z764⟩,⟨Z2030,(R Z5788 u124 124),Z2030,Z2030⟩,Z2864,(R Z4202 u96 96)⟩,⟨⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6718,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4574⟩⟩,⟨⟨⟨Z267,(R Z4859 u76 76),Z267,Z267⟩,⟨(R u1 Z1666 1),(R Z5613 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z7258,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨Z503,(R Z4987 u96 96),Z503,Z503⟩,⟨Z1909,Z5739,Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z7771,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩,⟨⟨Z811,(R Z5239 u96 96),Z811,Z811⟩,⟨(R u100 Z2069 100),Z5808,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z2900 u54 54) u64 64),(R Z4334 u91 91)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5437 u91 91) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2344 u125 125),Z6810,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z3263 u125 125),Z4630⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4876 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1734 u36 36),(R (R Z5630 u96 96) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7329,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3710⟩,⟨⟨(R u93 Z635 93),Z5018,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1952,Z5755,Z1952,Z1952⟩,(R u126 Z2807 126),Z3939⟩,⟨⟨Z932,(R Z5266 u124 124),Z932,Z932⟩,⟨(R u57 Z2099 57),Z5829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2940 57),(R Z4445 u96 96)⟩,⟨⟨Z1197,(R Z5470 u91 91),Z1197,Z1197⟩,⟨Z2402,Z6911,Z2402,Z2402⟩,Z3352,(R Z4703 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25119 ok25119)
