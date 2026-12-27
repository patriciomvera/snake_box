import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s31234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060122648) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 1008900882584829996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893214411) (lf 1103512761730449446) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248842) (lf 6272586621870053474326) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 13490069641) (lf 9329164340) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 981886981401952314) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 855768597501820954) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 8456699915) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 8855446078252865290324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 999873891047030792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 8781559997477323096102) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 123153356161048) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1103486371437723656) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 7453367388276404027404) (lf 6913024067) (lf 6913024067)) (lf 3195211))) (node (node (node (lf 1597573) (lf 126452897726488) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 109959216431156) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1103492972131467326) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 738672808166719510) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017453136196747268) (lf 963880280480464968) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745452199) (lf 8855392028460266979400) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8781343808202534502408) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 765699903489130528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 837764092583575576) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 8855446079352376918102) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275530) (lf 8781316788803793485836) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 93465468403754) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 954848888547098652) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1103464382010146836) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 6493929535256949604372) (lf 125909316706469) (lf 125909316706469)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 125352782102580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 134703731245130) (lf 1695947) (lf 1695947)) (node (lf 7584161841) (lf 891795195497594902) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187979) (lf 116557293224020) (lf 1187979) (lf 1187979)) (node (lf 1450157) (lf 1035937873511891016) (lf 1450157) (lf 1450157)) (node (lf 52232775721031) (lf 6494001586253917896712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7010528450110397169700) (lf 3514795) (lf 3514795))) (node (node (lf 14362534022) (lf 8456159256) (lf 14362534022) (lf 14362534022)) (node (lf 1548465) (lf 1026940569861783642) (lf 1548465) (lf 1548465)) (node (lf 15101305045) (lf 6272613637970259607564) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 891817185730150462) (lf 3260721) (lf 3260721))) (node (node (lf 4228112407) (lf 981870488727535644) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 1103473178237517846) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 6493974571253223391252) (lf 135805726941383) (lf 135805726941383)) (lf 3457381))) (node (node (node (lf 1105927) (lf 1008900883859898412) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 123153356161078) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101173961) (lf 630578720528236552) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 123154363039840) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 1026932873683042380) (lf 169328347856916) (lf 169328347856916)) (node (lf 999917328870719638) (lf 855758701897170952) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260687) (lf 999889283538681892) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1026937269984591896) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1035953266674679908) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 7010528436916257636364) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 1071965570348023878) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 94566053478444) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 134700912672800) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 7010555462912068419604) (lf 66528037642341) (lf 66528037642341)) (lf 3539315)))) (node (node (node (node (lf 548869) (lf 102263641554968) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1035922480349102124) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 1103492970789290026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 693636812966674454) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 221195) (lf 123154631229494) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1026922978078392378) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7453160220494521352200) (lf 6107619411) (lf 6107619411)) (node (lf 16577773782) (lf 7453376403172240179226) (lf 16577773782) (lf 16577773782))) (node (node (lf 14161207443) (lf 85765531074584) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 8855464092651374805076) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 5903624713299868942348) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 7453277332776530870314) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 125352379449368) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377215173) (lf 134699301928968) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 7453376395475658784780) (lf 15369789603) (lf 15369789603)) (lf 3440973))) (node (node (node (lf 1204363) (lf 9060679704) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 963886874261880884) (lf 1368229) (lf 1368229)) (node (lf 14832738445) (lf 1103490773510832196) (lf 14832738445) (lf 14832738445)) (node (lf 110621361578709332299202606) (lf 7453250300183650320406) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7526974222789667537028) (lf 109960491892808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8855401035659521736776) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 7305631303900850290696) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040481) (lf 855771896036704288) (lf 1040481) (lf 1040481))) (node (node (lf 116558232961156) (lf 1008900880973791256) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 1026938370838528086) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 6493929530858903093260) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 7453367408067613327408) (lf 3326247) (lf 3326247))) (node (node (lf 8117288054694580748428) (lf 7822257242551085383708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151028807) (lf 1103475377126588436) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 675621313871790100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 1035913685262712860) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 131949449314356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 134706147213400) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990128) (lf 8191264178321450680342) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 109959619477576) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 747672311913824264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 765702103586127908) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 102263037575192) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222547104) (lf 1080983765792981082) (lf 104466222547104) (lf 104466222547104)) (node (lf 14832803997) (lf 720652912099065868) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 909831585313407038) (lf 3424565) (lf 3424565))) (node (node (lf 18143888220177) (lf 1008892086894460956) (lf 18143888220177) (lf 18143888220177)) (node (lf 8486430125394151096454) (lf 1103492969447112726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 7453205263087864905748) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309929))) (node (node (node (lf 581639) (lf 94567329103916) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 125352379449398) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101173905) (lf 5903624711100845686792) (lf 15101173905) (lf 15101173905)) (node (lf 1859763) (lf 7305658335394219212826) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 125353654681700) (lf 1187981) (lf 1187981)) (node (lf 34638307680295) (lf 1080976068808933452) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 882780300735184904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 7453250308979743342630) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 116556688949272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 125352782266468) (lf 42336097181763) (lf 42336097181763)) (node (lf 123160269373646) (lf 765688909446594572) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 111057654448202) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1103490771363348516) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960349040712) (lf 7305793440084505690132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 94566456688684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199564) (lf 1103489672657010736) (lf 182524098199564) (lf 182524098199564)) (node (lf 1941677) (lf 7010483406417541988374) (lf 1941677) (lf 1941677))) (node (node (lf 1269899) (lf 954865384912748602) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1080966173606936634) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 8781325793804024987656) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 8191264180520473935898) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 954848888546885656) (lf 1220629) (lf 1220629)) (node (lf 855787295844155546) (lf 1035944470581657684) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426767385) (lf 6493920523659648335884) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 7453340383171314171946) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 131949449314328) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 1103463281961631756) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 909804097522712588) (lf 1859779) (lf 1859779)) (lf 3440975))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 1597587) (lf 1597587)) (node (lf 1368201) (lf 116556688949300) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 134703328591940) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 792716003695263766) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 139275) (lf 112158239719435) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 981894678385999944) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 6125057697579801018376) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 891800694129475616) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 116553870114840) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325103) (lf 1080981566367072342) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 8191029985643268849676) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 891809490222497840) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615890572) (lf 918820094346887196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687883331) (lf 1103490770289606676) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 6125012668180596998164) (lf 61029942616135) (lf 61029942616135)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 85771236130844) (lf 11074084997) (lf 11074084997)) (node (lf 12550791339) (lf 109959216431158) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 1071939182068957206) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 117657073287254) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 954875279242330188) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 765686709349597192) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 792723700276658212) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 1026930672914726936) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033746499) (lf 1026943868396666976) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 738667310608580620) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 891820484265033796) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 1026906485403975708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 1103492969715548186) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 7453223277486374420500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309935))) (node (node (node (lf 1630343) (lf 116557292929076) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 126452293746742) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174882961) (lf 7453151213295266594824) (lf 16174882961) (lf 16174882961)) (node (lf 2007253) (lf 7305676349792728727578) (lf 2007253) (lf 2007253))) (node (node (lf 1319057) (lf 126452293746699) (lf 1319057) (lf 1319057)) (node (lf 65424633159703) (lf 8412679184486756958292) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 891787499989942280) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 7453367402570055188518) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 1080981565829988376) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 131949852033136) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 7453277316283856453644) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 11476983971) (lf 918828890037256236) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 1103512761596231716) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960227) (lf 891794097059708948) (lf 16040960227) (lf 16040960227)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 123154362794008) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 954865381221548084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738507) (lf 1103503966308384816) (lf 14832738507) (lf 14832738507)) (node (lf 15906676941) (lf 6272631657866327261206) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 1008908580441292858) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 918844283602698312) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7305604282303086018568) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 7453223284083444187168) (lf 1810621) (lf 1810621))) (node (node (lf 29139004465157) (lf 1035913683047514136) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685107373) (lf 116556689244244) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297449857048) (lf 7453151215494289850380) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293473) (lf 891806190613872682) (lf 3293473) (lf 3293473))) (node (node (lf 121506572230797) (lf 774704906270769180) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 1103490769752735756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339076) (lf 1071933684510818316) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473749))) (node (node (node (lf 872488965) (lf 954848891969896476) (lf 872488965) (lf 872488965)) (node (lf 1450121) (lf 123153758814260) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 1103503967784779846) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 7305793441184017317910) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 963886877818667092) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 8855464086054305038408) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 738665111585325064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1071944679627096096) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 131948911951896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819341473) (lf 1008926171352268890) (lf 12819341473) (lf 12819341473)) (node (lf 15101305051) (lf 6493947545257412608012) (lf 15101305051) (lf 15101305051)) (node (lf 3506477) (lf 96764003287088) (lf 3506477) (lf 3506477))) (node (node (lf 6375612447) (lf 954848890963263516) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 134700107366420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 954857688331354156) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 116556688949302) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 6272523563778688778248) (lf 16174932173) (lf 16174932173)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 1035951068926492768) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1008918475173527628) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 792708307113869320) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 891802892078989348) (lf 3293453) (lf 3293453))) (node (node (lf 10330573011789929414664) (lf 109959619084312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713411) (lf 1080987063925211232) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 7305658327697637818380) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 909835982286176326) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 1080949680529866780) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 1103489671583268896) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 7010528441314304147476) (lf 57731273498697) (lf 57731273498697)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 131948911951883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 900822188109135930) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080977173958426768) (lf 5903633718300100444168) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8121147447) (lf 7453277323980437848090) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 131950456062064) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 963886876946251860) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 8781559980984648679432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 891803992664358950) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 119854821228568) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926681115941660810297348) (lf 1103469878763061256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 7453340366678639755276) (lf 15101304993) (lf 15101304993)) (lf 3293511)) (node (node (lf 1351717) (lf 954857687056285740) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1103490771497566246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 81370840498196) (lf 16040878283) (lf 16040878283)) (lf 85770966892568))))) (node (node (node (node (node (lf 90117) (lf 9328558104) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 1008900882987483180) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980291) (lf 1103478677137915946) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 7305604289999667413014) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 900799099506311300) (lf 102263909990454) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1008908579166224442) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 7010438362724686807048) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7305793443383040573466) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 9329164408) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 1008922872817385556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332377) (lf 1071931485487693832) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 91266445148198) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 123153758814232) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 882782498684698636) (lf 15504023779) (lf 15504023779)) (lf 3244363))) (node (node (node (lf 1204359) (lf 126453166161944) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 109959619084340) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 134702925807678) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574799) (lf 7453232285785140805654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293082253) (lf 963880280748900424) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 954873080219074632) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 6051252706886319079432) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884494345342271550) (lf 7453277327278972731424) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108525670533) (lf 900814488306286616) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1008923972329013334) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 5682272791614206427148) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 1071950177185234986) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 1008892084880850972) (lf 103914386137229) (lf 103914386137229)) (node (lf 43435608825923) (lf 1103469879568367636) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307497435301) (lf 7010438369321756573716) (lf 130307497435301) (lf 130307497435301)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 1008892087766876188) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 1080990361923141684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695943) (lf 1103512764146368586) (lf 1695943) (lf 1695943)) (node (lf 16175194349) (lf 8191246163922941165590) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187975) (lf 116556286296075) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1035937873914544200) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 7305658325498614562824) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 7305676355290286866468) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 954865381221548056) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548449) (lf 1026940570264436826) (lf 1548449) (lf 1548449)) (node (lf 15101305037) (lf 7010483400919983849484) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 891817186803892286) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 1103478675795738646) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 7010483405318030360596) (lf 135805726941351) (lf 135805726941351)) (lf 3506533))) (node (node (node (lf 73735) (lf 1035922481355735084) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 123153758814262) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174915785) (lf 630578721601978376) (lf 16174915785) (lf 16174915785)) (node (lf 2023635) (lf 7305649328194964455450) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 123153758814219) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 8855473095452583051340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 855758702970912776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 90166933520420) (lf 3293455) (lf 3293455))) (node (node (lf 32437673615379) (lf 1035944469373550616) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161633475) (lf 1035953267077333092) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 7305676342096147333132) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162431) (lf 999907975907491910) (lf 3162431) (lf 3162431))) (node (node (lf 2885984291) (lf 94566456131628) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1103475378200330276) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 7453277320681902964756) (lf 62129454227529) (lf 62129454227529)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 102263909990424) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1035922480751755308) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 134701583630378) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 6051252714582900473878) (lf 1974509) (lf 1974509))) (node (node (lf 352267) (lf 8053506059) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1035930176930496570) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 675614716802023432) (lf 5839151171) (lf 5839151171)) (node (lf 8121032793) (lf 891797394520850458) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013756563) (lf 837755296490422296) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1026937271326900308) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 792726998811541546) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 125352782102552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1103503963624030216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892579) (lf 891789697939456012) (lf 1892579) (lf 1892579)) (lf 3457357))) (node (node (node (lf 1335435) (lf 9329115160) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 1008922871206674484) (lf 11208532105) (lf 11208532105)) (node (lf 15906480269) (lf 1103492972534120516) (lf 15906480269) (lf 15906480269)) (node (lf 16175194343) (lf 765694405930991638) (lf 16175194343) (lf 16175194343))) (node (node (lf 7527046280383705464964) (lf 109960223506504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 963880279473832008) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 7453205256490795139080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991345) (lf 882793493800976416) (lf 991345) (lf 991345))) (node (node (lf 954848892909928580) (lf 94566053412888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705567) (lf 1026938371241181270) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066907) (lf 7305586270103599759372) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 882802289893998640) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939732) (lf 900805695434719260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687899719) (lf 1103478675661520916) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 675621314945531924) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 1080949681804935196) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 131949851967540) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 134705073422430) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 909809595080851478) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1008923973604081750) (lf 1695883) (lf 1695883)) (node (lf 1450129) (lf 7896161338824648720460) (lf 1450129) (lf 1450129)) (node (lf 103367511432038939215151126) (lf 6494019600652427411464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 8781415881189735350308) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 954873077803057176) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 119855224127578) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 6272631652368769122316) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 8781560010671462629438) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777241) (lf 8486529180390187106332) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 134700241453078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846502) (lf 720657310145576980) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342697))) (node (node (node (lf 1122439) (lf 94566456066059) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 125352782102582) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174915729) (lf 6493920521460625080328) (lf 16174915729) (lf 16174915729)) (node (lf 1728691) (lf 7453232287984164061210) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 125352782102539) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 1080976069211586636) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 7453376393276635529224) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 1008923970718318616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 1080990362460094566) (lf 46734412128323) (lf 46734412128323)) (node (lf 123160269340878) (lf 8781415867995595816972) (lf 123160269340878) (lf 123160269340878)) (node (lf 3547567) (lf 1071967769371279434) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1103492970386636836) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 882786896731209748) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 116557561364504) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 116553870131252) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 1103490772168654896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 7453205264187376533526) (lf 16175177957) (lf 16175177957))) (node (node (lf 1400971) (lf 963872583899070522) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 102263038083130) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 5903651732698609958920) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 909811794104107034) (lf 2007229) (lf 2007229))) (node (node (lf 29139004497941) (lf 963856087935844376) (lf 29139004497941) (lf 29139004497941)) (node (lf 846779546229620890) (lf 1035944470984310868) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103971162662587912732344344) (lf 7010429357724455305228) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211553) (lf 7453367404769078444074) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 131949851967512) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182341) (lf 1103472078054785036) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 8781559983183671934988) (lf 1859747) (lf 1859747)) (lf 3375445))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 117655797940276) (lf 1450149) (lf 1450149)) (node (lf 5302214727) (lf 1103512763743715396) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 7305766419586253045782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 112159515148364) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 1008916275747618888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098999269653364932) (lf 6272631650169745866760) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 909815091565248544) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 117653515960344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819316910) (lf 1080981566769725526) (lf 12819316910) (lf 12819316910)) (node (lf 999920078253801626) (lf 5903651734897633214476) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 909823887658270768) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 7896161312436369653788) (lf 2214846491) (lf 2214846491)) (node (lf 56630687948871) (lf 1103492969312894996) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 6272586620770541846548) (lf 61029942616103) (lf 61029942616103)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 94567328546860) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 109959619084342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 5682227753418909384712) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 6051252716781923729434) (lf 811059) (lf 811059))) (node (node (lf 927837190414745734) (lf 119854821228555) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 8265105227498765598796) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 765686710423339016) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 7453340379872779288612) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 1035937872303685656) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644392003) (lf 1026943868799320160) (lf 6644392003) (lf 6644392003)) (node (lf 69825498701915) (lf 738667311682322444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 891820485338775620) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884619280) (lf 8855473069064303984668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964805) (lf 134700510019610) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 6272640663966070390804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703))) (node (node (node (lf 1122313) (lf 116557561364532) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 131949449314358) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079569) (lf 666607517547266056) (lf 16175079569) (lf 16175079569)) (node (lf 8523817079) (lf 7453250302382673575962) (lf 8523817079) (lf 8523817079))) (node (node (lf 1450129) (lf 131950456012912) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 8486466160781729382484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 909801897425715208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 882796792335859750) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 117655797940248) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 1103458883646619656) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 792710506137124876) (lf 6510338081) (lf 6510338081)) (lf 3211591)) (node (node (lf 12013854883) (lf 918828890439909420) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103478676869480486) (lf 1663051) (lf 1663051)) (node (lf 16040960203) (lf 909808494495481876) (lf 16040960203) (lf 16040960203)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 125351036649479) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 102262634922036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480331) (lf 134701986414640) (lf 15906480331) (lf 15906480331)) (node (lf 15906676909) (lf 6493992586751244533782) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 1080966174479351866) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 7896161336625625464904) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7453178234893030866952) (lf 14430134419) (lf 14430134419)) (node (lf 134156258083004) (lf 738678305724858400) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 46732801187861) (lf 1080949679992307736) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 8412697199984778100822) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 666609716570521612) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 909820589123387434) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 1026906483658752028) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 1103492968776024076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339044) (lf 5682272796012252938260) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 954848892238331932) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 1035953265466703924) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 134703462809670) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 981901276059746388) (lf 647199) (lf 647199)) (node (lf 1450159) (lf 1026930674257133640) (lf 1450159) (lf 1450159)) (node (lf 1098999269653250196) (lf 8191093033839028895752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 6272640672762163413028) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 8053489688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564849) (lf 1008926171754922074) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 1071953475720118320) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 954848891365916700) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1103512760522489876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 693635712381304852) (lf 131407143526599) (lf 131407143526599)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 963864887317676076) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1026938369496236086) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101190345) (lf 7231754255613330292744) (lf 15101190345) (lf 15101190345)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 123154362990688) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8486529206778466173004) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 792708308187611144) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 891802893152731172) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421438472) (lf 112158239719448) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 1080987064327864416) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 7453232280287582666764) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 909835983359918150) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 1080949680932519964) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 1103490771094913056) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 7305676346494193844244) (lf 66528037642343) (lf 66528037642343)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 8053489675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 900822188511789114) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069697327248) (lf 6051207670890045292552) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8523800679) (lf 792718202718519322) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 131949851967499) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 981901275053113428) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 999873890375893000) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408153) (lf 909818390100131878) (lf 3408153) (lf 3408153))) (node (node (lf 981886983751221386) (lf 1026943867054456856) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115943860034904068) (lf 1103472077786349576) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709958095008) (lf 855760900920426508) (lf 123709958095008) (lf 123709958095008)) (lf 3342663)) (node (node (lf 29140078338083) (lf 8412679162496524402732) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175202411205714526218) (lf 1103492970520854566) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 1071938082557329428) (lf 16040878251) (lf 16040878251)) (lf 85771235328024))))) (node (node (node (node (node (lf 155653) (lf 9060139032) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 1026915281094344748) (lf 11611185315) (lf 11611185315)) (node (lf 14698520779) (lf 1103486373719425066) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 7453178242589612261398) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1138699) (lf 112159514787894) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1008908579568877626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 7231799291609604079624) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7453367395972985421850) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 774704900767711256) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1008922873220038740) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865737) (lf 5534689831825006821388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 7010555475006696325162) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1035953265466703896) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 1103490769484300296) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876195) (lf 8191237151226128269324) (lf 1876195) (lf 1876195)) (lf 3342667))) (node (node (node (lf 1335431) (lf 131948911722503) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 112158239719476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480325) (lf 1103503967247908926) (lf 15906480325) (lf 15906480325)) (node (lf 13503521126143398363182) (lf 747680007421476886) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552966797) (lf 1008916276754251848) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 954873080621727816) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 6493974564656153624584) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040505) (lf 792721501253402656) (lf 1040505) (lf 1040505))) (node (node (lf 85771907383428) (lf 954857684640038936) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576148527) (lf 8486529212276024311894) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558295504352788506) (lf 6051207673089068548108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7453340386469849055280) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 85769960472604) (lf 121506572181645) (lf 121506572181645)) (node (lf 56629748359235) (lf 1103472078591655956) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099008066820260036) (lf 7305586274501646270484) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1026906486007955484) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702001000833034) (lf 126451891093556) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1827023) (lf 134705073340504) (lf 1827023) (lf 1827023)) (node (lf 16175194289) (lf 891795196571336726) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 116557561659476) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 1080973869785677896) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 7453232278088559411208) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1008908577555300376) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685025441) (lf 1035947769116541018) (lf 12685025441) (lf 12685025441)) (node (lf 15101304989) (lf 7305631306099873546252) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 909831584239665214) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 8855446047466539712540) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 1103489670912180246) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1035953265466703926) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758963857) (lf 5534689829625983565832) (lf 13758963857) (lf 13758963857)) (node (lf 2023603) (lf 7453223280784909303834) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 1080989262411497483) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 1035940072535146572) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108003719927611542) (lf 7305793433487435923464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326223) (lf 1071946878650351652) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 1080980466318344216) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1080989262948466788) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973774) (lf 7453250294686092181516) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211583) (lf 1071965570348154950) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 94566053494828) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1103478676735262756) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 792714904183635988) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 109960223064088) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 1080958476622889004) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 134701583761450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 6272613643467817746454) (lf 1941733) (lf 1941733))) (node (node (lf 614411) (lf 9329115190) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1035930177333149754) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8191029983444245594120) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264484952) (lf 891797395594592282) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 900805692213133336) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221098) (lf 1026937271729553492) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287234073) (lf 6124985642184786214924) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 792726999885283370) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305586188) (lf 1080990361923141656) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 134699302060040) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 891789699013197836) (lf 15504007363) (lf 15504007363)) (lf 3490125))) (node (node (node (lf 1597579) (lf 774704906874748956) (lf 1597579) (lf 1597579)) (node (lf 1450151) (lf 1026937269984591924) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 134703328460868) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 7305703369191469744150) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046286980976582794) (lf 1026932871938015243) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 963880279876485192) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 720650713075810312) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991329) (lf 7453376406470775062560) (lf 991329) (lf 991329))) (node (node (lf 116558702747780) (lf 94566456066072) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732412989545260630046) (lf 8855473100950141190230) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 7453160222693544607756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939724) (lf 900805695837372444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990211) (lf 1103486372243030036) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 85769960259595) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 8456699956) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 134706147213416) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 8781559988681230073878) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1026938372113596502) (lf 1433735) (lf 1433735)) (node (lf 1974449) (lf 8265096220299510841420) (lf 1974449) (lf 1974449)) (node (lf 103367511405016791359471638) (lf 7305676339897124077576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 963880277192015896) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 8486529217773582450784) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 7010501415318493364236) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 104460584681534) (lf 3506485) (lf 3506485))) (node (node (lf 10625473221738958618640) (lf 8855464061865049227292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489772093574) (lf 1103503964563554326) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 720657311219318804) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162479))) (node (node (node (lf 1237127) (lf 9328574516) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1080990361923141686) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079625) (lf 7231790284410349322248) (lf 16175079625) (lf 16175079625)) (node (lf 1108019663920054450) (lf 6494019610548032061466) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187977) (lf 126451891093515) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 112158642733132) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 891787498916200456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277077) (lf 792724799788285990) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 1026938369496236056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1080990362862747750) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177982670) (lf 7010555458514021908492) (lf 122610177982670) (lf 122610177982670)) (node (lf 3457347) (lf 122052770775128) (lf 3457347) (lf 3457347))) (node (node (lf 12013838499) (lf 900814491527741484) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 134701180977188) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860044872) (lf 7453376399873705295892) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 117656804573208) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 8053506100) (lf 30239724199971) (lf 30239724199971)) (node (lf 182524098150412) (lf 1103492971191943216) (lf 182524098150412) (lf 182524098150412)) (node (lf 16175177933) (lf 720658409657204758) (lf 16175177933) (lf 16175177933))) (node (node (lf 1663115) (lf 963872584167505978) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8855355999663247949896) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 6272586614173472079880) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 8781559990880253329434) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 981870486713761816) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 1080980466855444564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048137830297584173080) (lf 7231790286609372577804) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3244321) (lf 882798991359115306) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 8456699928) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 1103475376589717516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 999876089399148556) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 85771235541020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 119854821228596) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 1103492972668338246) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 7453340372176197894166) (lf 16040911055) (lf 16040911055))) (node (node (lf 385041) (lf 112158642372619) (lf 385041) (lf 385041)) (node (lf 1369155862660497424) (lf 1008916276150272072) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098999269653364884) (lf 7305649318299359805448) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 909815092638990368) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 123151745187864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 117656200872022) (lf 1564861) (lf 1564861)) (node (lf 990912328639266970) (lf 6051225687487578062860) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 909823888732012592) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 134700107235348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 6493947549655459119124) (lf 57731273252903) (lf 57731273252903)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 94567328563244) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 112158642372662) (lf 1417261) (lf 1417261)) (node (lf 13893214409) (lf 5903588682303826657288) (lf 13893214409) (lf 13893214409)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 119856096542810) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 963882478497087564) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 7305703361494888349704) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7453367401470543560740) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 1080973869248479256) (lf 48930482233353) (lf 48930482233353)) (node (lf 97322144410151951708749891) (lf 1035951067651424352) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825498701911) (lf 8781388846397831544844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 999906875724726340) (lf 3424567) (lf 3424567))) (node (node (lf 10625756950164750401552) (lf 1035913684256079900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729259987013) (lf 1103478676466827296) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 7453232284685629177876) (lf 62129454243941) (lf 62129454243941)) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 119856096297012) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577741) (lf 131949851967542) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069697327304) (lf 666607518621007880) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8121147495) (lf 765696604954247194) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 131949449314315) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8855401042256591503444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 8191264170624869285896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7453376409769309945894) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 117656200593432) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 1103463281693196296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321437) (lf 7231979437793722482700) (lf 15101321437) (lf 15101321437)) (lf 3227975)) (node (node (lf 15235080355) (lf 7896161321232462676012) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1103486373450989606) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960171) (lf 909808495569223700) (lf 16040960171) (lf 16040960171)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 125353386082328) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 954873077803057204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 1103489673596534846) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 7305649325995941199894) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 102262634921995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 693629115311538184) (lf 14698569923) (lf 14698569923)) (node (lf 8523735135) (lf 7453232291282698944544) (lf 8523735135) (lf 8523735135))) (node (node (lf 83417800140907063963435012) (lf 85769960259608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548461) (lf 981902374564741206) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 909820590197129258) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 85769960456220) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412670172895966150788) (lf 134699570364428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 5903633724897170210836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 963856091224653852) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1080989262411497524) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 882787996242837526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647215) (lf 1008922873824018516) (lf 647215) (lf 647215)) (node (lf 16174686383) (lf 1026930674659786824) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 738665112659066888) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443))) (node (node (lf 10134634630) (lf 8456142872) (lf 10134634630) (lf 10134634630)) (node (lf 1564833) (lf 8486529214475047567450) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 7453367415764194721854) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 963856090218020892) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1103469879702585366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 6125039689778361270292) (lf 131407143526567) (lf 131407143526567)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 963864887586111532) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 117655797940278) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932169) (lf 7305541231908302716936) (lf 16174932169) (lf 16174932169)) (node (lf 2007251) (lf 720660608680460314) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 123153356161035) (lf 2214731785) (lf 2214731785)) (node (lf 102266595197074) (lf 8855464088253328293964) (lf 102266595197074) (lf 102266595197074)) (node (lf 135804116066455) (lf 7305766411889671651336) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 909817290588504100) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 963886874261880856) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 123153759010912) (lf 15235326147) (lf 15235326147)) (node (lf 105785658223678075989245982) (lf 747674509863337996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 999907975236354118) (lf 3440955) (lf 3440955))) (node (node (lf 123156108116112) (lf 85770363666460) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259986953) (lf 1103492970118201376) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 7453250299084138692628) (lf 62129454243913) (lf 62129454243913)) (lf 3473779))) (node (node (node (lf 9740205143286557491204) (lf 9329115188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 8265096210403906191418) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069697294480) (lf 6124994647185017716744) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8523800663) (lf 7305766421785276301338) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 131950724497520) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 8412724220483030745172) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 74773770731528) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490073) (lf 8191264187117543702566) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 1035951066443415576) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 1103473177297993736) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 8191210129628363997196) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 55528894341157) (lf 963864886311043116) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500821782538) (lf 134701315194918) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 5903651740395191353366) (lf 16040681643) (lf 16040681643)) (lf 94567060045848))))) (node (node (node (node (node (lf 286725) (lf 9328574488) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1026915281496997932) (lf 15369281699) (lf 15369281699)) (node (lf 14698504387) (lf 1103489672254357546) (lf 14698504387) (lf 14698504387)) (node (lf 129757540335786) (lf 693636811892932630) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 106507) (lf 119856096297014) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1026922977675739194) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 7305586267904576503816) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 882790195266093082) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 85765396856856) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 8486529211176512684116) (lf 103916399583387) (lf 103916399583387)) (node (lf 48933972287513) (lf 5682263784414951669772) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 7305703380186586021930) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 1080989262411497496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840344261) (lf 1103492968507588616) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 8781532961585907662860) (lf 15369789635) (lf 15369789635)) (lf 3375437))) (node (node (node (lf 1597575) (lf 131950455947288) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 112158642372660) (lf 11879637157) (lf 11879637157)) (node (lf 13758931085) (lf 134702925938750) (lf 13758931085) (lf 13758931085)) (node (lf 13503584177088541343790) (lf 6494019608349008805910) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 6346382602072256233604) (lf 109960223457352) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 8265105225299742343240) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 7010483398720960593928) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040497) (lf 7453340377673756033056) (lf 1040497) (lf 1040497))) (node (node (lf 116558702747794) (lf 963864884028997656) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576148511) (lf 8855464093750886432854) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350171) (lf 6272568601973985820684) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 855780692129726512) (lf 3309863) (lf 3309863))) (node (node (lf 6936696433977169445004) (lf 85770363125788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 1103473178103300116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820260004) (lf 7453160227091591118868) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227993))) (node (node (node (lf 2483200005) (lf 1026906486276390940) (lf 2483200005) (lf 2483200005)) (node (lf 10994520700901422022666) (lf 126452293746740) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1958095) (lf 16442523736) (lf 1958095) (lf 1958095)) (node (lf 16175177905) (lf 909809594007109654) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695889) (lf 981902375571374166) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1080973870188331080) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 747672310840082440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 765702102512386084) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 102262634922008) (lf 48929945346069) (lf 48929945346069)) (node (lf 1450145) (lf 1080983765390327898) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 7453205258689818394636) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8191264200311683235902) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 1008892086491807772) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1103490770423824406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7305631310497920057364) (lf 135805189808295) (lf 135805189808295)) (lf 3178857))) (node (node (node (lf 319495) (lf 94566053412875) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1080989262411497526) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079629) (lf 5682263782215928414216) (lf 16175079629) (lf 16175079629)) (node (lf 1859795) (lf 6272640667264605274138) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 125352379449355) (lf 11879456909) (lf 11879456909)) (node (lf 169328347742228) (lf 1035940072937799756) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553853078) (lf 882780299661443080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178773) (lf 6494019617145101828134) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 116556286296088) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1080989263351119972) (lf 1613893) (lf 1613893)) (node (lf 123160269373654) (lf 765688908372852748) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309887) (lf 999910174259609674) (lf 3309887) (lf 3309887))) (node (node (lf 6644129827) (lf 94566456148012) (lf 6644129827) (lf 6644129827)) (node (lf 12101532535098123534404) (lf 1103489671851704356) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642313) (lf 7453340371076686266388) (lf 66528037642313) (lf 66528037642313)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 112159246352408) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 1080958477025542188) (lf 125905692565637) (lf 125905692565637)) (node (lf 182524098199620) (lf 1103486374122078256) (lf 182524098199620) (lf 182524098199620)) (node (lf 1941709) (lf 6493974572352735019030) (lf 1941709) (lf 1941709))) (node (node (lf 1155211) (lf 954865384644313146) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1080966173204283450) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 675614717875765256) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 909811793030365210) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 918820090991050776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221082) (lf 8855473099850629562452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769369) (lf 6272559594774731063308) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 8781442906086034505770) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 126451891093528) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 1103512759717183496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 909804096448970764) (lf 15504007331) (lf 15504007331)) (lf 3539277))) (node (node (node (lf 1335443) (lf 774704907143184412) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 116556286296116) (lf 11879637129) (lf 11879637129)) (node (lf 8707854107422429315212) (lf 1103503967650562116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 7453277321781414592534) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046286980775231620) (lf 1080976068271767563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879504) (lf 981894677983346760) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 720650714149552136) (lf 117112149942421) (lf 117112149942421)) (node (lf 925793) (lf 891800693055733792) (lf 925793) (lf 925793))) (node (node (lf 1237015) (lf 109955995041816) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 1035945570093285462) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 999920078253867210) (lf 675616915825278988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 891809489148756016) (lf 3244331) (lf 3244331))) (node (node (lf 8117414155484147122316) (lf 918820093944234012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151012419) (lf 1103489670777962516) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273482279) (lf 6051225691885624573972) (lf 57731273482279) (lf 57731273482279)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 85771236081692) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 102262634922038) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 82470352125974) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1035945571099918422) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 8855392030659290234956) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 7453250292487068925960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 7453277329477995986980) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 1008916274136809496) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 8855464099248444571744) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 7453223273088327909388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 7453376426261984362564) (lf 3522869) (lf 3522869))) (node (node (lf 87046200935750735069642768) (lf 1026906485001322524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 134700241584150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 6272631656766815633428) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391))) (node (node (node (lf 1368199) (lf 102263909990452) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 126451891093558) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101141137) (lf 7305577260705321746440) (lf 15101141137) (lf 15101141137)) (node (lf 2007269) (lf 7010528444612839030810) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 126453166309478) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 8265105231896812109908) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882133) (lf 8191246156226359771144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 7453340380972290916390) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 1035945568885194776) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 126452293894246) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 130849266532440) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 900814491930394668) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 134701181108260) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860028488) (lf 891794095985967124) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096296984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8456159284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980293) (lf 134701986283568) (lf 13758980293) (lf 13758980293)) (node (lf 16175177901) (lf 720658410730946582) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 981886982677020730) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 918844283200045128) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 6493947543058389352456) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 84669375381530) (lf 1941693) (lf 1941693))) (node (node (lf 46732801155093) (lf 1026906483658555416) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548475) (lf 1080980467258097748) (lf 1548475) (lf 1548475)) (node (lf 103972048137830297584074776) (lf 7305577262904345001996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3277089) (lf 7453376411968333201450) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 774704905868115996) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 1103478675124649996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 76972793987084) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 123153356161076) (lf 1351817) (lf 1351817)) (node (lf 7449731147) (lf 134703462678598) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 855766398478565398) (lf 16040911023) (lf 16040911023))) (node (node (lf 647185) (lf 963886877550231636) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 8486529204579442917448) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 7453223270889304653832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 87967910264864) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 125351036878872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819341489) (lf 8412724223781565628506) (lf 12819341489) (lf 12819341489)) (node (lf 999919527894007962) (lf 6272586616372495335436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 8781560002974881234992) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1103503964429336596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 7305604288900155785236) (lf 56631493189671) (lf 56631493189671)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 837764098019508268) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 116556286296118) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 6051162634893771505672) (lf 15101190349) (lf 15101190349)) (node (lf 1666396739890462770) (lf 6493974574551758274586) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 1026943869671735392) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1008918474770874444) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 7453277314084833198088) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 7453376408669798318116) (lf 3260685) (lf 3260685))) (node (node (lf 10330573015638421454868) (lf 109959216431128) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13356277955) (lf 1035951068054077536) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 6272640659568023879692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 107759119564868) (lf 3522871) (lf 3522871))) (node (node (lf 10805813393) (lf 1035913684658733084) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 1103486373048336416) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 6494019607249497178132) (lf 66527500755045) (lf 66527500755045)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 126452897726516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 8456699958) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008919579920498832) (lf 5682272789415183171592) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147479) (lf 7305703371390492999706) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 131950724448368) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 963886876543598676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 909801898499457032) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 891803991590617126) (lf 3293463) (lf 3293463))) (node (node (lf 837755303000948874) (lf 1035947767908483096) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926681079912863791333380) (lf 1103464381204840456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 7305766414088694906892) (lf 15101321377) (lf 15101321377)) (lf 3260743)) (node (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1103489671985922086) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906463915) (lf 8781559987581718446100) (lf 15906463915) (lf 15906463915)) (lf 117656804573195)))) (node (node (node (node (lf 1335429) (lf 125353654517784) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1008916274136809524) (lf 11745419427) (lf 11745419427)) (node (lf 130305886871749) (lf 1103490773108179006) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 7453223278585886048278) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 102263910498362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8412670170690432434248) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 693629116385280008) (lf 14698569875) (lf 14698569875)) (node (lf 8523604031) (lf 7453250305681208459296) (lf 8523604031) (lf 8523604031))) (node (node (lf 83418980732527781374738436) (lf 85770362912792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548445) (lf 8412724221582542372950) (lf 1548445) (lf 1548445)) (node (lf 50033349713947) (lf 666609717644263436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 8781559999676346351658) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 85770363109404) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670172896167501956) (lf 134699570495500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727093284) (lf 6272568606372032331796) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 963856091493089308) (lf 4630585349) (lf 4630585349)) (node (lf 25841543503907) (lf 125352379449396) (lf 25841543503907) (lf 25841543503907)) (node (lf 12322920488879339946054) (lf 134703731114058) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584210993) (lf 7453376400973216923670) (lf 7584210993) (lf 7584210993))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 8855473093253559795784) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 8781388844198808289288) (lf 48934106587159) (lf 48934106587159)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 117657878806662) (lf 8053506072) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819243169) (lf 8855464095949909688410) (lf 12819243169) (lf 12819243169)) (node (lf 14832853149) (lf 693631314334793740) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 7453376422963449479230) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 1103472078725873686) (lf 118211393167559) (lf 118211393167559)) (node (lf 127008828350631) (lf 6272613642368306118676) (lf 127008828350631) (lf 127008828350631)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 981879286095626284) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 119854821228598) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16175079631) (lf 7453115184498247565320) (lf 16175079631) (lf 16175079631)) (node (lf 2007219) (lf 6272631660065350516762) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 123154631426144) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 1026932873280389196) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951430) (lf 7453340364479616499720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244303) (lf 909817291662245924) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 1008922871206674456) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 6494019602851450667020) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473723) (lf 108858631192646) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 837764092583641132) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 134700912541728) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 765693306419363860) (lf 66527500755017) (lf 66527500755017)) (lf 3506547))) (node (node (node (lf 9740205143287027277830) (lf 8456142859) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 954865383637680186) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069563076752) (lf 6272568599774962565128) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8523800631) (lf 7453340374375221149722) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 9060728952) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 8486511196778003169364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 1071931485487562760) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 909818391173873702) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1080987063388209176) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 1103478674856214536) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 10773132750418740527108) (lf 981879284820557868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175256455500754599946) (lf 134701315325990) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 6051225692985136201750) (lf 15235375275) (lf 15235375275)) (lf 94567328481304))))))
set_option maxRecDepth 524288 in
private def p31234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a84acfe502da425439347858ed21e12884c7ed0dfd441e04380db04ba010c04d51058fc61fbc38e87230e7a080410c91038baa0ac2880c0f7028604ca87fc031073943f604890eaa1f703fc01a50f980de04f287bc033073943d61e084e49fff3ffc1244f8b80a63e2a879c06704311b8637080bea1e308dc13e509d80ce4272877c0f321db110c06950eb81e63faa818d031013d43a60f08216a1cf0aec06950e581a20cca376c7cf0dd9438e1768fe4a1c3022c82750df828a01da86ec7710d893ede0318fb6a1b712f42b650d986a20ffa80ad015017d435e1488fe4a1ab03cc86850d38ee61e063f78780a1a3024c14c80d2a19f018c05f86db0fda1b1403d80071fcd1576350855ca02f02fc80b81348dbf02fc36d86df0fda1f8c362877500f200241da50c9817e1b6c36f87ed0fc61b143ba90c907694336037829b01a5432e03190c9801201ea863c255055d431607980d2a1870bb47fc50c185da413a85fc2490022059a85ec039013d42ee82a872ea173037c21990b09f6f0ad47db8fe4a16f1b243f1873f05691b9637280bea16b02fc36d87ed0d8a01ea859c063029204d2858c3dd0d73018c35c50af8db602fa7f3cfe704311fc67db82b48fb31fc43ec8656a147018c85150ad85f60cb2855d0550e7d42a61ab83c6a14f018c03f50a5897a15bc2b350a3807a01da850c14901ba0a2c7fc509f80c600fc1f180789ff3018c81187b70e4e085c00880071ff1408e03186cd0dee408a80ad0150435427607d81bb01160bec17681672116426e80c8702a1331edc399509781fa417a3bdc7690ef542563db8706a06340c405f50938dba02fa848d0570399423e3528b66a11b415436a508b81f604ca844c6ad1569421e244854f0a4542162a78b528483022c120475b8fe21d6a841c7cf0e614206121907f813641f639987b70db141ee04780e704e240f23d6c7f10f5941e680c872ea0ef1b8c05f47958fe21e5283ac2d505c141ce16a8300a0e3079481cd0391fc941be3f187231fc941b60ec8348a0d70b5416f506985ae0ca41804fdf81ca3f7a833c6e90fde1b1a832c44701a5418e2298568a0c3038c35f505f80da04f2826c2d520993ffe05f8fff0e5941763f6872aa0b7052403b50598fc61c8a82bc71520ab1f8c364504780ce411a829c56f03a141460a481cca09f019405f90170275413616f81f506011d663fa8758a097090c803d0070e554126396901d05613eb60278faca08f00ec03b50458c7a0ad2369c7ef0da5410e39d82b482cb1b6c39580bf02ca0922820c59b1fdb195c7f687baa07f03a481ec057014d40ee045806703ca409c81cc243206f1c8481ac7ef0e59405680a8722a067019c81350318db61fb4368501381b6097415846bf811e013405346b38e3e1c9c35986bf0d8a1de4809502f8dbe02fa35cc0bf0db61b7c35986b90d8a1dd4809d01300f540b63f18774a0571c7c81350298e4e1edc3bc502783ca0862812c351098e0ef2811c077000a04ca159c2b3017d408604d82af203f1b4c80ec7ef0e79406e04a8ffca0331f8c37950178de640563f186de85671b8c15987438d7e1d0a809c009076d3f7e047819b1fbd40463f686eea01f019401e80dd02923f8603b80bf1fc21b12806c7cf0e09402e1f483989feb3fd438f5009837604ca803c6b30e760aba802c7ed0e3d400e3f787008ee31fb43b85001817e1c047ffc7ef0db93ff622080d29ff703f409e46f58dea1f3c3924ff9826601dc7fbc6ef1feb1fb43624ff38e263fc63f786e89fdf0fb426f4fed8fea1f5a7f5c44501a53fa635f87269fcf1c9c05f86bf0dc505ee048817a9fcb079410b417b820a05ea7f1c2af017e1cec7f0c7ed0db53f7e02a80a69fbb03141994fd594221a9c5064757812205ea1c2c671070a151c25946c38d861d5a0facfd50eb107ce0f981f50cd93f6e0b081869fb30b843f287478fe21d1a264c681075613227ebc1ed00691d463fa87509fab1fd43a24fd3890a12a23edc13105e91eae3ed86568f2f1f9c3cb46fd8f561fd438446c18d821bf27e8c52306021ec43dc87609f9f1e4c7e6c7f50f553f2e3c9879f8fea1e7a7e4c2e10e931c2c168c7e70e910afe16882bf01a53f1e24485229f8b1a1427b813109953f0e18f869a88ff0a8c129447588ea031c23f4fc1803a00c41cb4fbf83d609ac1294fbd89b213440874fbb82020492273c35f09cd2b8e07e812495b72b6c57185d50bc22b92571cae90bae2b8a56dcadf15ba176c56d4fb985623ede38f87ed0e753ed618c83129f67113c26c85648ec71fb43b14fb1863a1a6a7d7c07107921a1c1e34fad80d603ac0414fab8eee3ea63e786f49f4f032c067803483db07b40f7866c9f4b01c422483c69f47114c0694fa18cc2199c2714f9f81d607727cec5771f37111423e4f99853e18e2273c09508921022270c4e70cc613827cbc5790d353e562ba869a9f27138c27086871f213e2604a83591f113e46221807107d20d5c1e44f8f8aee3e3622285689f1701ac07683ef01053e2620b844108113e1e22183ed078d3e162a583210d353e0e2a5869a9f0307c412947bd8fe21ef27bfc61d1efb150c34d4f7b8b8a3dca7bcc45b08de034a3f9c7f50fe53dde086817896433ddc58084ef16413dde27a850115e93dd6249849500693dce0f882a104493dc62a784890a41) (ReplayFast.packedGroup 6 0x964121872d0fde1cf439787e30e3a036c021903b056208042ea8f488ecb16d479f4727809a03ac145806b046e3b4c0418f4904ae40ec2da86bd87da3cfa1b4c3691cf23bac7848e2f011206f417d829503ca0bb4124872d0fde1d948564369851a0da43ba8e3f1ce638a46b28089037a03ec17686bd0dc708dc76246bd81b6019c03581e10086085c39387b70dc61af437b80bf002e04ec1a583ad097a3e1c78b4e3f851a022c0f28e3f1c0a34b417d82490e5e1cb43f187ef0e3a1c8c39e825901b6079403382371c3e010c81382b1040217547254e3f85da07940458067051a38fc69e8259207138fe17681e50116019c14682fb20dd1dd61468ee91cd6356c04582fb01b6096480382448e0b0fb477a4369851a0da43828e731c5206f4176806b01c6013404180fb00ce1dd439387b70dee0fb409d8f1b098a3c5a3bac067046e43a47624705851a1c1470282ed03ca022c0338fe50e461f8c397824304ae08dc732470583ca022c033828d05f6092439787e30e46438c0f28067009a038c146806b0106392c1f682190b6a38fa311c31d04f90e8e0de806705da422a1b4c04d01c601ac7748e6b1c4601941b480b71df60e8c39787e30eea020c7c583d107da3bc477a84c5069a0ed21d1c2fb01160a341d143699c4603ec0de8ee905f6022c14683690acb05f40b387050f9e1cc41d1c24903c608dc75e436981c60a3435f8e4d04aa401a0b2c6af03a501fe1b483a31dde3c9473f8f1119be38d431185650376037c0f280890516019c77e81651bce01540dd81e501120a2c033817d03363a9c37780e900fd1bbe0dd80df212101fe06f807f07a21bbc121872d0fde1b74389873d017e073c15884311c9315bc31d847c8ddf037c03b803f1e7a023c12a84270155059607d81bb01be0794044828b00ce00ec82386c50fda1ac4377871f02ca005c09a821908620d2c1d784bd1e7e01c41e745658376037c0f280890516019c2b28ea7029239240be8efd9dfa40ec12185ad0e5e1cb43f187ef0d921b7403b807f017e00fc1d4910e9dfb023c12a8257207e3b4a1e7c0671dfa0f3c36285ad0fda40aa77ec07700fe00fc1e890a91e7939260a480fb0376022403381690e061c043f187ef0d921bcc39186dd00ee01fc8598219017e00fc1d385ad221d15962b28623829a3d122b2c0fb0376037c0f280890516019c2b2903b048616b4397872d0e661f8c3f787b70d921bcc36e8707208e01dc03f8135017e05a46f3803707a20e9c218817d024a3cfc01180310791159607280df0112023c12a82571fbe3b4c6f38057208e029c362817d0fda1bfc0b443a386d2188c7758ee9198a39ac711828d01160bec03180df037a03ec724816d02ce146c0be85651d3a05241d18efd206e1cbc39687e30fde1bcc38990b3214a074a81bc28d206d0e8e07d808b074640de0748e4c8acb05f428d80df00c6022c14680e51c9a1cbc39687e30fde1bcc36e9037017e3bf4218911f026a12f42bb8564a06f1cb43f786dd0e5e1f8c37991169c9b022c0478249048a078c12a903d1d790e8e397872d0fc61fbc37986dd074604d2724c0df00c60bec045828d0e061c143f187cf0d921cc41248245000e0954724905b1d3939260318fdf21be3752311c369011e019c14a903705da38147178c891c5202240de80df05f60794124872f0e5a1ccc3f187ef0f6e1b2439186dd0e261cf43b28707043202fc2d68431221a146c8888e492232384c15a832f055e18ec311825504ae393470f863900ae0314053856902fa414a88cc0df052a0abc12a8fdf1b4e391c0a99046a223037c05f84391c7e3e4471d803f00f60f84723510d811205b40b580f501f205f46d3907180aa049281bc29500ce40dc64d8e791ce6381406f808b03ca07048508fe51ff2396c39181450fc636e43978fdf04aa090a81bc29500ce022488c81bd052a4444784436986d240dc28d9071221a3bac7748cc51cd6388c6ad828d01160bec06f81bd01f600e412c82450e5e1cb439987e30fde1edc37986dd0db2026c0c08e9d222e3e3c77e511781be018c14680bf0ab2447c09a510d85da4434702507186d241c41b48089037a445c7758ee9198a388c6ad828d05f6018c12c82450e5e1f8c379908b223f053477d5117837a02240338295222e335c7848e2f1ae20bec0f280fb01ae00e4124872f0e5a1f8c3f786b70de61c8c36e80170276087405f911d86960ebc25e85ad08623cb488dc071079d445e14a80670112445c88cc2fb03ca41be124906f0e5d445e14a81bd2223445c71443a38ab202fa1b4ceef1e4a39fc7888cdf1c6a35e4033828b0112079406f81bb01f600e412c824320761cbc39687330b5a1f8c3f787b70d6e1b2436e86d9002e01ec05f809f06d20e8c887cf3d1f223cfa81bd111206e41c67358e791a7a39cc0338295010e09648385037a22202240de910f037a022414a90371e1238bc17d81e501f605b484ad083049140de14a81bd206e03ec84a9117999e037c7fc814d1e3544562b4856b2227125c29a5095852a019c0de808905f6425281bc29500ce02247148d2d05f63f9412c9037048944468888e6b05da3812888c089037a4434887ceeb1dd2388c6ad828d05f603ec12c816d048a420e8418704a21b022414a82ed1c5e32247148d2d01be0bec0f282592217401c12447678f6e)) (q (ReplayFast.packedGroup 6 0x1edc38386bf02791b6e0aa81ce8d93424403b436986d2333c84b8ddd0db63ba466780df051a411c36487e30e7e0ad43208f1c86d30a3404583691cd6326c69e81e501be3bd21b4d097051a01b40de82fb06d204f4146808b05f60794124872d0fde1b7439787e30e461b2435b8067037a00c407a87751fca037c05f9027086216b47fd81830076005c03d83af07a20f246c44ffb8b5a10c468c8039002e01ec1d783d1079237b27f2cc710306317a1b4c08b1ab6375412c80f9030609148418166843301fc10c8e791dd63c2404481bd05f60a540f282490e661edc38383691d4637dc84b8de29bef022407c817f02cd0da6036813d003a03d48154219835201fc1b48e731dd2333c0de82191d3e1bfc490d0971bb91cde2c880348e3f055478d46ff81be053c0bf9091208d1ba6307869a84333024774806d027a007410c86f28db7054c78d421980da04f407e8ddd02fa03d40188141012e3c6c0a9803b01be019c0de8089051a411c36286c70d921b2c3f687ef0fc61f3c36d86b10dfe1c7c374873f0f5202fc0b3811d055e0ad410c81e120d6098c310c74b0a2f1f5439b4219886212f4033806d002e08641d785ad1e2e0f2435786ab1e360f4428b4369835201fc490806d1fca0da464d8e5b0c423fec6dc4621836e037c0f2808b051a023c0a790470d8a1b243f687e30e561c5412181cd04aa095c0be903f1cc90da603686211ff60da2310c28d0116079417d82490e5a1fbc36e872f0fc61c8c36486b7037a019c07c877502fe32ac06f803b017e409c00b807b086216b41a583a507a20f247564369851a022c0f282fb04921cb43f7873d0dba1cbc3f18723037a019c0368c7101be02fc81382b5086216b431d86211bee18e4062836902793f96146806d198a39ac74e80df037a0bec7f28ffb1ba940de0aa8efa9fcb053c0bf8e8f8e020732490c1a900fe3a3c4904e9181be411a747c1e5051a01b409e8141005e007401880f501fa40ac64d8db901be00ec81b81e500ce022c0e28e9109b23a2474783db00f61b143f6871f0e563f941938248a06f2f44379819f0342326c01d80df03ca0394045828d011e01b481b824304aa095c0558e6520731a6c30c8210a06f0794033808b0e5e1cb43f187ef0d6e1b2439186dd002e01ec81380bf074a0f442d6843107923a22379c0e5011e02a405386f30c3a188a815c0e5011e1dd40be80a9014e077430e8543063a1a6c32d8606924306a403f8cc51cd601b409e80fd1242375280ec6190d35248601d80f5003a0bec0de80df00c62fec072808b06d2078c75e86f302fa059c38187e30d9201dc0a98efa8de7039404780a9014e077430e82771ef90da607a801d05f6022c146808f04921dd4396817d0fde029c39e90c6835301fc0d48e791dd63c2404481bd05f60a540f282490e661edc38383691ae21afc82f46e3846e3b3a35fc08901ea03f40b381831bc50da678482950112079417d82490e5e1f8c391804d01c6019c0368083204e3cd42da83ed1e5906a603f828d06d2248473986f30d7e1b8a0d3c1a90d32069a371c06d1ff635946ee80411d3e39cc0c080e10112408412e86e28d7f39cc0de828d00da3fec35f4f7f809a049235fc04d00da08dc76281e11e3a038c041808f1d3e038473980891bba03e40238f7f04aa1afc0558fe38a960c7c0d546f3837a0224146806d01d604f400e80f501fa020c3798d651bba010406d82371d8a3c740f0825d1efd1bce036813d003a00a437981a1033e01b409e801d0052302434d80eb085618440554f7f80ce0abc7f1873f0fc61adc38e8723002e080410c83af0b2e3c5c1f58f129c97019c39791050e592486146808b03ca24847258f7f1a7a396c12c82430e5a1fbc39e8efca00f03d407e87751f3f3e7c0c0817f1a313e7e6a381831b913dfe0f28f7f04b2095c6a7c2371a9d3dfe146808b05f6092439687ef0e7a3bf46a380db1f3e060c7bf804f1b913e7e04582fb04921ccc3db86d90eea001404d4efd851a3bf27bfc17d1a8e060c5718dc89c973dfc0f2808b051a08dc73282571c96090a7bfc1e501160a3417d82491efe1dd407a905e9eff038c0f2817d0d7e09547254efd81c20aba725c72d0fde1cf439787e30e4601340718067051a01b404182191c96038475aceb507da16d47564e4b851a0aba490c1e501160a34036813d01ea041c07e83151c96248469e80db1deb0964825492183ca022c14682fb0eea092439687ef0e7a08dc1a1827b1242277e12c82571a9d2486157892113be036c0898d189c9701b409e801d01ea00a40f2828d0de605f43ba828d00da03ac04182371cca3a4c12b903b0b6a0fb47444775811606f417d909502cd1bce07586bf01520c7430e90f086d30a347748e6b037a0bec1b48e9d01c20bec14686f28e03022c38b87130f9e1fbc3988701217d1bce04582371d7a078c12b910a8acb40743964369811601b409e8029003a03d407e8dd506d2356c06d82590082060c83f824486d303ac5fd83691f3e1afc054831d1efd0da6045856480ff01fc1b48eef1e4a3c4471a8e7f0eea3a9c07d81bb011238fc07086f302963d123b2c7651e9138fe12b8e3e8de70794145806700d6090c81d872f0e5a16b43f187ef0de61b7409a80bf097a0ecc2188f3f07da0f323bac7271af21dd471fc2371da51dd6145808903ca) (ReplayFast.packedGroup 6 0x3ab2841c1672106092284cc5470d3542567dd8eb520fe3a6402b804703ca019c144808b00fe372407c8e9100761b14363900520ba1ac47f882172066090c12485810d06095417e906f05f205f47ee80a6a11701ec7fa8df6a1030d5c1e4506f823a41bc08f507f81be41f6144825720413c960f280670512022c79282571ba203e4748803b0d8a1b1c802905d0d623fc410b90330492160408e811f0d060bf4837d06b090e1aec3a24f2581be079414490210486374439790551d213ad602381e5011601fc75a833d1a8e096406d8f249dbf3b7c0414eb5808e3eec65580e3046e3a6412b87cd009a3ad4041505b8886446a829cbeb0d7d412e21580aaa093184413e50479a8e09647924edf83ca277c14482430f9a3b7c10c8d911c96012c7c58d80a07f0aac13fc45101a509ee13f869704f53dfe07180550152020c7bf812d070b040c1c2503d84aa3c9281dc2892092090a818c04d01c6022c792825520c23f8e7f180aa97932f2435f502b8556034a76fcedf0b6a0fb476b50298346069434d47a58f4a1e42804c1b30dae079e38b81cc808f3eec74e80e100fe011c66281e72011408e82a90a6a01f415403b4e23836605fc80741e781c20a2419190151baa015484b8e2302923bec0f3902304aa1bbc0be8c2181d2029a0f3c149036630840f386c52047408c85341e781f6404482e87d3048a090c34284bf05fa079c17986c30cad409e0748427015540961ab839a8ddf0524377502387ca3bfa810c1e3007a090c85d8076a02b06cc0bf814f201f00ec36440479f763a74070807f008e40266ad81811ff70964144808b1e02001c7924fe78c220a0210cc04303c602fe04d907d0485011e74e804d01c6023c03580e10366020c0238dd51dfe02fc144808b04320ad439d87b900ca425c71141a18116095c0d04fe58d9a1d0c157442d81e207720d0c1e31e49067e0cf81a10d350d6e1ae835b0cd909e602b8279085a02aa35ec2790d7930868118c2121323ea412186cb000e01da7dfc289055d3eee19e807e9f6f1d443a24047851208dc75e8eff04ae078c02382430e5e1c7410085971f163bc27d2c0db008609747804f9d81e211da7c3c4bd07993e060a48c208dbb015436e4f7b81f21dd27bbc21b1ee740a41db4f4584aa1afc0554f258512412a780c08720413bd604390308feb019c7f347ef80ce40523f6c08d21711f9e1458fb68d6701a435947e3836a403a3bac2930ee91f8614682b48fbf023486c455d887a15723eec43520491f5e0da91008fab01c487747d3836a42ca3e8c1b521411f3e04390bc8f9b0a4481d407b80c601ea03bc06300ed01f6031807c80f3018c03c41678112059a10bc067042d027e043809e8143021c05042478116091a121c08b048505a6044816882db02240b643b980d20ee21dbc069076d026e043809a87f702341fd43b580d20ed21dec06907790eee03483ba82d702240b5421d80ce087210dc067043504ee032813a826b019409a413780ca04da09cc065027104ce032813287f302341fc43fd811a0ff204ec08701390926045824887ff02341ff4245811609123d5c7e70f551e8e3f387a28eab1f9c3aa47bf8fce1efa35bc7e30d6d1e9e3f187a68e3b1f8c38e46eb8fc61baa3dcc7ed215d1ac63f686b08eff1fb43e6476b8fda1dfa3a7c76b0e9d1c3e3b5870e8f631ee43d847a58f721e923cdc7b90f351e363dc878c8efb1ee43be470d8f721c321aac7d506a91e2e3ea878a8f831f543e046bb8fea1aea3b4c7690fa51f2e3b487ca8f6f1edc3e847c98f6e1f223dac7cf0f691ea63e787a88e2f1f3c38b46b58fde1ad23b7c7ef0edd1c6e3f7871a8caf1f8432b47918fbe195a3b6c7dd0cad1aee3eb8656887f1e4421f43558eda0d5200bc6bb002d1ade35b80168d6b1ad400b46b18d62005a364c0dd00c61b2271fc0630366037c0a7803b02fe1b226fbc06721ad308607d806520111d960d98df688ff024c23f473380b63eea396c0931f7d1cae0388f868e4f03c47ce4409812a1022057c08f015d02ae04780aa8b4f19bc2d3472380de3dea112c06f0449094e04982528e0f024c7c044b58ce212d21e4c071079105060368140810701ac04140a9811e02a2053c08f014d02b604780ac827f01b409f45a58cde16922d5c66f0b5516a633785a8897719c425d44b78ce212da259c671096512e633884b88e0b02447bb4179812205e20bbc09102ed0f2e03883ca879b01c41e643c780e20f1a37fc35f1f491bce0378f728dbb066c37946bf88561a6a35ec2770d35086631e8f0103530aac83240bf80d610c406982ab1e0210ec382407f80fe06a47778f251cfe3c44145808903ca086475380e1017e3bd46bc40bf9e4a08647538e7f017e337c09e8369a12e379a09ec1b30dfd02fe10c9097009a01b40718083027a05040838ea71e223c9471f8e7f01c206cc0f280890516019c121903b0e5a1fbc36e80bf1e8e3ef43b240bf817e10e435e42199e22079473f80891e4a0a2c84b8de7043235e406d82590082060c8404219a12e379c73f821919be3c940728f11184201b409e802f003a1bcc0d0819f06d2054c7a2436981be023c0f280890516308482386c50fda1cac121825504ae02ac81c8ed284333c443938f24835301fc03681a904320da473c8eeb1e1235c404481bd052a0bec0f282490e66))) (q (q (ReplayFast.packedGroup 6 0xf1a023cf6b087a3d9a00bc07f002e011c7758e791e1235c4044833d1d4606cc06c821919ae047401c80bf1bc6425c1d88e2e817f047405f42199ae23bac1488e791d46060406c86e3027b096c10c40bf830603e401c80d703ca0224148806700ee1b14363900520ba1ac47f88df72066090c12486830b02096c17e906e808f005c023828b06f2038409e8e731a7a079412c82430e5e415405f8db9212e381421f8c9b0072052403b443f81c239cc0f2828b1a7a096412182371cca010c7258e92817f03840c28041017d04f635e813d1aca1c7c01c8181076706cc36442f185aa0bfa09ec28b03ca04f401c83b2827b04f468c90971b1e0a2c07081b31a5a03ec3e882eb05e2052421f8d908d7b038435e8d65199e060411b86bf00863b1235fc28b046e3c7476281e104ba026c36a86d90e3a41643a18201220643ca35ec6bf0d7a1bbc37686dc8ddf052c67986ed8dda06040708ffa8ddb40c46a746dd98be3224020909718e11afe0f280e105161af401b86bf01da08dc04189df1dbe0fb43e681811b1216d46c846bf81c2317c12c81810dda090a35ec1e501c20a2c1d98c5f1a9e079414582570486392c6c843b381c2060405fc259017d0de603f8ecf00fe3ad419e8e9e808f39ac0238ee8802f01fc1bc80171dd639e47848cd7067a0ecc75145af88860f1a1d9c0e9023a03740d9808905220794033808f06460ecc03b86c50d8e4424802905d0f723fc46fb9033049210c416b86830b5e38bc17a806d212e1d4c0698de30f5a0aac07c817f023e3cdc3588169090e10f429045af81120ec607d83b0876703a414881e500ce00dc01f8f29084e02ac12a82430f9a1cbc81a85ad20aa424c7c890a707523cb21d8c29103ca019c03b86c5202240143dc86b1026a4474819411d829e05246f190971c5d005e1bc807f002e3ba46048e73199e0a2c04480df023a377484b8e29037603ec36e8e9f02920ec476283b31e39068e0d1869a8767015425f90971c52037c1458067181216bc36286c720221ee43b781350766077c00a80070d7a03a405582110816109c2ca8f1307c60dda1d9c4bd0862401403390f30b5a0ecc78b911b1f220d2c789803f0d6116be85383e51e350ec60a4806703c2428c01e87e30d8a1b1c35a8431202240141a5813521e612f41d885ad22363c5a08ec0df1ce602241458067064603e401d833d1d3e06cc0bf814f1d221b1436386cb22121ee47f887170eca05a408e811f039e0b5417f84850aa21d843d88520897f03a40d284290151005e074908306f201fc1918f35002e2f4464d87551b72015484b8e05029206d435f8c2a802f3cd484180170b5e425c857909700aa06cc0748c2b04aa029c055817d03460694213842b1792038425f86ee9857038407481e500ce0a2404582430f9a40ec39790350b5a18ec82a9019212601dc8538431000a00fc1e883a908f2109c71d8f4f1f0e1f4a377cc2b0d3516be84a8dd100ae071c0748df51f7642b225fc03f0dde01da21fc06701160f9485386c5202240143dc87d32066130c26284bf0b6616bc3d5843ea15f05540a48e46a0ff00cc1cc4f2587ca429a3aac1e50512053c01d8e9120fe1b143638e65200a41747f88057042e40cc12182490d06095482682d7014e0c040be875d023a1d5407b82f49ba341fc792817f1ba137d609e8df4a12b053c81ec1551be53cd603f8eb51d9f0cf472d437986f23bac7848291009a038c0418f8b046e0f441f68f291e6a3b3c7968597009616d41a687cd2066095439080ab0ede102c1bb4379809a038c81e8ee905160de27dcc28b0b6618f47dc90f28bd704d480886e686f3020c7c5823707a20fb47898f1d1d8a3c6c78b804b0b2e07842da834d21e61c84394876f0ef61f2c1bc83b909de17aa81ec04d01c6420c81e8083046e0fb47498e651d12095c2da87cca107011c7355053898e04ea81ec073002d079e0178210802f3ad4023807f002e079c06280e300aa425c64480fb03660794144833305f20c5c189908305b63f8e0be81249e8b0aac31c41e780fe011c75a8017212e079c6448f451eff052c67946bf84aa029c05581a3034a1afa7a2c07f008e3ad400b81e7170e015407081e505123dfc0be81a3034a1bb47a282429eff01fc0238eb5002e079402a80e1011640f405341e7a12e015411b8f7f034606940f380e10342387c0a58edc83cf08dc14481e50366079c121825504ae414c05541e782fa03840f34fbb84aa3f8a376c1b303cf079c398401783660794144801701c631c40bf80f921060be47ee4017802e1bb4638815119e51bb611b90311ba2054476e4017838e0794033828901163eec121825504ae425402680831f16418411b83ed1daa05f46e88edd1dae012425280f9069a047c3768016a12b32dc02b8fe39fc6029a823c6070b0a164c108503181c206827ddc0e103661cc438b8fbb18e205fc0e64fbb83ca03840e390309d6b011c0f2808b1d6a037c84a8fbb208d42b606f81e505121f34121903b0e5e177481150959f763ad484a90a11b92425c854ce13029a3aca850c1531d6542567dd8eb5008e428484a50a585f20cca850d07f1d32015c06f8289212e384c0dd80fb1d66428412a80e9014e02ac0d181a517ba1afa850c1e500ce022c3e682430b5a1cbc81a90552032424c853813508620f441ed84bd079a) (ReplayFast.packedGroup 6 0x43ca058c15f002e080c06e80b1068e396a0d1c2ed056d02c60af820301ae037400b80b1068e351a058c017067602c402a815f0406037413c81e5016a035400b83471d4e2f7417d84bf04ea092439790190746384c07e81a320e102c600b833b01610da61ad83968163057c10180dd04f2079405880b500ce353c7538dc905f603e401d82490e5e415482c86b7069601f481983d1074a16b4756834588860f22101c017068a005c19d820286ab04a42a481ac85df123c259427584ea412a101c203002e09e40af80b50472425c177420384f2079400b820304720bf666f8f7b18e10bbe0f28cdf19120bec1d190790491080e1a3823902d731c40bf8caa82bf005c19d815f04f205ac101801685d3103c121c78d0e99080e7398f110406359401c80770d8e3fc436981bd00ce022414a86c50f7240148618e2904663b140f0824321e60ba417783b31241080e78882031ce5090e0f090a31fea085a101c0e7011e0a540de90c31c5201b4044806704663b1478e81e121461b1480287b921e610c42d98f1f053e034a0b5c15f002e08e4667415f802e0cec0b58279002e057c73f820304860bf41aa86c485fb2f4469e424382d6057c00b8279040634f414881e5091a090c12d82fc840739fc10181b71cb60d5436290a300ee399401d907b033636e21aac29103ca401482e8df7064e0922101c3471cb6080c84890a305fb08cc732420381ce0a440f2817d20f6399481090a304aa1b1c05680a70e361dbc205805500b236e474282031d2509c61a0869a840700f42cb83e30406046c1bd415f802e03cc0af416380b62b8a0afc16b04f20a440f2808b00ce005c1d6812f06d206f41388d79007201dc36286c7200a41743698ff11bee40cc124868305fa057c0b19097013a1ac46f38581023e121c1b5876d06aa16d47a44271837a30ac14881e50116019c1388fdf1bce03e401d80770d8a1b1c802905d0d623fc46fb90330492160434182fd02be047c24386570d860bd21b4c01704f205ac1d6829103ca022c03383af091a092417d82fd1af200e403b86c50d8e40143dc86d31fe237dc819868306d20ece88483b2891b0a4404580670e5e40d482a9059212601dc8539033086200fc01c83d1075216b46c090811b110ebe00b827902d612341d6829104e20ebc7538e231bce0154053817d0522022c03381cd0d921c54388803f20aa41643dc8f3d214e40cc21883d1075216b48408f3e879f183c30343af811e01b414881e50116019c7ef8de701f200ec03b86c5200a1ee4358903308620d2c1d780d31e7e0a7c1e78f4b09b210f47a3448d85220794045806705f61dd4124817d0e5e40d483d905520b2424c8518077214e40cc218803f07a20ea42d68ed521023b5a1d9c0f903061ac40b4809d023e16041d7848d06d61af21d6c29103ca0eb471a82fb0eea09240be872f20aa428c03b8e1f00721bba1d6c29107663fe417680fb075a08cc76943ad85223fe417681e50116019c01e90a30d8a404480287b90d6204d48198431069612f41d685ad22363cfa377d07b1a5909c612a827120423b4a0b5c017067605aa2a8c5850b4905ae00b80f3002e05ac1a2c23919350ade07b81330dee3fa46fb416b84f20a4400b816b068e0adc1a28cdf0dde32aa1a2c291027a0d14148813d046a277c74c42b7812e0a440f2817d03023e7c6558ea7009e0bec124872f20320e8c7099007024905ae13c829103ca022c0338017056e353c61586dd19be317c65582fb213a023c38082491912073c398903500da15bc806909302d610c428d855119ea3ecc0698ceb053e10ec67c4345846a3b4a15bc01704f20a440f2808b00ce0adc1a28c2b0472337c62f82fb1ab50d1615b817d04f20a440f2808b00ce0d1466f8c5f05f606f46adc08f04921cbc81a901921260e8c2188c89179301b4069434584f20a440f2808b00ce005c0358bc91af20bec0de8249206a424c21880d310160d141884bc9858241821d9c1bd037638d215bc279002e353c1d98c5f056e2f221d9cc2b053e0a440f2808b00ce0ecc6bc8d931f3e0bec0278249206a424c21d8d8907da020a1d9c17d076530ae0de81b31d4d2f260be9061014e32ac02a817f18e10ece15b906084f3005c73586dd198a09e46ad83b31792035c6158e9d036642445fd4c2b802e0cfc1d946478c8e1a6a604c57f0b392fee06b8bd1807201da5e4c181067e3a721d9c6dd198a09e46ad80d71dd239ac77787751cd609e46ad801703020d1c74e4279802e039c36e8cc51cd62fec5e48e9d17a20ecc01e803f00763af47788dd520f609e4814477598121b1403b8005000e1dd2604c2fb0526442482e8c2b002209225e8c0e702fa05fc6ea80550582029a5e4c0170dba3ba47358c0917a2039c6628bc90336375407c803b0eea30ac0f187031d7a415402b827100fa02ac2138ef107c63bfa6a7c347002d30ae17d81bd02cd302600b86dd1dd239ac0be8bc917a30cfc7774bc9998a41ec75e803d01ce0a4c17d8e4d0e5e415403e8eff07ca3bea4efc2930ddf0bec37747cd853a43aa3aac6390e3b162c30346ef83663a3a376c34d07691b8e31680d28dbb08e400b41a980da06a236cc4531e891afe14585b30c7a189235ec3550ed910fe1558fa28763161430343798dd61b5210cc58b0b9d04763058606817f415c0e7407f889e)) (q (ReplayFast.packedGroup 6 0x205e0b58210900f00a400d8125011e058417d88171a2609646f04803818207741a1833d068e00a400d812504aa023c049802b0122200c436880702262ea46d98d0f1bae058404c825d110e22146e785392071200e014801b024a023c04980910ff6058476688171a1e09744014817902621cc40b811310e9200e41d8dd91b9e0bb41148dd28ff734dc7008e6d1cde0bb412e8e670452397a00bc029003604947758edf012a024c0488803106a20cc3fd867905ae348c69982fb02d6211c0fe906b0e8a1d4417a82f30d5a04c41098843107e005c1d688410a3e1aec2be86ab1096181a699c7fb0052006c09280931a6636fc6cf814b1bbd34ce3fd80931a6638340a38ea09a67050c0a88e2a9a470254049816b1066095400d802b0122084442381fd1b5e394c0a18dfe900700a400d812504aa3b7c04a808f012600ac0488d411e9236d472b8d231a66050c401816b0422207c0fe8d349e9300a400d81251a82032404782fb0666350a72bc25904b6061472b82331ca536d604780911a0e096412d8db5046636ba766c08f0126357c0c18dd69adb096c12b8d6c9cab0c8c1a44d39811e024412d82571a7135366a682591d9935060498e551a8206040c18dbe9a83395404780931a1e05fc6a04f478a8a07640d64ebb9d8238641768eba9e7b140c7e94da385ae3d1a439c095012214ec78e483b9e7a3cfc19e8da2902720ec43988030236204a439c115022621ca41dc7fb1066045c41d4f478d0a04c479e82f49e7f366c68281811b393cf66cf82fb1b353cd634287da9df7120c27884a89dd7227c77d8f35109e058446a8eeb0a723c42775c89f1df63cd4427816111aa223404a80911dd614cc29a88d10a9a120424888c510563cde342813109e204542658fcb09513cd644682d7063e023c014801b012220ac43e835503b2237c79a81af025219c434d86af0c1623da79ac5490a7e231446a8f2d890a140c794c1171e3f12a478bc2e11e271d3c3ce4355811e00a400d809106a93bee047802900360244789884f063e21f477d8f1710d23c7c1a3835586aa069a78fc095012639840fe816b11d139860478093012234d472f82591cc13bee43e888d03f23bec8264f1d892214d278bc31f011e024c048827b05060d1c34a81ac9e273c4c78b817d011e00a400d8093012220ac092887d0226341c6d7825b1b653c5e0be808f0052006c0498091046620ac092887d0226341c6da82591b653c4e434808f01263c4c434831d011e024c1198fe69e270b0413d4f1191be1aa44814eff8c2e0a0277dc329120539560478093012234dc72a81851b651c0621987009dab025442f83ad10c1370e35688609a873b546e181831a853bc635288509097182c4254eefa01e1c52775c0950122444a444c6ad11113ba67db82f49dbf00a482f489b8d56226a76bc6ad11313b560bf81811a253b4e0c18d489d9f01640554ebd9b220c840544eb588660d441de8eada1a60ffa358c06703c21ac2753c43706a216e41de4ea38b720eea74fc0fb1c513a7604684350f71135614a81c5205d0d8626a836122353a661858176883f150c20f869a84cf0a641338e9383d6094a028c05101052afe2f285e1157d3a3e2ed85df0bae2ae2742c6ab0d4a2b1a735c06d1cd531c624b8c709cff1bcc11d45818b020ed273ccd1b029a3412739c6090c1e1022735c07109c1399602d81289cb717141124167837603ec0b34e4da01e1b52725c0930546034a71dc60f0c0538be1f084a51c5e01e271ac0f701f6341a717d067023d38a603290169c47078c12d82408acb0a2415785650481387e21d85b1076d384e082813e873f11241cf447f861611fa702c57f0b3537d62bf90409bcf150434d4de38a8212ca6eec4970a6104b607f8176824f04b400e81269bab199c2d24dd1892212ca6e4c2a50e5936e6305869a9b2703a423d439f86be0f221cac39500420e7a6c8c0e9015536061ac83969af31d3c16f48ed838e15ea3bac77511d935c629d84910969356e20283ac9a9f1e543de85990ca2129a6a3c491097134f61c784b89a5b0b343244cf9871233d624784b699bf0e2425d4ccf891e12d2662c1f520e932ae2c2860098e305cc2984c5f8b12161c01a4c2b86321a6a5eec11b0315277e16483488e131d6438449218b0a169a478c2d506051dd635288f08edb111423980d28ecf1214292473785460c2c199473180ce1de48168fe9205e0034879472f811a10dc3dc471f8a7a14d2382c05901511c061a883dd0ddf0edc86e807a8dbb03c47f546c980ca131c3ee8fab02751b0e01f80df07c601ea35ec58b0c010cb614690770ece0cb22ddc5450361160686e80788a570134054448d820a417a243c52b0e090ece063858b1e890ec60db86c8875f07041768132875b125c29c855f0a5d063e07f818f02ed0e961ab84d900fd05ae30683b08163095c0f1903a802f005c058816b0472333c1a3871f1d3d09e6068847882d702c40b58d4f04f10e8e01e807a86f719147cc436b8b261cda13cc279212e42bc85442fd8b761704336427984f2053c8504279a07a37220b5c27903ca02c400b8d4f0dba326c655816b212e3dfc64442b78a921a6a0b5c16b06760bf213cc0b10dba33146a790371d39057e045829305f63ffa058c01702be02c436e8ccf01ba0d1c74f427587ba16d403e82039fea) (ReplayFast.packedGroup 6 0x131418c8321032e327c74f81811f12157c41e485b80e201ac424ccf107a633a21fcce291cce004c1de41fb80e201ac67681fb1dfd0ace20683f883f701ac2ba80c307a2033c23c8b891e0e31840138019073233f42ba8f09004600640fd8321024907ee037806b198e01c467685b50aea3c242bb8cad01b2021c0368c8b036a0acc76486450b9a33fc119886310ee0a5c21d8cb903f61fd2159c06f00d6331c0388ced0b6a1a5c06c808700da322c0da80cd004a0ab41458649056609646688253060e0c6c3158c9d03022122159c63b00c2218c1598dd710b53c260358b8900e233b41e8869b19fa37241ea8ce69e0f030c00c8ebd1b223bae30b869a9d9b01c40358ecd1dd63c166768eff99ce0f5467e4eeb9d9a3b9e038806b1daa33941ef8cf09dab01ac76a4ed780e201ac5c48b8507a62e0a76ac3d307b233a2766ce571cda3afc1e884251d823b2a764c07100d63b2274fc06f00da01ac1ec8c8f199232bc67b8c9f098a0a2c0da808d08663a7a765c02300323e5418f81249d93336c66a83d919b13b160a581b503a53b0e12c825d1965332e12d8cca9d83009c00c86710cde0e6a75fc06b00e233bc67d83d91a013aee01180190ce204a242dc3a710b53a860138019073618641cb4e579cae238646d86a511c139b6736806b00e217446374e6d9be201ac7368e6f87b231d2736c06b18e5399e3bb902d1f5240bc00581349cc3199c33084e49cbf008c00c81289caf1ab46c047e3811a1f8a729c2952185360635488fe9ad31a1c6c04d619ad235826f8c3dd07b637e22e8cdf107ca37ba2e6c5d10cc21732706c547199d380600783bc9bff0a5c3974379830a0de26a2cdff1cb2060c6a24dff830a05fc69d4de1829236a26ecc48f1a7b151c69e4dd78d0e352a6e9c4050c01373e0f08d369b93009c00c86150c260e626e1d0d307f136fe1a883f898ab008c0bc88990ead314e6298c550306324a629c18502fe314a6dac1fd0b3d0de604e8379023d1bbe00a80070ddd36ce30985a486ef0ddc3b786c69b5f15fc2cc4da7822e12b26d1c8370b31367e4238e04914b01c40358cff0b7233b2450d0ab0561203640688a51192143445048a589ee13ec452480d9032203427988149b0301c40368d79891e13926b5c21d0dea04ea6b4c0c3063e07726b2c0cf018611f430a84769ac3108c34d4831862e0d22400c8311001357e29f869a9aaf3c4c83a4d4b80e201bc2c185ce89931a043d284c88bff17f42ff85c89a730a2c3984d3785161fd2359c6b321e534d60f08d33852e43ca691c129024a15242594c59809a038c04144b78042009c01680331eea12da516cfa7079126d622883c89337108449bc3590811226e07c818302d1226618d8f82912f14740b64895837603ec09d4891867a0d0c18648898202007c092488785220872442c1c10275065e0cb812c910739ac7bc487190e2220c48b81171369220e089811b12c121c649b899b022a28b2400c7f91022046c400483190e220c408b883890e30454089887090eb0c5c34d486fa0b60fc2171c371095a1e643ce87c10e9e167432982e290db19343278f1e90c31a5c836485f835a06ac02a80aa90bb16140b58dc90c012166202842e90af1e343e148558b4e169402f8d80871b0c8430e80a505010dfe1bf838d0069214e00e90fe90970164057471d812a024c38e48479af21f12101c20300f5210e3c9879f0995210643e811b109d20fe04a809302d6023c016801b0c1e211a3c8c79b0f2120d6309869a8fff181c304860b0c71005e76f8eeb002e20d441f885510821ffc2a488568fff214c3ff82d70052006c049809110b204a4284811705c21d143a687510f36368c42184a89083214c3ff82d71082216442585091e512106420885790e6217c42987ff012220bc1d6811302c2366c098885d0d5a1fec430484b812a024424084850a6a217a423c42f08c20e6a421c48510ba1ab476a48419006370a41fc2c1063a023c0498fe69077166c41bc7c10e9520d600b8eeb10ae226c419c31d011e024c1648efe90170b4c08982e0900f0b4c17043ad8052006c09240179dd63b7c00b83ad1105200e18f808f01223d1a314c68721e90eb633c80950052006c049880b10de0b4c3148125106e044c17087450e9a1e7c3cd86ad11320eb44488873112e1fec44a84fd026212242658d9f1b4e14746da47fb8a82333a1d6c0950a1212a477d8485112a0eb444b4629863e0d540ec8ed6802f3bac76f808f0126024400b831f06aa0d1c19e81d9100622243fd831f06aa0d1c19e8803019202540478085012600ac40388330c5220d412e8d2705da355a41ace2705da3b9a314c225046218a2419c08f01263c1412e8d608c5316b40de8325065220cc6b28d271abe35a462c80650fda037c6b185c51ad618f431448338b5a09740218e2719963c34784806501ae1c0478385c51e1e1cbc31486c50bce01ea314c4370c521edc83b4807863e0d541a3833d1006032404a808f012600ac4038ec11d7638646a58ec51d7e06f419282250462019406d8ec90b5a32cc3f68ec30b8a3b2c40bc63d0e5e410a403c0950126095400d802b102d200e12a8095011e006c049802b10060bec6b688171a99200e12a80950036024c0158832802f09547758edf012a006c049802b002e0d1c19e8ef11006201c419cd391cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x2861e885eb0942009c00c807100d61294672839708163a8427f806d190e051c07b8111019a00940be854b0dce317402087fd032632640d781bb06360c8409a82530de23334369809d0142036c46747fd80d601c462e8111195206c406c87fc832701ac0388b8503261a6a373c3d1004e006421383968bd701ac038806d190e051c0888023116e17ac62e86e7193205e40cc8811199e2052373c06b00e201b46438147022222dc2f58c5d170a030c00c86e70152029c30e8839085220f446381611856224a41ec61d1c1a22ec0b08c2b111d20e641e8e0d107122f6035807100da321c0a38ca902fe1fe2373c06b00e201b464381470222204440a8549199d17ae035807100da321c07b86e7193206ec2f58e6c8dcf0104035807100da321c07b806f1986008c0bc875702fa047c37386eb20221b541d7813519ba02cc185809b18da333245bc07100da35c445b84e10abe22f428588c09cdb01040c1811e83f7009c00c854103f51ff6035807100da321c0da80f700de330c3fe81cf0e2a40641d7833519b91ff6038806b030a3174061807100d6008c00c817d02fe1ff405348db91b601ac038806d190e065c7368ca9028601ac0388ced09f220a2736c06b00e201b4643857719de130c67648db80d601c467684f309f2236a733c5b50516038439883bd001e005469b4e5f8a8e123c25c4de988561a6a636c259119f096c66a8233196910ae06780c308563c1c23c480d80e201bc34385ce8fef05f405f47e385da1f4205fc149017e01da3eec6c500ed027e12e809e8f3b008c3ab831b02f10fe60a48dc6833b1e743a782e6832f06741e88027004600640cb85430a8a15041cb83f902561f721fcc023003204ac038806b07f231bc1f08de887f30f6c1e98c6c832f06740cb854d1cd60f4406780c308ee108c1fc880d0fbb01c40358c731bde0f5c6f543f9833a0f4406780c308ee151c72f419d80da1f7446783dd07b6393c1e8819707f21f743f188cf07ae0f741ed8e6719b615347358f571bf23ce443b819d0fee3e5c0a48eb69ccf01bc78148cf8fba01c403688cf1a7339041f28e44919f065c1fc87dd0fc615341e880711a7205340a48def186e3abc0ce88cf1f2d34e63ee819707f21f8c2a68e6b1a72130c40a4d3987a201c46f78c37033a1a6c467c8771cad1fde21c80610386131c3fb88c981be0a2c3dc8e290d8a001403b47e38a9a39ac3f183d1019e030c23b840b00de01b403080230032233c1ee88631bf23ce47818e4f082e109c06f828b03863da44648d96919f153473587e307a2033c0618477081601c4037806d00c2008c00c8def1e5e390477b8e5701be070c1458417084e3d646c588c99d3a00e43688fe301391f8e1e8880c8fbb0fe40cb854d1cd60f443f1880d07a2033c061847700e201bc036806b00c233646768c8b198e10e40e18cfd07aa16d46738417084e33cc63087dd01b634e23f1c19700e201ac4648ced171215343f1819d07a233f41ea8ce710ee1a6a464c1970a9a1f8c0ce83d11dce21dc1e88ee71d821a6a452c3d907be33920cec19d0af51f8e038806b0fc5174634d83430af50fe6038806b07f217443f1cc6f1cde31ca2e8c3f91be201c42e843f9832e0fe4452854d1cd60f4406780c300e201bc0368233033a15ec23e84770c8a17343f183dd07b63c0c7278f6f098e16e446747e380e201bc0368e57082e23241f28ed91d5e390477b8f610fc63d62464c07100de01b47b28edb1df239147588f5b0fc710f414b87e2914b153473583d1019e030c038806d00d606742bd847d0c8a22946768c871952130c2b888c8914b01bc03885cd0a9a39ac036806b1cce322c66388a5098e233a733c06b09820f644648571195d0fe61fc81969caf395c7a883e51ea5395e1f083e31ebd0fe61e8807107f23b0476b8dd790c6316e61b83e11851218e1eb83dd07b63d5a1fcc54d07a21a6c1a3857b1ac9065e1e88e6d1cae065c43183d707b60fe462d83d107ae0f6c1fc8cdb07ba3d5c43b827087f30fe42ba8f549b9307943fa4c5b9cda065c43183db18b606741ee806f00da3adc7818e4f1e7203740a481b50516430c19a8f4c9a0707f41738ce9906e167a62dc3d107ae0f6c62d8cdb9d8230b262dc3db07ba0f5c1e8869b10ee3d5a431ce57032e218c1e8807100de01b42ba857718b6390477b8eaf186e03740a481b51ebe0f8c7a888770d360d04797828b21860cd47a04cc9852240ca62dc19707ca0f8472b88630aee15d41e880711d623d4c61d88770d36316c19a8f4298b701b40388e45036a052406e806f1ca63be243bc0cf018610946e4847890c701c47ae83e51ec5216e0e090c2833b008c00c819d02490fe60138019096207ee2a18396832f395c7368ebf07a2033c061807100d63b3423c81fb032e0f641ef8ce51b920fe23fecc99063205da1fcc06b00e22e14765419783f6030c1e880cf08f215d4038806b032e0fe476b8f0718ba0f4c62d43f98186033c23c806b1d823c1c631419780de01ac66481fb00e201ac42d8cf107a23b0406180cf08f237247ca80870aee01b40358061191e32bc262814b036a03640cb86451a060a5c21d85b907f1065e0358577195e03640368c8f02960f446e4864919b6065c4318cd304b21ff2431c0cd004a094c18385fd1d3d065e0358577195e03640368c8f0296) (ReplayFast.packedGroup 6 0x396a447c53f18e1219630989208f9f035c3e748198c1a32aa25fc055097d1c1e15087068dbf182c41e860d11ca1b7c40c8087011a022c308888f10c922b602b8210912716e435945738d961c5c2b981ce911f07f413187390f1a1042443c089011623c243fc45310f30a94069486ba16e01ea42dc6a511f521160fe8262907b1aac414c6a71201206640c86130c3220f44574819903222b430a88e50d4e23aa40cc8190c1e182c45748199052206241ec6ab116120a6043808b03fa098c39a82d1105220e632982de9053022c04381fd04c61cd43df859b0bc2183c4584821822e3bea40cc6a710d6187445a46df8c161b7c43c48158a5a182236fc6a710fd160636f8003001e1602408c6690b9d203e2c2860d0b4d20267398602900b0d341dc480181d202b2377c2571df91ace37786b28ffb079444347f980b604aa3fbc11b125e141449d47d792222434282891c86a70d4c7698e5c8f3b150425a47658bc617742f38b608e5f2b0c1b78ae68dcf2c441b98ae48d6b17542f185e1158117ae55d8e8f156d15d603580e3087d14ae37a813889c3038c29544c9892214c21adc66d06b6122e2c7803488570d5c2d7442986660c5c18943a9889614b42b443798a8a0c84775430583d2089210ac24d04f907ee84d816c832f13c427b84fd160502862dc8d32803301b40508019032e0f6c1ee8e4e832f01b40358c8b07b2323a067c52d02f101260da80e11c51006600c80a107ba0f5c1ed8f57014201240cb8019028a07ec10a80cf07a20f6c1eb8cdb07ba0c1443b8f951d6e04442b7814500760de43ce8d710752202418d8800875306d406e802305f21fdc0bb43798222069c3fc8353830a05fc69f42158a9a131c735881483f701240508019032e05142bb8e6b102a131c067c0a107ba0f6c7b64049809200640cb81451051012635688e08033065c02481470142131400c807100da2054270857703f500660a384c502220f44038806d102a13840fd87fb0abe3b5401380191d820c1443b80cf18aa0e5a0fdc8190a1620a2067c11100d6314c0d387f88093065c07b80a102220f4403581fb06a632b40da80cf07520e9c2198821102a04d46798d690de210a440886d319ce0db4024880f0bd6107463040cf83f601ac0cb811106a632b45c4806f198e02841e880cf0186018440282ed19c233f41ea8ce708520c146798c6106a208540c2840b0ff211dc19a85ba86a707ec0358b8901420f441a9834306f10d4e03585771cd633ec263881483f701ac5c4819707a2050c65681fb02220d0c1bc857909760d4a1bcc0cf018611dc6b28f8303b907ee1e8806b032e050c656806b171221dc1bc81fb0aee17421bcc877019e030c6b08476842b010404380f7036a17ac06c86d50da2406435b87b9042a04ca182c877019e030c00c842708ee3af40fd869a8347070c26381348143068c0508071068e0c1479783e51e610c160d1819701420de407b814500e201bc18283e51df23a443629011075e0cf47a14305828a0cf41824429804e006420b8f891ae20e5a1bcc07100da34e21a9c1d910010c1606f807100de01b47208ef71e820a2c42d42eb8466169a13bc3e31851068e050807103463ac403883e51d5d09a60e08e52817f037405f41a380e201b40d181b5036e38cc19a81a3036a01b403881b91c862f1c0508197029e04441e882691f2a15d413b842b03621fe2134c06d00e2053c06e803b07a2033c0618477081639141f18e3900ee109c3638d2b0da617aa0d1c0a1032e053c06e803b07a2033c06180710046068c23b8d65081609a417583050d36152c29e842302f235141a983e306f21b542f58d8c86f3053c06e803b201d0d4e0388d7f1d0640242f5430582220f44038806d0cde1a447608bc718522e640d880f7030a0de41b8884485d7033c06183d11aca11dc03884270852316c34d4269860a0f4406780c3034611dc20580a1032e053c06e803b00e209a41f182eb1b1909a618283d1019e030c0d18477081602840cb814f01ba00ec038806f04d23564175ce4d0bd509a618283d1019e030c0d18477081602840cb814f01ba00ec03880770d8a1b1c88486d30bd609a46bf841705d509a6038826905f20c1c3b28d3a84d30334037806b004a094c396826904750bae0a780dd007601c4036806100ee1b143639011200a1b4c2f58d2b1b1a36246b180f70fa61f5c1f282910d6a40cc1758e9d09160d4c2644305819e030c1e881a308ee028403884271cad09be147872e834702840cb814f01ba00ec777856f0142065c0a780dd00e201bc0368023039e05f40c2826f1ab23514695817704ee0c141838d770346358a13bc17d004601c40cb80a104de35140bc8539030a0f4413b88771afe0f846c5427780e22e6434d426f82fa01c41e880c3003202a42a18427083a09bc13b8c291bd109de03883e1186e030c00c80a90a860f446f4426f818605f400c80a702fe053c06e803b00e201bc0368061004609bc13b831902ee3a247318e711d0639a4701834f214603dc35a86c6814301c4035819711b6028467645eb830a17aa35ac08b03ca1ad22f5c0d901390286035807107a2030c01380190bd6128427f84a519ca0e5c05087fd0dce150c0ee47fd80d601c40368c87028e008c45e881510323264270855f02f11b9e750806b00e22e140c9c3430d35)) (q (ReplayFast.packedGroup 6 0x352c7cc42b98cde14fc43a4027849a161430886070c06113404a866f0812009c12683210c220b1c81c831101a60ae414081990d3540e619880d2a06f18442a28fb09e1302541908fb5061a05cc19880d3004e3c2420442c78642028c163828095f32be481b850709da25d257ccaf912d213ec5525037955a13c44ac50339ac2148a818cb3309f22b1a80bc4fd12c9403e80b900f0a0e13c455549e9962a26442788b30924727a42828509124527a64f4851112493fce0148ff2924f40c42778509124d40c64fa84fd124940a635589648837106c34d50218d0e172a80bcaf712ce13ec551500f92ae13b44b949fd93f227f4278892a99d333a416f5009a0be1392803c6730cf229d2521c5d70bc2290a7ffc1730a693fee50481fd14893fe62ec8b6a914f00644534ff58fca1a327e4c3731f913fce00d8129039d223e2af888e9fe328340fe8a489fc72b243538ac49fbf2d2c3538b469f9f15342bd4a5d8cfa19fc52e4465891211927e5c0c70ad93f261b88a9688d311a422b80d29f8b152425a4b1f92f613f458f4fb789ea3eda7ddc50f12c13ede287896c8c9f13d4578458d8c9e166a245c58d09153ece28489829f57163c11085ce9edf1a1c1ad46538f7e0b4417382df0222194c7b784b884c30ab41304fa38ed61b424b5c50909de25aa7cac6151131119634284649eaf3d5c3a244658262119254ac37306e22a527c9c2d31d11119623285229f0f15f42ce4f838f2212aa7bfc2d3022e0b823bec77d0f853dee02d81e69ee315241774f6f86ce1672423c1fd04c6188417344cb8e8e1bea232c8470995115622a846484ff01c413f4f2d85a63cb278ec54902e63c727b6c1fd1ce51e8e244854f0f46421a78fc2d3090a3c7a7b5c1ab035a3da602a81289ecf045c75048438906210a7b2c0c70ad53d7e2868aa29ebb042409f4f5b908e3dc27abcfcd0a453d5679b8f5380b206ba7a8c4890a9e3f12744c1171d112cee3568b3a9e931a1c7a44f4f878237a27a5c6130b553d261e085ce9e83045c4ab4f37835606bc07280aa9953014c11d4b05841a16aa553ca9d0a06141c5594a2b960a142c5524a1f960a143c4b44a1da12e3e4a490c921144228dc27f8a2e9243287c490850b1439287e50f850514552a764c0895709fe259a54dca9d19522a6c79b4a9d953a2a9c7a04a9d95de2c0c27c8a9c954f13bc2828aa69e8f256435289569e832acc2768b229e6f2bdc2798aa29e6319cc33c867514e13ca611983489e2f0c3c188809305b53c3e28784f50a1625324a7c94f09fa1444553494f929e13e44b542db85b20b6c01a41cf8122023c0d7411f823e3fcc0e748358cde20d2786c1d706913c26337861911313c1e01a82d906b51e8e3d787a31f89211e3d187ae8c9f193c42340a780aa029a615c61718552c6e41b8e048aa7154c58d4f0181323baa6e8c53b1ba13bfe1c784b29dfb2ce43548b4a9df7156c2a98b229df319c430a854710e93bde2ad8b1e9dd70b4c0898fc903153b9e352899e9daf14ec24884b31ae20d6402e83989dab162410385a69da71a1c3364ecd822235c21b2c61306c93b2e16282849d931ab45a94ec195923afe3548ab29d7b314c71c4eb180be0e6a6a7c3731a9d3abe08a893c9d47196432d85c885c7141c1714ea19e2e12b24d8c7c90ef126be4d886a5135d27c64f986a513e13a7e4f186a513c13a4651386a514493a3e16986830d75390e62a8e429d133c5c4104e8380ae02ba739c2d305bd39c64cf86a5133939be50886a9140139b62778501163d104e04c841298a71ab46294e6b8d4a2902731c1fd0132098a62ac6ad18a9396e56b86a915d9395e5b486a916a119563e187c50e9e1e6c32a82e49cab09f41408e4580ae3912726c2c5041609f232ac6550955391607480a898db31b435486ad1631390e4ee86a9138d38e652686a9146d38ce3a388069c1b2d442758b289bd31a1c2e449df863a277a37ec6fd0ecd359618e8d649b13025425984b506b243ea58dc555163535fe07f8124831f063c2bd4d779aee1a9c3528b149aef2c5c3558b189adb35b46bb86a70d4a2d626bbcd6d16b61aac5ae4d6d8d521abc3568b709ad300c4010812888cb11940694d6585820a1224cc499006907d60fa82f086cb0d941ac85a482f304140bc47958fca1d1c3ca82e10caa12a26b1c0f108f935867e784aa9ab3082c2d54d4d8236045c48f4a9b89ea142c54d48ff806a0b6c24d866c91f30b443d746fd8dfa2f72478c6a90d5a2a4a1c8c8f103ea41aa107c391041e16a2479c8f30d4e1aac47f48f391f21a944794d3b88ce34aa69cc6a50d56292a699ca4d0d4e2922695ccc30d4e1aac5264cfb89fe140455d4cdb94621a945174cc394961a945244cab805e05da654c4ff0a0213ac5554c7189ea2572161c2c3050931b658186a51609316e4e38c558d4a2722629c6a514712afe0e38e54956f1a9449e4a178ce619e450b492189fe140451048fb8a02140c49d415f837a057a472c0db1e01236e6b68d4c89ab019c26a46db81ba1b6a467c4450ad51b260e186c88fcf037c3f34575811e15d210ac6110429231e07c8e6c813f010c04f486390c6395a42ec69710b9225e0df889690b314f442c48c188763a8a45ec5d7157d22ee2418f368fc303843f048b7886e0ffa45ac4330fbd15760e2855c907f150c41f48af8552) (ReplayFast.packedGroup 6 0x3e2419980c5050e0aac23c87b90c263a541cc83571d1a3a2c1f28c989c0f381c63b83e51c11380e89c8c9d0292381a19bc3370c8d2b8e2a0857b090e12d21c0c1c70a8215ec6bf83d1030a06040be8f8b0a820e043fd84b50856121c1d3cdb718ce0f6c6dd4381838e19c42a08d7f07a205f42228ec506920c5c096817d038e19c42a08d7f07a23e2c0c084451d8a0d2402e8ae3063a1a5c2b78381227e0e0c74b81251c06169c1d385831f21380e017912f14ba08a47d78c991c0639dc73e87e31cd10e9e07a80fd074d44fe02e83d11d030e640188124870312bc02e86710a8235fc1e88f8b02fa06042228ec507023a040924e979d2e0f6c1ec8c9e9d2f32741ee8e969d030f442b780f501fa040474083a7a0ae0e9c0a4814b19393a062228faf1f2239ee2c5866c874f0364043905700ca06d40e987150e2e415480c8135227e13141d38e811cf60a34370513f97a2326282bcc771c0e0f6c7014ec58682191e34d84250c8e03cc23c4d7f9d8a01740c080d91f1615bc2509057227e425c6bf8c771c0e44ec36587a90a321a2c7044d7f9d8a01740be8d7ea28b16d4359513f82fa35fc89f50579d8a01740be8f8b0ade12846bf9056a28713142895057836a04bc02e818101b244fc82b81d30e2a41543d3913b0a2612f42628c9922830fa4215513f830205f409280fd2272415a89ec35108660eda89dc03900f144e60aa814b18ed415e06c8c9d1c0e00e40da814920ae074a762c79d038e03647c587fb030a06040be80970a8215bc24a857b090e319c6dd803902aa01e436587171d8a04fc79f5137932a44b63538990a15302644954da1803a44b2180c2d7060131ae6d090a918d544d63a187e0a267366c0a48c66a263017c01a8383221d44be2d0910e8acb078c12b8564823f344468581a11a1d03de07b811ea25b00c41cc411f836a050c0c28041023d44ae14482b49d2b10cc21d8e94a253013c0945127969a2c1c2808b60a24b11241af911aa24716cc69a87290f9617a2890c731076e003e007911f802a1fd288ec6131a59438e30690e28c47185c3115119880a1c7a2b0c561088214ba88bc11b100d1636325858ca227037c450807aa22311c4069510f80be0842886c22301a527de088879c925327dc4948501124927f64fc8a010a0624aa4fbc50f0a1227da493c92713f93e562d28f95082e3b42885cf7509654416220862d0c01440e32884cc8937126c2725101862e42cc1a450ff8b8a0fc287dc05f1acd364e20e8d92a1eb1b7422184de9ffb02440788ffca16b018c85a50f181da01ac7f550ef81260a8406941f784a607dc30046db8ae206e436d4e2f807638ba19cc3390d35414e0e190529b43053c0a48da0a1d318442c2820b0b4d438e2c28602899314ec26450df8292388286ec0df00f543663658078a1af3ea409a508782c2421a0e6c0dd039a415e82b80789f8715247e150d3871236ca6c0cd8111c142fe0a28143195d42f630b82c90c913a1e0a18e869e17182c7854fff8a7e3ffa6acc61b1ab1085618c8214813f036c04f48598c1e2162840c53921011fde07e813e865b06dc196472d822a1fda135c26b0e5a084415288189ee716e47b980a09d0f06d474350bb8e4a1b2c03b800721e542e60278082a16703c483250af9fb61d2483a42c381460b0a84ac08f012a10ba7ccc091012a14d2782c8631e0939363318665021d083e10783698a96426a107c6131daa19bc84a832104160b1472685ab0b4e0a1404986690cc2161c02c80a3041e0da47cc80231569038e07180aaa15b161c1c185a4a12b184c337900f212942a60a7814319012c1630983931609228e27e85111145403e18f820e95f3403c3528af8a143170c33645bb863e07642dd509d890a12aa768c6130b0a21547685095a12a426e309866f1f85425630990950d320b3478480c503ae0ccc1a450958c2619bc18d82b70c2616142d28f5f0cde184c83d858510aa181c2d285a71f820c6c1668f0903ae3ca439b8b39034d42460d881ad01fe399259cc05d02512c7677d8b1d1671420e18581a6a103157c6ee4f6f891e3dba83dc31b041d41e61d58b34a0e31d3c837c7eb0d1941b61c1849309713c2e31586029da33e9c4324ec78122024c1894eab8c26169a6b3c0951d5535466a88f0b1ae6096c7684d519aa2095c12e8d669aa3354412c8ec6a043173481086fea0cf4454299505b85320a7c301504b8532094a821c05f0b493aae1ac80349bc338546e58de118e53a1e07b813486cb161430986030c0e18b41b28408928714044a14e15995a322c0a78e14995b050c0a28cac9c7f3aac6738f2b1bd638fc74350418d4a28aa1b1c363081140f62338d90a077113c1e450279d6e33f479c8e4f0fa23c0a7d3c5850c26206430381eb1f293e667d384769e1f0a243f6494f9e1e253a7cac6070c5e094a7afc059204d13fe4f68a0109fe27e2784c477088e1922464c0671191193632684a6963b155458e4aa7954e2a747af8b02956b15247ba8035024212d2515cf09156a28aa784cac9163213fc5ae4ab58a0a140455a458180d216026a5c8a700321a944554a5d8202040c336467382ba1e8a201c6110d350e363398a5c82bf07940af42b9814606b2107c5450d35009e30882b9004e19bc12685850c22181c301844d058e3c243328095041e0e342018f9505b6))) (q (q (ReplayFast.packedGroup 6 0x91c0f6816683ab07540aa81491c6107560ea8c8083db1ccc0f6912f0cd90ba61e8826f888a3b12122c1c701b23e2c020841f020215042bd805d066e15bc7c4851b0a5a380c0d981d1024a1c4c07a900302d1000612283d10ade0004212882704d7091c0b3c16702aa437a123c0d9220e3e9436b80b9017f1c5c0e8400187a2017406c88750d3604b40928e03005e00c40d981d10e261c6438886d30e86441c0008bd1017d0916123814903ab052c66c400184a609ac14382a50002206404e840b073102fe358803902aa02fc71541679972052c63d4101838e03647c583370082107c2b781d50e2a1c4c36982e90dd6206c080826f02ce19c42a0857b088a1c4482a8875025a09141fa805d1f62191c48290470a291ac66688ccd07b2334a323c1670a8219c47d881c701b23e2c19b8041083e15bc0ea87150e261b4c17486eb10360404137857b088a1c4482a8875025a091402e83670c8d0006043800100721ee465a8433196d191e092890b120e00bc83582530e960a9440c86010f823e1c48b43f7805e04921fac5410ce209c2122c87500860274205824501e60b3423c42458086026c12a9107010e091c35b83f7192e335c66a870701f60d443588cc082cf09bc080881b0dd60ba42b7833701b2075438986d320061c5482a902d083e071c2a080410af611147c586710d2e1094323834907ea0be44138245220e091c0b38c94848f38c464083db1c59091617c900301b2091c39b824502ce388463d83db1c39209e02e85a31d01091e17c85150da640d404d80070072091c65943f58a8215ec34b8671088a191c1a48877084a12bc02e812d0a6a222423986130c86185c7258399006600b4018876d054e15b425e885122620fd428a80390135145604b8d510a2a209a444c425088a21867ee847890a31adc1fb4827997a0f6c76d426f8dd60ba40e38541008215ec22284af00ba025c3388121063e200c0e6869b0c8e109443b88610c221834305839908f200cc062847f04de3d1419986711ffe0c247b78fca903b1a944c547a78d56264a28ac3d907ca3b0c66a41018dd6071c2a080410af6111425780970ce201c41ab8faf1f2210ac2af8101100620740e641018ce204043758357038e1504020857b088a3ebc7c8805d01b20cdc2b781d50e261b4c01c809d08160e642c188c686b71a9435589da82031bac21584bd0ade0cdc06c81d50e2a1e9c80c841f1f16128408080911006214441386a50a2904062a081c7008215ec375842b0abe12f47c88357088a3ebc038881b0ade0cdc06c81d50e2a1e9c80c841f095e3e2c04b8671094220740e688270a2a0d6c07a8101111206d409a48898cda160c64785e5122d0d6e0e38097039a0d5c038805d006a3e442228faf11120d6a413cc8b193a06d4412c0fb0269207602e80ff1e0e1d5a40dc81b066e1bac2a08671121a0c7c34d86ab0c16255240dc9570dd70ba42b7833701b2075438a9055083e010402e8f8b010e0f441be838907d244ec250856f03aa1c543d383d10dd611b438c874320b240b4388890f1006206c4138825130e2ad47bc81df050e246c28c85d721e6263415a82230576330240dc803063e12842b783d10dd6071c2a0846f0af6245440e881b156a3de4143891b0a32176c4c282bb0442173421f83489237322c6768cf3036a10cc3dc49158bc2175428c8ced227a33ca487c9171236178448e46eb991e33f48a18cf085d315040e380410af63e2419b80970a5a073420b890f06b20fcc02e811106ce19c437583990c1a21d4485890705d241d2375c541038e15ec7c48337012e14b40e686eb123d231e52e81248dd711b4353891a8d6f010c03b441fa12e01021fac3f707ea32da1fbc043220e332c04d43f5996232fc7538cb4839b0c7c0d640419f16071c0e6804102a2326c6f04381883e112c296893681ef33bc28e8cea808303647c58337012e16ec0e684a10ade03dc02081c703aa1c5437588c715c6326c63b40418ade03640e68041066e053c77781d4847f112c49b41cd9f16025c2dd8337047e0e0401c83f5038e326c5718da91b3605540d981cc87eb06d40a481cc87031fec64d8c73194231940a58c6f07d2243211fc1c7012e16ec57187fb07a210ac0e380d91f16025c2dd8337010e15042b783810366074438a87130e22400c3698d7f18de00e404e809b0af609542058063036615042228c9b096a35c46f78da506c605540b380fb1bda245417c83f707ea1adc3dc81df047e0a1c1298dda9aff0cdc7c587fb012e16ec6bf8c9b194135fe7c587fb070206cc19b856f00720f6c64d80bf1b5132866398c65029613144894c9b8ff6150425a8495027d319e0e383a78a8215ea1c0c3d108560e9a19bc1c702fa06040c28d7f07a20cdc3fd842b07022b8c6dd83db1b6d0e0619b81c71f1605f40c0818515c6319a19bc3811f1605f40c08d7f07a2071c2a086710af6111419b8e0905f221d464ac24501fe01740924bd184b23efa137c60d0c120d741cc4245a12e03642b78e071c0601940da81d30e2a1c4c3889055206a2f4464b8245192a17dc2fa8c9b04de3282122c25905120912704c381066a15040e3857b02fa04b43388d7f07a203647c5818107020174043856f0d36425c7018e07036a074c38a871120aa38242158bd11cfb3a5c64c4e0980ca109422283d10abe) (ReplayFast.packedGroup 6 0x142e0ec857a8947144c49a41198e2619c43378871039e046425284a30a161c5408d891d0fae242433c82d3121e24642bf872d9fda166238ac50b11f6241c49a872d0a2724ec23686ab1271142e2848117022a267208cc671039e197c349850b023224c4509814702a22f3c5f0833d091a0c3c6138a3106522862285c6711222051c0a886711342197c3498bcf17c2123419e830f184e26ec19489a88233246c338866f10e2073c08987150232252c285895f171a0f84618839508ce40a208cc1cf0ce219bc438891b0226046438a83d1171a01f436587a90d5a144a38ac6710d261a3c11c823717de07f4492828518b2138423190288e2719c438987150a1226cc0898a2892db078414590f2884310841ce470587e203a4213870492430fa461848778cde28fc08d89ce90831a3c324481b823626aa38aca330ce22bdc08d89bc8c67271c08d8b0289ff21dc32c865d21ea034a15ec671124219bc27f81fd161633ec5a841cf9036073c345871510ee19bc338868f108225b41ec83e507be2a9c22f847308ce0e546148b83010600841a28a9f0c660af40694ae38cde19c481242bd857a192254fc84110ee1a44347857b0eda0af44e5c62f0c9125b63388aa312a33d0451049058d4e2da2428c66f0ce2241238ac66f0e2a2144282850912aa17844a848518cde19c442885110bca2582428c66f0ce22a7c2f08aa08e2b19bc338871510a224165858b150bc62a8a428c11704e91c5633789891322178c4ab42759276141c51041cf903619bc4878827039e09d4428871484eb19bc338890c839f073c143890f104e197c349868f08da0af432482a505560aa4186896d04ea25fc4828503022e28da4bfc9810d52265213acbf5180a079460e83e91f16307c5c08153007609d24b6c671094a31b2482c67114ae2c641948a7e9107158c44148278cde2414284896d08da209c4c2897d8bb6261a4b6c5090a02245c2eb897a920b19bc338890508da25742eb8fbb15f9257657f850f12c521464288a3f0baa292248fc93b03fa262248dc671145e259c08989b8922f1404284897c922726e408b899c904f24142f085d71225073e41381110d221a4c33881cf10252456280850912fd24365858b150baa2c42428c66f0e2a045c4c885d51311209e4878877022219bc338888901a644447bc80f1104e21c44868851123a26e428189c6921b175c482890d122714244c6490f90ee19bc32d86590ce219741e085c90b9e139426f82a908a6417c76f801d0062034c04083f108aa0e72486c66f0ce2176c2f09126920b19bc33889051217176c2f08b06920b19bc33888939612175c58748898cb219741df844509bd210608886910d2619c40e78841118921de32c865d00da01c427248518ce221442ea8b1502362922428c6711622046c522482fa22218e2416c9d50baa2762413c6910d26073c0d880e901a5206e338868b14662bdc08b89728e3314244b64715931e045c52246338c6642ca389c6711266244c08d895c8e0f13142618c38856f19c419082b68dd7297401a46d7803e41fa35bc20b0c36169a34cc5471dfd0d8e24b83628c8f0a347d245939fca428a28ac5e11395107e338853b0d350fd634a869905010e062a4910a81c70134071437780ae36421a0c7fb0a820cde02e84b285d30ca416b82fe8527162c7854273883a01546c8426f8a9212e2135c62b0d79091e04982a52165091634986910355086e597898f09e22c4210cc295043507b62da82951eed074621d8892827b00fc1a7840d06ee04b606b807a8203110c1e640cd86de1662030c0611a2d01060208d0c817f086431c409b9a3636ec0c08dca80c3371c0c08db6808336c40c08dbc804b23a443481fd10f900060e385410ade19c404b8f8b066e01042bd841f0202000418f81cd0d360e04012816700c20cec12381d480c303647c58041083e04042a083370002071c338831f0d3615ec04b81cd070200940b380431006111402e856f06923b141e8837d07d202fc22280f3219a036404d90fd00c204f42fa812d029633840668cd0827b04f46478c87190631f46448c910b6206dc14a8433224104f60da814b03a233cc67f8cc71bfe1c42096cc8318fe0336149813c817f052405f409b819a0a7c14c8ab50b261822012c1c710060c7c79481c70af6017430885a3084a443c012803303de07ac1cc846f087e1822000c0d91f16010420f81010a82017419b856f0ce2000412a8fb10c3a026c0b38273104e07540928029004603fc7bc8e03050e06cc15781d10e2e1d0204dc0d90086026c36886d720ba1c5c0e880b9036e06cc0da8e0301fe04b417c8e2303da0554715830b1c6d07b66418e9918fd00067c5841f020200040f68166800309142a081c70af619c4137856f01b23e2c19b8041038e15042bd841f02020914021826b04b6000402e80870ce20df41f482e900ca06d40a4814b03a23344388833b04e2338411685f7198e0a5448d42e9817e31fc19d8341024a00bc01180ff1e2e412a05fc155067601ec71b86cb036e02fa135c0d9105a20bc04d87cd0dae1c5c0e881b7036a320c0aa8e36848b040420f83371f1615bc0ea826b03db010402e85410ce20494017910f0b46091443a885d0d3500060e38f8b0082107c08085410af6111425783370ce20914174800103aa15bc1e883571f5e)) (q (ReplayFast.packedGroup 6 0x346404a90f090d7185432447f18c7a009414586bf087a34743f8800703ca343c15190f110d6313a3f8c63d0b660a2c3f890f2943318f42d9828b1432003487987290ed2189250cc28b00ce41dc3db8624911b16cc44682038006003410149fd9a0a39e486149cb8ef21b348658e1e938f346c1ec8d1e9367313c4d4c3db1a352686155884e933f267c684905f020a341c0de833d1a25267e0d9894b891a341a49cc0a11a2d24d6012863d1a220a743ea49318b720d3421d83bc83c7078c12b81ff048224be662907286430c8405181b09253410455349258a12143c57e491b94fe140c541491998da3af408d8e4283e7134426b81f2922305340a981551b39243e06e9050920739bc35288fd8d5a280a47bc8f704b6095c69448f79a4a096470d48d9925227f246bc85512d1233626e866c9197038405848b997da2efc5f488b9174922fe6268c3b0b722ffa45cc4c5023122ce02f839c82570154095442180b219bc338842091530174095442186b21082451c66f0ce2007c87b488d852e433a162c2c505051c1e5e38c3717621c1c08c4881910216cc2da8c3c910330042d88bf890e7016457145798af23e7242acd4d1d5e267a427c6690bf610a241fc0ed217120ae305905b1395208e18f8126903f21541ca4813891e3b4a3ffc095012604721a9c35309de14044654353917213d445f41298c3220fa012c129004a1a94440409b86a6026a094c82b103e20ac094801b0052204c0be81250ffe208c04780910226026a411c025103e143c27e8823004a024c47d884f0bae0a4c46c48238ff611b4451481f804a024c47d881e90271ffc012808f0122204c0d38ef0902704a43ff808f0052006c04881250a920732094c7ff004a023c014801b012204a40d38ef1004a1a2c409481f903e0a4c2eb8822902702443ff808f003600a409481a71026026a415c0250d5620aa427c8d70ff6233241fc547071e4252415c0250d4a23f2408c38905dd1f2e2a08cde81ef024c3e58669052603da162c01b00560b123ffc33d113d0b161628210804b0094788466b819602540489066804b0094335809305251f2e18b8ec68f0718747c24025804a00b400d802b005228b4236866a882b199433485c887f30f941ee8f1886ab026420a40618eaa1812012c02510fa22341698029003620ac82f8355109e049408988070e8a1d4444f833d0646025404780910f0601846a08f3f07f20cec7cf81bb02923c3c6e04355913e0c7c19e83548f0701cc3c18145029e37f23c1d1331b591dce34281311dd11c7e2448e8e8e3b054c70a43f98d060bcc17a85b507f119ae47b86a7120501866a28060804b23ec01240418462173a012c0c90182006c015802511d2020c33588ef044a175444f801710fa0f44415802900360cf418b8355109e049408980408cd7227c0648093012210a411886651021010604780911a82010403085b5199217b43e5872889d3095c68844d39a16165c68a42b38ad614e429a4025804a0324049809101ee19a4214889e81ef032c064809501261ffa012c0c90126024444f80250cca10a2012c89f0192024c04880250f061722012c77309a61c74159812f113e03dc06580c9012a006c049802b0eaa184438f866b09d2009238fc0c901261c7a3c1c66908511dce269871d056604bc07b801b00561dcc33584e910660096012821111a2131c65d47738126227c064871f812210a2269c89f1e22032404a8093012214e429a866b08510ace2d680f701960254047802d00361e0c2698c5119121c7428d8873056615ac38f8c85107e0e7238fc35108660f542068dc3076d0ace439851b012a32241a88433011e3144016801b012212f424b83bd0e3e1dcc1ce87810566321238ec4d3019615a42b686871af223a445488b289a7032c48784d3122215a4474871d115222cc84b8cce9153119c47b85e308c222a2459c8c511d203dc016801b073a22cc1f8837311520f6467349118196030404a802d0036024443990810e3e0e741f88476921f00a409f47839dbe1e0a484c4bd027d1e0e07b8c8d012a32241a8809118ee10e428e85ad07fe10e43c1902d077a130464548d581260244188489f8126024400b8311862e0c42299c75920e503de07b85330e3b1a5438e45338a66227c7cc80cb0ada1a1c047809311aa19a42e78229045a32d413d802491ab2e1473d489f8192024c048866b0852024464c8093199a337418a889e8a67024464c80950a65227e17d889e81ef23bc47485d90baa22a447b846d120623a40658095005a006c04888df01ee44542b4853d10e622cc1ce88c506e6339207bc0911932025467780f70aaa235446884970a6d14ce29980f711a90b76019803105b9241e30c85a491f7024c04a816a8faf093418c82150506039c05447cfa11a1f3a38ac4511791144e3528a4a8947175c4c64275948628ec2ed8a3c839f105442b859e823304640e784a504ea045c25186a50232073c2528275022e128c28085051306256423687a6894719c44b984a30ade2a7428986af1321144e618866f0cb219c432e84631242214c80444a3930244dc236866f0ce2119c1ca8c3084eb23ec2518275146e11b469944a391f6141428484a3125d04663388c6d0ce2144c08c89690ce21a944b34119823204440a881530b763164389c1d916f1144e23686711aed) (q (ReplayFast.packedGroup 6 0x41c08480290046034c3a086e50f0a1ae480680f5172234745538d190a3a225c17d8d0f0bf619b41ff83511a2e13741da4aa79a0e26d603385fd02bf057c687474197221d0468e8439086a345c68c8769876a17e4466474197221b8468b8741086634623a0c63908e617e433684db0ad51b8626c83b48d7300c408381090aba1b2c0828d07037a022405c80e11a1a019c2e386e10052008c21880d30ed234743a0872521d6344415a863b0d72345c2198d190f6b18e42d68cc90bfa343a35ccb910d711da65c884391a2e1ae617e8c051369171e011802901aa41922aec1051a0e03846868023005234842e380d501a6110c22284411a2e347468c851d154e3a9c3b4855c8b8f34840828d07037a03846868067011202e42de85bf0dc240bc3da902d028212f42e38d170b72447c1de45c7897a04146838031004600a426c8d1d0aba146c28e8d19068a115427345bf820e041421e843b086e347468b8d191f7a44922dec5bd0d0e05022dec109020e2e4473d40e18212041c0178b91044a038468b822f8b7e171c33640e197220424083802f044a16f469085ad020a341c05c86b901c208bc6274c87837e31be2228d1c845f10ec22084451a32347468f83510a3a0f7475683b681c3348421d8069074202240f6822f1a12344468f81b301c241dc521c74310091ae6011802901a631bc014802301a603545c88109020e00bc11285bd1a4210ec2d681051a0e022405c8a4313521ae2521c0290046034c269c1b3072d02e60178b91050e290c2698d21044a02e46828107021216f205cc029050e008c2698d21005e290c112863501a6321c68b80b901ea32440768c4f192e05241cb4c9795fe04d264ac231189d324601482870046134c690802f1486089431a80d31a3e321c68b80b51f521b2c646c0f101da3424627814907ba429a269c28f1a22134c5214c89804600a407690ec990f290c1438029005e22bc690828f0faa3442269c4d31a3d321644b8d188b7b16f48504bf997f2127c2b64a4380463434148c2971a42111c14849eb9a3605544a9c33d1a1114ae14f906480f303740aa807884f71ca4802877b0d8a0edc004807c845f08bc2e640fb9a3603b422280fb1a2e07b4684806b1a3e00941ec80d30a563444070827b14860aa41528d131a1a343c0db85b519921c9482c87170e7e074c724912a84f7347c68b8d210b62344403580ed004a034c4a990ef0456088c687827b1a16095c4f549539a3e345c69085b10b9a254a295c06b088a03b468f802521cd03ee07d8021089f03b404140fb889e01ac81d80fb1a1a347c01280ed221904e6176852b043103ee0f68d09089e0f1c26c8d05036a12f481d85ad00d603b407d8d211486347c689802505da034c09c82a50dee343c640cfe90ff903ee0f68d091a0a06d407d4c7d83da34240a58d1a98f70a5c4464b079cf2313a4d8c0e101be34240f68c4e900b0a3c82247698f6a1dda38ac54109710eee26383ba8d7f0f9468d4593989e344c14680dd0452342c01e859304ae343c39186f31a2e16b42fe87011a310876038802501a6392c14382a7053a343c6868d1103ca087487987290ed21afa274c5c5076b114488d430587ba02f405a828700de00941a884e90b5a1bcc11283051a1e00bc6858289007a344403d86c50ee20ed425e813f1a0a131c079843f1a3913a605a8701007a08a468544d3804a02d414380f3219a1f5422384411a2e348468c85b1045e313c1138b071a150d3668a834d13610806154871483db08c468d8c7d1a1a347c01280eb00d63e2c68a83df088e080468b834d09a6343c72582a51a261b745e48d1d1a0a10e417681ec89a7343468f82011a2e16d463e8f8b1a2a0f7c012806b21660aac68984d319923414394877b100a12f40a044d385da37dc394877b098a2012100c3ed1a1a31f463d8d0f03ca347c7c580eb00a2020c68584d3004200dc4da85ad19921c8438d8201047213a263ecf8b1a3e34346908d151902346c1ef823718f9320668f863d18ff08e46884c7d9a16134c8914c7b88a203ac035809310f1087601285b50b66345c81f8d208023070403282ed18f640bc82790590022087263dc00b001a35aa63bc08b03ca34da44ac28705360a746868d1303ca0bb410e86f5112911f669080d1018a10ec21e8d171a3a0f0c1e0858b052620242af847c98e730f40e94c6f81da313a628c33b1a2530f60a48c1fa0be3412602c3d101aa03c40768d09189e346c0aa90a697f317f4159856c872f03c468440fb897a0a5c07683971a2e110c07d8bf903c716cc68f40fb80d61c8439290350e363ea409c813505da001407d8e351a26024411b8e4b1a16034c687829d03c634425fccd3508ef08dc68540138026005409a86f521e50e5e25e8bf901da0a5c2dc843b0ef23a9c49883bd1a3234541a58441082e014c1cb87fb08ed1de63bb87791f523fa409a8c01802243ca5fcc3d107da0fbc68b8d15069a10ec4988f730eee004486b4bf585f205f40bb4bd18d4a3bea5e3c1b7051a1ee25dfc5770ad50a4614582911a2243546874b0f8b6a347a583c03d0e0128a621c8a291a392bfe2628d1a95c70cfc68942b184ae0ac24d8c5b11a2a134c1ea8e1f136217a2553c4c11a352a7e03386e50fea1e1400a83fe953b022c6e44a4380d603b451dc43f145b009468f4a298866) (ReplayFast.packedGroup 6 0x3434111802300520354876410b821604341174135826e019c68282ed026a344c0da8952826b019c682813705da344c09a833b1a2104d60338d05026e0bb4689844f189e0f2418a85ad017203d401889b10566114419e8d09029242ec7d48135097a0f1c1e88203219d0ace4d883c90566348226dc29d0546344468789b11539113e09b80671a0a136c0338d0503da34240da83c9062a32242d6829d04460a8c6888d0d1a1e26c463b43c98792313c09b80671a0a113c26dcd1305da134e1188d0c889f0f246278431062a00c4011802901da034c72582ab08fa1caa1e4c0671cf20f2405b84d3214d0f26018843101ea02ec0338d050d8a404409a84bd078e04dc68d8d1f098634741da8d11079211bc2b543c98d9a1d0c3629005016e10c418a83c91a1a17144028d2087930c542d6813700ce341401182ed1992344c7258d0e876b019c682802300520ed218ac0671a0a03d4018844322360f2425e83ed189e39e418a80bb016e04d47fb83ae862b00c422183c907da313c1f48d15007e019c73c83d1223612f468280f5062a34740e181351f521b2c03e4315888604dc0338d05004600a418a8d11076b1f340798d13219a0bb468643158062110c1e483ed189e347c0338d05004600a44d88315036a07046848d1301e210fc10e8d20862b00c422183c907a2446c25e80671a0a02e407a8315026a38a47d4800321b10c560338e78845702e43798d0f011642d20f1c22b1a0904de221801d062a04dc2278c4e826f078c68889b100620c541e380671a3639e409b8fa90d963c9468f431580ce0f4418a8fa90d960fb462781e31a2239e44d890a6875f0fa473c8d1f213e345218ac0671a0a00c45c883af1a260c5405d81b50376342468381ed02160434627813722360bf4078815f1a4104de0338d0501ea12f473c8136862b019c68280f506290ebe0338d0501ea070418ac133045731f458341e380ce341407a803103c60a7c14d829d053234846868d131a1e08ac68f85b30ffa3fa41f686f7189e39e41d7422b878e0f2425e85ad110a085e37a87fc83c700a43ea41bf9cf2429a082c70320b20794070c2ed042d019e05c80f500622e4408281070212341c04480e1037e078c690829f05560a941548d111a26343c68689b105f6019c2de822b1a2e1b8468e87691a32225c21a9000845703840f18d210552343411582a51a1e079405c8b0f21e508ae07081e31a420aa468681051a0e0aac68982a51a1e0bec0f280b909b9078e07081e31a220a6414d8d0f1a1a08ac39083150b5a332218ac22b0e4203840f18d110536343414c8d0f03ca24e407081e31a220a6c68681051a0e0a7468982991a1e0bec083831501a200c488d8fbd1a3a347c35085b3151908ae0828d0701c2078c688829d1a260a6468782fb053634340f280b90769078e0f18d0d0456313c03181051a0e03844d881bf011202e411185bf20ee1d0c4d8833f900a347a115c1051a0e03840f18d0d054e344c1508d0f05f626c42b2822b1a15078e4d881bf020a341c044833f1a3a10f426d8c4f03c626c429b455d936216e429bcdcf08ed136e0df83ff09a71afc68f43ff98f6347a19fc33f0876345c26c8140867f06fc19f43fd8c7a347a19fc9b10567286468f41bf81c2034406281051a0e02e40118029016602ec0df81b3037a34746848d13087e07b41538d21189e34340af8d17034f26a40e8415f843a347a070c0230052069c06983970566345c19f8d210052008c01880e1087a347426c85af1ef2233a070c1051a0e06cc0708d0d067e34840f180e11a1a019c0828d07011202e40148023034e034c06a90770f6e0acc68b833f1a42057c6898625126a347a159c33f1a4200a401181a701a603540708d0d020a341c05c85b908760aca19fc15f1a260414084810717220cfc427866c867f069c19f86390c760414083815f1a260ff468c80290046034c06a8d07017203d4214833305f20afc68882b50e7a400c44b8d1d09b62fe219fcb91020a041c084815f1a260ff468c85ad05fa0cfc68b43fd8bfa10a219fc0290046069c06980d501c234340828d07017210cc159c4d3138e44820d3c2b302be344c07081050212171c22284410a6e069c62780df01ba344419f8d08834f341c2208d19088a347428e84431a4207b40d385cd03da342468684431a2e16e44df81c912ed0ace0828d07190e11040828d07011202e421880e11a1a019c37287850566057c6898d190862022405c80670dca1e14817905510320ff428e8c6e87fb10c4018801d07fe0ff41a8834f0816345c68a839907a20fac62789eb214d0ace218845108a6113468b8d1d056634620afc0e11a1a019c0828d07011202e40de855d0b8e057c218845108a611343728d171a3a34643c282b38a3a1f7a0afc55d0b8e041468381bd01c234340448109020e02e45c8815f0b5a0bf468b86b91a1e0acc2fe8d1d1a3210e428e8a9e8d7302e40f282fb1992137639083b5a06a0922159c5fb0bfa19b434382b309b9057e014802301a615742e381051a0e03846868109020e00c43a0815f136a34620afc0310aba0ed43708d170b8e04146838089017206f40708d0d00ce041c08480290046034c3a086e50f0a0d440338b9107fe146c26e866d0bf6057a26ec4db0ad90ed62ae85c7020a341c04480b9037a038468680670062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31cc2b780a080cf34246278d1100ce343405c8c4f0292164c68f40b99a12313c0338d0d086201245c880b90ad603d41d48d190866345c2e281f3044903d60248e351a0e429405040b99a12313c0a4812f086211a47bc876d1a361b642e285c31a2e37c421984c5129a34641b184e480cf01240a480b7017602f401187e31a260ccc17c80671c6a341c050856f0eda31cc36c87170b5a42ea050c0bb086215ac83184bd0a3607ec3e940678862008c5c8830900ca34642198d1700ce15ac83184d109ae149c33685f110e9019e3b685bb0db2121c17e4065875216ec067404985520aac68687e31a25008e01480230062019c682810b1a2e02846838049086210ec21c84331a42347468c852d08123e3c1d48d0908d2118468d82a9053e0aac0a58d0d1a22344c07d87e3189d01260508d0700ce341405c80f5004600a40868d1d042e04140328d21026a114c06980f121fa03b46848d11189e0524024400f961e003a032c10b1a2e019468685b9021a347408281c3042e019c68280b9004600a400781b50dba3422082c21700ca34340858d1700ce341405c81050276080c69085b90022344c1518d0f19921ca43bd8ea7126234647c48d148277034410b80651a1a043468e810b1a2e019c68280f5016626c468883b5053e0a6409d8d211a1e1bdc2dc8c808407085c0328d0d00ce341405c80f505560a946898d0f03820bb48704105842e0194686810d1a3a028468380671a0a02e407a852d1a32023408282031a420aac68981c12181080e0508d07021a34742968d190a36085c0328d0d0216345c2dc8eb4820b034410b810d1a3a019c68280f5016626c468883b502761bc43c0822a80cb043468e82030542343c04580b9053634444d880671a0a01941538d1303821b943c2822b205e406406880f5020a342486d87d3192908ae0508d070216345c28d852d116a3462082c0671a0a042c68b8aff03da313c101829b1a2226c40338d05054e344c0e082a11a1e022c05c8104842f042c68b806715fe3412101c10d1a3a070c0858d1700ce341401180290dba111468480d3036a03b4627814915fe043468e80a11a0e042c68b80671a0a02e407a8e290b0202341eb8d191a2a14b47c441c3804600a406a8fea82db08b4688410f8b5a0892086c10d1a1a019c68281c30216345c26380b9045a34444d882310452043c6278d0b007a01ec367822b216a1dec2d68e00821f08c44d9410d821a34440858d1702da34842dc810f0216345c0338d0501ea0a6414e8d0f1a260bb410b9052821f019c682822f0406043a117c10b1a2e05b469085b900ce34140e184c70172003a0b6c10d1a22019c68281c30216345c26380b901ea0a7c2e38135209e05b41768ae31a1105b60868d11053e171c0338d050386042c68b84c7017203d471481490472313a086c0671a0a070c0858d17098e043462781ed1a12399c68f41378b72003a086c9b100ce34140e1810b1a2e131c05c800f0b72348408681358116023468785fd1a3104360338d050172070c0858d17098e041607a8e791c51003e398800f0779028608280a11a42008c014829f218a02842238d20820b028469084471a22019c682810d1a1a04d41768d13020a0574018801d004600a409b80671a0a2e440ae8e4d014234846888105026a043468682ed1a2608bc68e89b1037602e4044806502da424c80180f5066617f417c8c84845f00a40118031003a00bc4d08333066a0b6c47f8bf9062505b60338d05021a343409a82ed1a26344408280a11a4205740858d17006200740118029086634642fe813786660b6c21441359a2204140868d0d0216345c0338d05004600a409a84311452034c0788c4f0fa2342209acd11136204d2082c9b1014234840868d0d00ce05747268d050376042c68b80b901ea034415582a51a26343c17682fb020a04d40b684390a36347424d856c8143043468680671a0a06ec0858d17017216e421d80a1045e34444d8813705da136c689422f8142042c68b810d1a1a16e40338d050532343c57f88948143042c68b810d1a1a16e40338d05014226c40878d1104070bb462840a18216345c21d810d1a1a16e40338d050376022403280b920ee1b947f4877b026e080c688855d0142313c00a8007077a04c47f0420380ce34140868d0d0216345c21d81bb0172022403290771fd216e41198d351a1504de0858d170876019c68281bb017202240868d0d0b721fba087c10b1a2e019c68280f5004600a406a80d3088a110468e86c91a310436017810d021e26c4688829b0449043e086813700ce34140dd80890216345c05c810f1a4208c468f8c4f0b6242c2087c10d005e043a09bc10b1a2e00bc21d8d21021f0aa4112410d82ba019c085810d02ba043c153813700ce34140dd810b1a2e03d40118029088e42cc68f80d31a12323407686c5189e40440a48c96826f042c03385c70219043e0878d1e826b042c68b80671a0a02240dd80f501722bfc827410f82ba042c0338d05004600a408682a9021e10c406980f101e603b46848d11189e05242c9410f80ce042c0ae810d0552171c2d680671a0a06ec044810b1a2e02e411890b1189d043672684150b92199c087410b80ce341403280b917220c541e481351a1a17146908d1f0216341c04481bb021a41dc3a1822d100a3442086c315026a) (ReplayFast.packedGroup 6 0x345c038800f1a4210dc68c901b0862004c00a8d0d051626c407d8c4f021601f46898e4b1a1e16b423e8cc90dfe401436283ae801f003c68e8013002a343414589b101f6313c085807d1a26002468b80711475003e00980151a1a0a2c4d880fb189e042c03e8d130012345c038843d086a348468c82ab20350026011800f017602c44848008801f00546868b0f00260a2c07d8c4f13620412004c0b100da003c21980091a31003e00980151a1a0a2c4d8800e801303ec627901b1352004c00a8d0d051603ec62789b103a2348468f82a50b6a343c6648729200a1dec36283b900124372058c3a100260054686828b01f6313c4d88d05016216b40998d211a3e111c01283dd027210e468e80490aee2bfc09a8d13087e15ac730880c826b0bb410c8725200a3ea43628885000a4372099c0fb189e004c00a8d0d051626c40d340b19a0a004c00a8d0d051603ec62789b100c602c469085b9087604dc3ba87f50fde1ee400381310fb902c600980151a1a0a2c07d8c4f1362347c2da83dd0fda34642fe8d0f1992401436281be802b04cc00980b1055234841fe8287055234841508d0f054e344c06889b1026a005439d912a802b022c4d880fb189e018c82e876b0efe1ee45e38627038a06f4684832b1a3a341c2bb856904920ea428d8015116e346209ac2a91a420a8468780fb189e26c421d8d1707d2347c68a86c30d9a1d0c89540bd807a095c7f2807a816304cc1508d0f0552348400989b11a3e18f405e80b11a1502f600981331a3e02f407d8c4f055234844d88223073e345c40283dd0e86272a05ec1e9002603ec627813305420aa406880c900de008c05e86c31a2a017c01a835d0c1104ce09a81331a2d04d60378443145a034a099c0fb189e26a40378d1f002626c407d8c4f004a034c2238d211486272a08fc2890561004e0098d10821b105c23c410593521aca009c0131a3d02d661e8d088027009400981051a1a01bc05a84431a2e16c40864105802600942d985b51a42345c14f827e8027041419d80fb189e01bc686806d0026344c14a807c820b047c690802501f6313c0998d0d026a43440698d0f020a332480286c5027603ec35f8c4e8267009407d8c4f004643340d18d17044e342c099817a83470a6c01287d482f703ec627803d0e02110468c413ba14e042c73c4135852e009407d8c4f01a210c409a81390faa345a09cc3dd0d6504d607d8c4f004604ce82f8012823f009403240fb81f631fa086c0651a4103ee11b8d1f021a3484012806b01da03ec22180d31a16134c68f863d050e26c40f68d090b6607848798fb920b2095c39f8d0f0fc20a8c689410d9a3e009403580ed01f6110c06989b1055a0a9411b811e81f703b468f802503da34240358d1701f60434690844701a60aa415282ab1a1a343c6898cc920b21cfc3778476821b345c68f863d046e3e2c1a640fb81da347c012806b0b6a16c46868d210552419205ac0f3219902ce83e8d0e80fb34140e089fc802700944d88d1100e604143ea8d171a0a2bfc73c8d05004a26c46888073020a1f5468b83dd016e02cc05a807d1a3a43ac0378d0d0b6a004c3bc83b680fb39e468280251362344403981050faa345c1ee80b700fa03ec1dd806f0b6a343203ec3dd0eee1dec7d486cf0346001403e4105989e26c468880b700460a7c14d82991a42343468785b319921ca43bd81051a2e0f74460827b097a04fc73c4105989e0414085c02320bd04166828e791362344414d8d0d053a344c176829f1a4216cc14c8d0f1992401436287251f5202cc09c8133097a001403e83d107c610ac68a40fb81aa00944d88d110a5634843ea80d31a2e110407a83511a3103d61ee8e1e817b01bc3668743004a034c86682a91a22348405cc9b11009028668f802507d23454627806300e2008c68682910142346405c8d2100ca344436186c5200a03d468980bd1a12091c6878df705da307a05ec9b100c6008c0db80bd13fa347426c813e81eb347c012807100ca34444d88443055642cc0698f791a1211c405e8d1d0db20f0446740bd83723a7205cc0a11a3201c46868291189e0fa468a8d1f004a0f4422184370172034c06a80f107fe34240da81b31296341205ccd1f1a1a16cc21b834f189e00fc062821d1a2602e468782991a2226c41ff81c1133e341205cc1e519921c8480290350f021b1412488b700fa0be417d851b1cf205ec68340a19a1a313c1f48d150142348405c80bd0576344205ecd1f189e26c43618a430d9902e61f48d15007e347c01283d1088601c406987d501aa03c4688807b1a1218f436286cd0efe1d0c3f887e11a2502861af80711a3e00941f48d15189e110c0328d110d861b1480280a101a611c43da40a1989e347c1f48d15004a01c40328d110d861b14802905513620aac1528d131a1e022c6648df70b5a0bb468286e11a3a135462780b7017602f468f8025004610f469080a10452343405c82ab1a26417c4fe40b99a3e0094038843d1a4202dc1f48d15007e0f4403d86cb0e2e02ec68d90b31a1205542b881d2814301c4032844304760aa42e2882e80cb03cc29540499a12313c0a480650092344462880b7017601bc033ce531a1901965168067053e43aa024c049029202dc05d802300de01c46868d170fc610cc00c8d131a32429c365806506661c5c71a8d0705f2)) (q (ReplayFast.packedGroup 6 0x2fe0fe87bd0e8e20e42cd40b98022199c88c4071857e002a037c2ab037a0734048806f00e21db415581bd017e0732038c0b90d1e01bc15581bd039a0244229807108d20702038c0b90d1e01bc0da81bd063e06c415581cd08a601c40df81c187521cdc3aa4071855601c47e541bf8ce21a3c07f82ab08a6157c3ab830b0eaa35a420440b980de06d415581bd039a0c7c0d8811102ba0c8c229861f0a9a0ccc0b983090ada418c0e088750d0e183c0df866d1026120423784730c1a02e40e186a7157a2c3457081e31685070e08886a70d562d2c5648aed03862c6205cc11103a2079405c81e11542179458a41e183c212ac3c98fcd0d4a148c5a341e595ba2ae45848b3f03c70db481940b98172078654a8aa106de2b3a05cc6a5162a1a940888ae909561e643c987c10fe602e432586a283a32d245638aeb16ce2c5c0e1c52306de3582037c1bd039a0c7c0d882ab00de02fe038906280df06f418f8ebb03820aac2298d4b00de15b4038c173066501be038806f0d0e11b405f41c19b721b620dfc643076506f629f854520c506d621f8091039a200c29f9062836715fc3408656834f0b5467441a38b0a004430c85ab10b2015c1368c2082f7175c6cf416d80ba35a41cd4165812e23dc70c825d1c4d039607280ac82bf03e4717413b835a01540d5413980b6015c0d741378206126209ac31d0c2e107a054c0e500aa02a2099c11302ae132c403410b8d5a2b62082c607050611344cd40ef963a2d72004c0090eca03bc2f285df16bd03be3b280ef16c903ee3078dd281df16543b28ff881c3184412683190505033e30a8f7c818718bc37140b986e6166205ac0310042049203ec19700fa14242878aee8167245c4ae40b1812a112c06940a193b2044c524407d832e2c8c0cb850315ed01b6036898112ce13ac4b9406d80da25ac4af406d8a0231c2033c48f0d31012608d8d57095900de12f862105bd008e78182ed1c9d00562f2859e802718441268606802310141e7400d830a191a005c31f069100262f588bd0d6a2b12003c639089a181a002c41d0159000e00180071a1a0014689828d02d9001600482cb000e343407d8c4f000634441478289000a34846878d171a3e1bcc18285c30bfe3462003c0030012030c148400580060a24687828f1a420a2c3918d0c80070024078800301f6001c68c8d090016345c0858d05189e004468680050d8a404480280a10dfe0e7c25e85ad18021f4a003c10b1a0a03ec21b8435000d001668480111a1a042c68280fb189e052400480030016345c06a8077001a0ebc0028d151f2210ac2d684bd21763ea43e940118216341407d8c4f0292004c68880030016345c00480d50022342c0f488af1a3e348405c8d1b0e7e0f9481140118216341407d8c4f0292004c688800901aa428c05986cd0e86004c68880030016345c00480d50e460cfc690400b8216341400480fb087610e407880079a42012468e40038022019c00580031a1a001c0098d110012035407d8c4f00c63f8401b803f007a01b468a40078012008c5c8808b011a02246878d191a0e07c41858e9908fe1d5c308852906720c82001c10b01f6313c73c800b0216341400480d5002a344400186cb0d9a0cf438b87431a120ad40da81648007002406a80fb189e01dc0338003000d019e004810b1a0a06d41cb4007802a34440858d050012035406380fb189e018c3dc902f1fc223243629059000e12f485390f307a20eac2d683cd1a2d005619d800a802703cc004400b8216341400480d501f6313c68981c1001634440778d090292019c0b6800b8012035407d8c4f00c6042c6828d130382002c81790190f721c4400a8d0d05da004a00ac10b1a0a344c0e080fb189e018c00480d500161ee4362800d1a2a005401b803d00db342c0f48009018a030c06080fb189e008c11285ad006a359c1ab8d191a2e1fb468f40158216341468981c101f6313c031800901aa002c01180151fc1003607d8c4f007e01b2005cd1302163414001800d0016342c03686c5200a03841148d0c80db002406a80fb189e008c03b801581e202d2005c0091a260e5c07d8c4f0112341c0468d190016000c0858d050382002406a802302920ec4851817d0d8a1b2c0bb80cf0ec6404438b82f91a3a1f4c6398555065d004e0858d050382002406a80fb189e018c01180f101e634246888f81065a341c5fa890e8023042c0f1400f86ae0f1a004c00f0012345c0388013002a343414580fb189e26c403184430022347c01280d3054a343c045806d205e2a7482a85ad0d863e4468a406d8022002468b80710886347c01280d3055601b2008cd1f0022346469080091a2e110c0078013002a343414580fb189e26c4031821d102e01b66898443038207140db8d051a3a342426c8bbe8023348400780091a2e004c00a8d0d051603ec62789b100da344c0089125073e0f4468f807d111a13640e28d1c802300540048d17002634840368d131a1a0a2c07d8c4f1362008c2d68011078204fc03e4011802a002468b80131a4201b4689800f1a1a0a2c07d8c4f13621bfc25e80111a0a136468d8d1d038a347c1f2888c80db002468b844302be003e0048d1700e2004c00a8d0d051603ec62789b10862042c03e8e791a26392c687800f00da34847c88d15007e01dc3628d1f200a16cc664406d8012) (ReplayFast.packedGroup 6 0x2abc510859903661b3c17287450eb241a4178815d047a420405c8293082906ce10e8aaf0a720c7430b869b0cb6196432e8a2105ae0ca433f91170e8a1d3c3f987510eb20bcc834821302ba42042988aab0a9a120c0d986a31582187c2df421d85ae19fc0b0848520d21d743b087ab0f6215fc10e87668393047456481c91d7d08761358ac083931c8408e8abb159229e451081d90a8a0c7c528832903921b840ae81cd027640f20e4c1d913be0ccc15590bc836b18ac696411d8d4a04720abc48f043a1fea08ec7110e420ea453d8729211229ec4d6811d036a055c55641b589fa256208ec9ad14f604740abc7fb0e4a0ecc08881870e160b444038a22823b0c0453d8327064a26b4556811d156204d46b88dd112b204443fb805d0e6204c437d81570002119c0578d2e823b26b453d895902620b5c33c8161091211942ac811d0ea61e843f282f7099a1a342da9121039204cc511411d85ae1d6c3d681b5060614942be823d07e60472180c9ad14f61cec3fd87250766044418087610e1a061e0c3800103151cee53d89ad155a0b5c4ac8f350ea61cc63a3880b14451ca68448aa5157a1ca4395c50912b11ca64d68aa5144601241b9846715311c960ae816121022ac21d4c3a90a671a9484443a98e420ea418f85450ce236e21d4c7210e221a9453d8aa512b20ea419182cd0e450ea616b850914463e4c1d48117155a2ac417090810e8a0574299472383b2002a390ce851fc51c463528a528e071a9455e46358c6a18dc06946bd9c6e33840a48ea88b7f16fc35e46f781320584775441187e6104237ac2d302f51bc63388fc28b8719c42a485c289ef12044fb41e1839613dc0f046eb82c23d5a13cc0c504f106be2a48d71096a12540d746e582ce1b9474d814d1c151b960b38ca28dc70dac30441af8eae06ba370ca790d9e413236ec75703991b6676b8f1c83ab075475246cf944207f44f646b385961aca0edc1db01a50a0e07380ac80330064141407d803201f224dc0190935127e00c849e840b0064102428f80320a3a148c019052109fe00c827e816300640584137803204da245c019091501c600c80708187006406146c98032406a35fc01921f5019600c80648d73006481546b58032317a359c01921cd1a8600c9130870300641c042478032091a340c019216519b600c8ffc8caf00648804647803240e2321c0191569115600c845485b7006416d4627803236221bfc01906fd189600c90d08c470064725462180321db22f8c0190db910fe00c843e81a7006406945eb80323de201ac0190069174e00c8f748b8f15142e1c31b1b7116fe37f85d2882b2a5c5558ac113561a042bf84148b7b353c7fa419d83fa046c0ce8fd284d70fcc13543a9822e0ea2083c10720bd12e6057884b00aa12e22dcc0af1096015c0de45b395463f2455d45af8cda0dae00c836a8b33206c551442b8a7a1ba2214c42b08510e16054819b024a0e1409345938132099200cc0190b261a9445588f30b261ab423688e08b273604453846d11e5160629d8d468acb146c20445618c3a0a122aec38905610ae60eb82b88aab01747a945519566178c5ac45378d4a2a12257c54909750a0e3388a5d095e0a0a295c6a51d91112654785e314f10d8e22483630dfd14a604c80028a4f28043528a028a471a94562450b8d5a2d3a03ecf75097101b603e806c89bb1a9c5b244db8d4a1aac575449f893e127401a44d78b0a08240f944d58ff222a42d444d38a2213e44b844d18de6180a265c24d1fcd131627790168937024c43f449981be228436144879dee2d4a23ec67121310c3618b830c876f0edc7d0406b80d6013c37544778c161922234c0031bbe09646f2445193ba1a9c4ec444f96621a9c59a444d96de2dc42ea8b6888972c642818b5c8877282450685d5140910de01d80dd029e01da215c4bd129e2acc27b89568853253c4b98aab0a1a2c8a20ac11b09060dcc7c143ff819a15fc7f640cd8bb215fc06643fd9cb2324c1ed8e5c879b41c483a43c9813e407c80943c7870e0ac21dec44d08110eee0a58c648773215446b89bb022628c21dbd03b1cc1082631b86bc840b08141048034876b3f0445443b3891e378a1d7c1c71f9d0ea66ab8fd287430e844898115022628ba1d0c967123a046c49d418f831e1fea1cfc0a113210e5e6e690bf1c2d0d765ac850316290d3678982e4831f42042af818e868305dc29a433f8d522cd219cc38d0d0a29da197cb1d16950cb6338881286570c7c786431581be429a184c5390ac10c16305910485870c7c16142fd886636fa15fc2c90c4504b601c812c856711046c942978c2e0a5a054c19b01510ac6306855084d7182c135429d891e0d0214dc54109750a6606f8700828f051c6564297863a3b2a148c6010c0e114443c428f862e3c5a141c05b1fad06ee0dd882484ff016c01a81251cca08441c18380821b1104086427b86ae402a136c617056d097e1918f348493145c132422f85ae3cd2115c3c10d0e123c26f42278a8a142a10eca1d1bc508664008002842f19c46f34203823612b20fdc59b106e07420f9c6070c0207b6152863883d3151c259416582ca23dc69341e589ca03f480441e382620bda0f0c1310265074616a82e483870a9c11241c1891e333c259805d073200c41ab9008837f183c44c41bd8c1a16aa0dac2d70fb1))) (q (q (ReplayFast.packedGroup 6 0x926124874a92cb1a9434689db14ea1f9408d8e3292ab046c4d347cf9aee141439044d389a62aa427e8954820b0c6412681048dd71f3c5fd40e18dd601640704963888e07ca4abc6a50f4e14244ab47dd8d4a1cae3ee872b1549255e3558b168f031aac3528d7712ae14244c943c38f020f0a4afc5390a6125761b989fa92af1aac58b85bd09b5254e871881904a6034449b494f89fa2cca4a6c53d203904e609c8f368f4b1a143d249438a1e250a4a2c5091289252e1f9816a8d5f1abc5a844eb89d62b5a49cce0d161524d63578b648f4b1e947a849318a8241b21bfc6b506fd13ae2758ad490bb101442e492396060dcc56b45b3a0f22b22060c0c10105140e22685b2839f02640e7432f865e2ba2141c9f915a202644dc42259d060a0c83080ad015e08ec062801f044904de585850316a100d601a813701fa138a48bcc6b1b8232940a28e0e922b35246b98c611aba34bc3f18d7a900b030c30144ef900a13bc2828aa888a7114c0f9491382c21492487ca670bb62992484c6750cf21aac536447d8c1e11f2483c58b1e9d226644c81550296320a44ccca7029a3842262c4c513d1127659a8995026229da1cbc397113231d2104c58b04123a4c303440782e614fc24e84070a6923de5618ac90bae2af2226c44d11ee2c2a449c893162923fe30783cf110a180247bc36d06e22b7a226c36f06e22b42149c293089923ce2ea899091bf178425144f391be13ca470c1311661237e2f385e5130d235e018853b080e0d02468c5d514110a4e14985db0bc22d8a462d08516850d4e1a988c511be13ac46848d58d122972467c02508c92326356898291831ab47d948bd9cb61a9408548b78bee0c4a45ac6a916a9112e225899486bb0d744c8432f86e62c52077cb1d01de0cbc2a78b34864f0ecc1ab8326915f28142f18a0c868b0d144244269a12e138a0eacf271c623bb40ea8268914b111423c486390aa3f5228ec51d19ed0e5e1cb814f029236aa424cf0510c6229442448ab924627e4283892a914f00c41cd45a989661a542d448a194ee1aa453047038e062aea44cd0bf191d008e7a68023204d225e31a85cc8c73111c31c442f8c1e10ba40dc81b14e513ce4c885e3131110a6214894f09e510be2a3842e912b15047d8488d88f2111c36480cb0dc51f563ea84470b99001e0038602910b0a94129487f9d6e33f40a48e4e90f301741cd442d9f2e10b242cc5331d8101de06f82b5215601da42ac6ab0d4a283a427c0c503b9074e06e81d29093218c4244839888a15ea417c6a715d914365948b410ab62da2279c82f0a1a13cc4b9482f930213ec5914825871e11d240dc6a714ed205e0988a6090272cac27e898a84c707e4131480d8ca212aa1d7d0af075e0872162c6170126023c162828089eb2b3427a8aca900b2bd427c8aa08ffb08f4174432d8b060cb23fcc12302421ad21e1c687091e0f0a33bcdf919fa053c75b43b78b060eda15cc31d05710ce633b83388feb14ac72b47f18c263e523f7c0692191041608286028caf235432b40bd851202f23ebc3dd2289057e0a9815e8dd718443eb421b8dd6086a27fc0f109fd1fb633c82d31fb21a323f0c617042d1f7e02e839c8fbb141428889688fb30ca411747d383b215142dd80ff0399158e113856308de17ac32382bb0e451f367db8b1e852b0a54879479d9aee1a946958b330f9a29d209fc13f0fee12543ce47b5964e175c59644a38946261a28ac7b50bb61452262c4c515ea14244b847d18d4a29d458b8b330f9b3e4c4c947b794ce2c244c38f93164d13862708e7e8f6b274c2eb89cc84d71aac13547b194ce175c53647ad88c235b2149c2930bae2d9a3d5cb0909de2c9a3d0c2d30ee91e6633b867914b5198e01286631f56174a2a9c3891e95121e2a98486882b39b420a437f86fe36ca059c0b30bae1b823c9cb0d0a12262a370c9250dc11e162a48780835f12bc76781ae8f031a1c1e0848f03ca333a3bfc6510b391de635689a284070dcc10147778abe055a2c3c6190b0d1dd608d8ea08eb71d6c78444a9895235c23b6c7fb016a0c9a3b4c61d08f91d962c187288ec70f6466e475b81d20a023aacc5904750f0e3fd8327078607923a0c12700051cf67af85ba826b0b4c09a473b8d4a1ab453147318a2214144b04729871e241a392c61b1f611c6648a8b010a1e2592388c20d040e00d234cc0c501a211ea19ac3350d350b3e16780c28a0314042778ad28b0f0e3c6ea8698876f161c1db470b88d6116406941c983921c6457846eb8dd62bcc27e89628dd71424277896e8dc325ec28089608d9f0df432145bf8a721a6a2acc5590d4a16fa327c01d0155189e35285df8d5a2d5a2dfcabd0b33177c5b14487890e2cda2acc5d70bca1a9456141f783ee1812254c4910a760d0407f853488cb117423880d2882b193c57e43a98c4e0cde19b84b4869b1a543244327853a0e641d943259f1608ea181c05f19510c062888aac85e717842eb82938d4a2db2135c6ad138908763759074839313f4277896083671aac847418f8d56142a09ac48302360d3425440b98e4204745648a5103923afc4d58a7905ae2b24194867f157602e42a081b3155e04d40c7895713da2aac0988a211dd23db20d9c2d70652058483487610e1a061c555855b09123f420c3c7fb076604440c340b993560b5c1948aa3043a) (ReplayFast.packedGroup 6 0x6741d3846f0c9e188c42f81af087e05c429681230dc5067608e878082f7005408e8757002a047439190e510c1047608e8671002a0c7c2a48db8823b165400a831f023a0b143aa8f3101461a9437a88c90e7605ec4bb868c82f723243f287471efe31b2051c61705920c7c2a281d90e460de432d8305026a0b0c0519090826b06d4069411d823a11b40bd411d8eaa3cc435287bd0e563fd207dc31d01f5005600a81a70bca04d42ca8025023a1eb4742411d859242f4231845908d618bc08e86470cad04d609a81a70bca178400a85950d4a0674231875511ed06763568b5a826b00540d3860f0bca16542a181350ce221d41014135834e175c2f080150d4a125409a84671496283c5a48b170d16067209ac01508ce356c5258a0f14ea2c5c26d8b3303fa04d2101c4610239069e10181a7002a0c7423e420384060f0c6b684ab07871a9400a84670ab2118c51540fb8856196c07d862f0e15080e1018d3884d70ccc4ef41a784d635b413584ef078600542a386710d4a183c43a801510aa02fc0fe84f90d561f94548868d034e0d9c1d98461206113e60fe858c8407080c62944ef84d635b413584aa89b7118427744ab8d56401c00a846112c90f0e69c826b840605ee0bd8c528407119c00a417b8d4a23f40fe84aa802b16540bd801509b505ee3aa8203002a042c0fc826b05a605ec3528ae684d71a9452a42039352005600a85d7040635b43aa8626840709ac1e180150bca178408581f909c21a9453a8e730e9a1e6c34582030c6e35da270c75508da1a9447b43c3802a175c2f086a50f29079e02d81e702490056352826b021600541e18d6d03f212ae356873b05a605ec3aa8b5687870f0c326810b03f212ac3aa8a711ce61d2c3e0846d0e5e167a255c17b1c0a0b4c3e2874f05ce044c4a043c3821607e44cf895514b20b4c0bd87551625005635286f509c21aac255801509fa288a00ac10b03f20dbc00a87c10fd2285c34684f90a220f0c52344ab821607e4525846d144625ec25580150f861f043cd87e90b7a1a3433c8a1289c31aac27084fd88da144a270c10b03f219d470287c10fd21a345118511127912ae511850514610f0e1e1893284d71a9413585e10bae12564eb875513b509ae08581f91dce1a9425584950ef20b4c0bd86ad04d61d544e14495821607e44d382d305be042c2a081f90e961f042cf83671bc612ec24a805b024912ae08581f918aa269c73986ab0e961f042cf837312f611b44db422586e612aa0dac60b05462012085c225101e14ac0da868b044a35b427082250d4a042c11281b50d4a13f43568e43140602640fe88011aa513f651c850f1279138630b875509c106d611284fd0bae1a946b682250c1606d42ef479594961d5452344fd8d4a13f41128e430d5a260c08987ed0e751bd63568a388ab3390c3ca8c6c89fb3af4112c559101e089427e86f50c6f18dc4cd8801027e178434586a513262bac59989db14ea283c09880991a5d18de1e1863689fb13f42ac880f0f42268435587b68f43156411284fd0f3317843e885e10a2513f627e85590deb203c0d946378d4a0a4a27ec559101e08942f28e851a7213f44838637004a17aa27ec5e115b6145446f87b111260dcc28487a0844b203c11287dd0786156437a86ab0f32261c4848b270e9e13f483743c38a820f0a37ac5590fba1936355899b0a261a943268a0f0e961d3c0fe87c10fd6253a112c225133615644ab86f49213261c4e68a3d1016299a37ac55912121a343f287470d4a1aac326c9931496276c4058a7489c30b0418e8d6509c209f2112c6f5044a0aec19d889f0bd508962ac880f044a1f743268d971e723b8c12e88548c9b24b435286ab0c9924b62a08ccf076604441b386ab0d4a34ac42a8d0316cd1f762ac880f12ae1e044b846f5901e1f744da4559901e0b342ac86f50eab18ac3aa41db913e076c1a44755859a11da37ac2cd0dea0afc14b846d0de61d5219bc4b5066e3a0425945598c1611b4324862b0ab1166647b85e50b31235e24888d689af183426b4339897a0ce22b1c45b0ad90e16401856280ab01541c244d781a2135a05ec0df01791bd640786f5125a203c23687dc8f7b1ef44ac492d935a203c3fa89ad1e621a343f287470d4a26c449689e71332202c4f149b5937226d24d6c46d1e621a343f28747101e26b44dccf310d1a1f943de86a512b326e405f89589373289c52380cd14451bd63fa86a50d5a3af439d8a030dea2d5a4acca0b12b227ba4dacf310d1a1f943a389ad8d4a26b24d9c7471015256606689f28fbb1f743b6895892e31a944b88b0c936302fc75e49ad93162744520880b14d526a63528a2693471a941dc46f583fa1bd24d0c6ab1479267e6bb895586e6167c3e2874f1ce6255417347818d56401c3c0499b8ce2184444a494f8b3e166c1b3864b07661a34180846d0c9b253c4c945bd86e619342de4991920e18dc4524981906e36d24bdc37306de2a924bbc50918d925d60768f0892e327443ca8a408c9f217c323864e92df0aac1a449598d4a0c0618084fd09f22562180c30112e925ae1db8eaa8ff3199c3fc826e914b200c2f54757914a089a327c7570c9e1b7242fc1d90a8a0c7c42f48a581e6229236ec1d90a8a1f4c36e4969863e357a436c16f1ea91e5608d886d0f2a1a324b2c6ab1aee1c84695850512c9)) (q (ReplayFast.packedGroup 6 0x2b02033c31700322d847fd8a6f148a0b4c05580490ce21504276404988162c4427c86e705ca19543a6859d0f36203200cca4501562754504866f00ce08642c28019062e21d42cf854115ca16e427c8099070d006600c8b45015627545378a4514122a2c0b0804904a50e46775898e809302ac0338b2f0092291210cc6130c6d019e00c8b450cde291405589d5131e044c10c85430c32019c43a8b11151612141d74219815627545378a45131e044c00c8b4514122b9404c8eeb02c22a2c18b8b6f0d4e2dac3098217024e086200cca45015627545048a6f003242046ad815d04a72b94780898e803319bc29c860d10ea161400c8457080a004412981f2803328240558a450cde18342c289d515ca16e404c801909f20e1e00188d509a90066055866f0a72183443a858511de235c6b88dd10d120064407422f93aa202c3a28751045e0ca45b7438585a2202a055ca450786039c055424985a23db2055c38704922cbc5b08ffb14de0b4c1e181d91412263c0988f6d0e8a1d4479a832301561c8c24682330472059c705424995ca0e1c5b08ffb097a0f0c1c88385162209242538545063e13b66dc86368493092453744a78e961d343e0879b0b3a19441128119094d0e161e18b610722151418f8a090ce21fec14e87770222340c6c886dd070a36e4004439186ce0ecc3734387835a0f0a124cf7f131d06b6337852a83473cb44c7413b863a07e416090488093275409d8367070e0e3c58884ed009104ee4ea81bd034607e45a2906b02c212243a283911f9a08f44a5852481cf2dbc23386a716d502ae39181d90a8a0c7c0d58111035a039c04b813b055a193450480ab0b3e2d840fe824905cd193616087228c6f2dac3538b6e8c5b21c405283a0800f0aa437980068c4f1a0c33d8a768c370b4c5344501823614022bacfa30139159e22280d287ef125451f401f803e0fda037c57500dd148e53980a514cd13d628d856689d713d44f041d780e2075c069448784a23aaa0fac54503b21c8c23f81cc820b148c56340e183ea41d2013c61b0b0a009c12681bd020a0044070425384a6203a060caad0d4a2aaa00dc01b018105be194816f1236121a225c11d089510663528a1b06522852207c4eb15a10ea620c8613056211042c2880f126e207c248840f099214ec10383a8883710e420d4487932a0ca44a3440f8562184c2c28419103e02544078441126e35c4243811103f20d9c1f98ebd05ce1d2c3c5840f1179121e41586208833161404a882b08c90cae0d881ad01fe44a2077c0ef014a099e20c848716550946133809304a60944232430b82960534657426784ce1514129831b106a189c02d80570b75099e129820f04a2099c0f5830b115a182c195862d1a590cae30582cd1e123e74841832a84cf024c385425383d6094c133862f08ed189e0f582108b7b16f445044d782d6135c74942818c2e0b2418e8281057e181420e8e448c1305cc6af865f1f69074608d816103a223e43b345e583fa28522efc1fd181116f6233881a8b3f19bc2cf45b387821a1c0f2441b81be0a2c3eb4419890e23121ddc4190835051e6f089110776051c0a88c78877724441dd8c688b5f226435e401d803a229a2cfc6191ef9114648f892a86b70d6c228458d93460e8225bc0b5096d13b656084ed162115b644180d28ac70e246f14559905e2ba2296c46d09b914ae306900e8a2716143f8450f93a2290408d8b0c8a0319542cf44fd8e92063227ccb110236275227ac9f90236265a277c28b11c913860b0907285e3184427081d103f20a1413e8097047a063438482f089c31d143a687590e1a0bc40c6823d012e3f9a200ca930d4e2a3a137c8d11419080e3548a9283ef100422381f68247080c091838b04dd136e6dc8d6c8957141c6d3449594921754522445380ae3082215c471018634b21e1c8b516dd0e062d98b6e86d7140427a430b80b60842179c6351c750b1e3058804858b024c0478280847f006c016839b2129080e3678380836b162c31a8f4e835f08440f59046834f114c300412da11a04b208ec8c1143d02960528025002a06bc08e899b014600540d7811d014a179474285e113360bcc4c8879c823b06bc05285e50b2a138408e81af014a1794742801503b2009418f82f31322162c3cc83a7088a11bc42f856d034e18d43118814835f02942f280251ada182c696862f08ca14ca08ec11d08ce047405285e508c23a1208ecd6d014a17942318532814b04740528671002a0c7c2a586e8834f1acc1a4419d8ba616ba052c0a51ada029400a811d0c2a152c18f84632082311c34d40bf81fa3daa052c015023a152c05f80a50c3a076418f90911ac902fe0d3811d017e11843e740bf834e02fc0d38d38817f06743f280bf10a9069e233811c833b1a94346867909f2279a0bdc2c70c8d05be4a1894514f9047608e8d6d02de266c0ce416f802a200c0ec831f02f605bc1c2819d0de20e9c0d3856282df005408e875702f6005440181d90a8a0c7c391819d0de205bc06381a701d216ec3e981cd02460c2c1b581af0ada01bc1d9823f0c1106be1138014834f35c40b984071e3a048c16d88b682df05ec00a8723033a0cc4401811d0c8e217c0b7830b088e1b244468609003e048c333858b03860c0c38a417b802a05ec0d382bb1149069e0bd80151006076418f872321ca) (ReplayFast.packedGroup 6 0x29742d182cf0d12022602d81270a82040c09280ff0ce242042e88f89034d00de0458089006d022e41e803710b60b3c01b86a5011502260528089006d022e35688e281131a944754087824e19c44634085883a364201bc87b006e213404288670112021c04586df011a0c5c44e88870ebe1d8428b878b0e1a21145ee88e71186080c13181bc811b0214433812b006e21341028089011a021c34d85bf0a82234c37e88c28257021c04586710cde21ec46188e7026a1ce44224085806e2134102808701160c744cd8611118604d43b0817b113a093404285bf06ca2e5443d81750256046c5d44085909a0224046808711a61d9c3d9870f010905ee443887a826b00dc4268089010e1c34042cbdd10f500de124821f040a40dc32d887b006e0c8c2a281d9010a0c140bd889d057204d20bdc611049a05ea124c82911e9087e4338205010e022c0d688e710f6222c42282490e6900de43d82050e460b0443382050e460ab4043808b11160b4c01b81fd035a239a102c9010d522372101c367011a021c045884511ce104c1c788b081970b6c18940c9891a11f2030c093012a0324065806080530c7433880291336136a014c5410d2a00a42158d6c80530814101838b00520ef40928cce840b09b41028d6c818b031423242058ff6080c1be88a51006048416082050a6e3e2c10f823a8407356418e82ef0d2a0b041628cf5095e016c7b8873303f2044424783b31ba2348c07f8515097e117423883f5061e08f428f8e3905ce1d143ac820305aa0bfc1918349038e3bf48578e428a3f02943fa4515876635b2257c2c1063a0bbc34a8cf5097e0a121dec08f01260b041fa438d8c060ef430342b78c220ada185c87f061612ba19cc38d06722cd2285c4bb009e189a187c647061d12be64781551c2d0fae4c08f6c83cb0fac0f244ab86da12aa1cdc395073601642b0447d862e041c18943eb816a049c81d848f04d107960f2812683db111c0f64301916621ba0c7c81307120c0209fc13f022204ec13a81170226199c0c786571ada1524667831f0356384c14d8f8b028d063e09d811104ea044c08b813f0cae199c09d801904ea063c1f58b650afe07642a48ccf16620b4c5ac847d1ae22d1a23ec7a308fa147c3d243eb803217540ec86ae831f199c0c7893503b22d420c7c0190baa29ca09fc13b04ea045c32b8113022214542a48ccf028604fc35580a503b2142a0a1c18f0bc2050c3d8418f831e243c0988b24831f175c2ed890f028704c43da413f822204ec13a81170cae044c28a866b0a92050c09f80730e3904fe0528ccf18f204fc3e68f8b053504fe09f818e828704ec13a81170cae044c0048111038e05440a1814f027e12bc28a8549199e35c41f5813b014a0c7c4878b4d164a2cf433981aa8cd715246678140895f002400c866707d715246678fc5095e3d74645823107d5199e41689ce827f1504667813f05350fae6458e2507d616d4720413f827e3e2c64546579126242c486413b827626344c2864f8bc200620f2c48f03c9193602d86268c6f251c35289488c4f040c25d42c78ffe0b1a312c67111290016074800480f30f8403c4137924a04da30cc3d1115517962428791213914ce74282cf0a6516ae1678ec0820b1a9c082459f98a628da29bc48f024514ae06884088643182c3378585090e25a402442b986420ae4088815d125d149629b8a8289f30c74164875a89db175400c44d585a61dcc40344cb9256278408b89f88407080c54144a7902e2c8a1b4c36913c9100e18e840288fb3d6c7a840678132019a22cc40b0215115e442895287ef2adc49d43d9871215043e5805b020501467c580510b55030679a80c0878725e457d8507155d0ebe82185a683ab075466c42cf88ce0b3c47d86130c9211cc061439187220f941ed8f4287231d8c6714387870e36341ed8c62870f0f641f28c5c86bb256c854891c859f0ea447d82cf10310c361ae853d08ce19ac30a853d10ea197c18683310e150da62f28a6886cb1a4c32f831286bb101429e861506ba1a6c183846708b214f4833435d8cba14f4297845908d6189424d886a85f3210c41041298e520e3c09487f885e30e843a042e398b20caa013c20b004d0b5e3378724842300cc010821084eb09d41fb426b80da311a129c6750c4d08be01280d284331be43bd86ec83a70a940694079807e01e20e5c0fd2251068e0dc81d2827704ec4be89888277175c4794103824e049408184b281f71c641ae40e797721a6a051c1450dd501261b48364803323bc00c8049151618dc05180ab85920c7485e84470c8e03a426540a3803218dc85e80190c6e0b240248a8b0c5e195a024c01921d218dc52280a316aa02ac5a28019009209b458881a314dd028e00c804904da23bc051404981ce2c441e18b6f0d4e2dac23380491489039e00c899b078502ae00c8611063a02ac20f8b108157291400c88ef0c6e03ec5b780490942006447780a3116901265378b6f06522b945b084a100320b2416b82f9063a275427c804905e204ec0e3824b04d5019e089880b039613f200cc3c300322d847fd8a6f148a0b4c05580671516039c572804904322d143bb8b2f045e263a10cc0ab141227545228a6f01ce2b9404c8067151605841c8406780322d847fd8a4501560c5c0338ae508fa2dbc58884f90d4e2dac231898f05c6)))) (q (q (q (ReplayFast.packedGroup 6 0x18b45d18b7502aa2ed202bc3470472075402b814f16f202fc70981ee817f08e40a7834716f2075402b8245017e07be5bb814b1711053e1a381d500ae053c0f780bf177a05345ef41ef8d221a4c5d181ab028a384c5de414f868e075402b86910d2605240a781ef0356384c5d041ef868e07540aa814900ae2f2c05fc6910d2619c470980be83ab033433781cd814a20720b9c67104d503be0fe8876812b19bc0774057845a015c32d865902e6197c34980950d6505ce1e285ce812b3b1c00b4057859a19bc04a805703aa002202bc1cd0d2219bc34986710d1e0cec1a38c2717c20b040b9822d04720da45ff8b8d019a0bb40a78bcf01ce03f4246805683ab222435941cd8cde0b3405281b2812b196c347809381260254303417384662fba082c05d2049032e33e83290fb502e60658703014a02e2065c533017103062c28db31d56183433782071a5a108c43a851281732b2408281ef0e06182c3aa80190afe073442c80b9062e294451082d303de2b2433f80c1155e085c551850312a2179205cc5ab0171030651081d513da0304101870303fa081442c8173061a082428183950b8e032c1b24209861a1b62102c0b90407030429f909a818307bc4d581d513da1c0c0fe8a5101720c3454b80991ce61d2c3a285170ea2398c42c823d019a0b4c775815d0622420419180c083ab075487480b883df0b3c42c41d58632073430b824d0592182472a41cd88ce21620dec0db04ba0aba0dcc50518d9069e3cf875105a61c7c09882f70b6e13320d0cf670199064e1088300830b0dac2074183813213f20bdceb1073505e614f896e8017002c44f86b28093121c02440f98cee055407c41758e7622820b4c6130b4e0b3c11a897482c71a0485e4037806e1fba084c0372169041e01b87b881f3054c6e6406580ca173205dc6a7013902de2838f66813b2d2c05b8b49014a02745a140b78d562d2a04ec2cf1675011e023825b04ba300a023cbe304b22f92002c183008e001419d889f00c9025e349834880af3dac0934005886a10e40ba80051e66095402b8093012e363c12e8edd03d6091c75980d91be603f413f40978bea17ec04980e90521015e12a816b1e36096412b8d8f1dba015c1bb860f035d001605b8255000a305c2fe8c0b034209645f6817b173900162f985f90bfa10e421a817500e610c42a680050176025c04e40bb8bf217f404a80f101f218d406184e706c211ec246895e813b35cc6a88ea501b211a407e81631cca152424681cc800b0d7c12a8005083a05ec273848d0a7e3774274823a812f02ec218854d012e027407c8d49020e123469f4107a02a425c23440f9812a03c408382f302f102766cb8d5104aa139c28d848d1a7e13240c28d8305621b0c0c786c508d2442480a80f902d2417c6a4817d021203c44af81dc812f02dc05d854d04b23c8404e84e7091a025c264818587d2207a023c183086a10e421e82550a9a011c62481931ec23cec0d38d9904b206147918eb90bee0d0c34d83bb085a14fc27341a7800a089c0d34185887a10e47b0843104aa096406c825d1e4637ec77280fd030a07ac35f41a788ee0aca0c9c54d086a011c21880950d65060e21e8e51086a391c21c8e41086209540c9837b030638c20c9c0b70a9a16b42e085c5032600ec7278e250372069c1e883e306c6105c71e41b989c61bfc1e881a780f61b148028cc9034d064e12a8da904e634bc0c98e3104b2069e2fe8e2a83270254032418f9ef639920c2c35f012a399413f8dd103d607bc40441838bfa38ac12c82571a5e38840bdc057010905e61b088cd224903660a780d8812f025c6a882591e2a374436186c5221205e423480fd1cc905e628d889b091a39d204ec0971aa2096401c840b082e004478a86c30d8e1b4c04e817d02f2058c73a818308d105d67ac8f2f02ea362c12c85fd1e3105d612a808500ae17f476c82571e31036606c8185037215cc21b413591c2148a07dc13b01f602cc276813682570724594410396162d0451f8f1f14d103fe58585070e0503562818bae819b2654896897f08ce0b3c4c4895b132a1d5400c82cd08da3d1c49f80cd0f761d6406a81f908a2085415f87fd0c6d0356167898912b603544bc8755003211b47a380cd0f8a1d3c4ca867b0afe0fdc49f82d30bb20dbc396860b01fe41ac31b40ff87ee0c5c20f8967090614044b9888f123903564ca82cf0c160fdc49f867f05a61d5400c846d12b626247a383ff090212144b386f10a820cda065c25117cd0236309831b02e6101c2c283af090e032a045ca25133a02644f0408980460ac203fc84f0be1008e09384b1003e016c09280ff016a168c1c78671066a082c1478d6d07523e9a00fc2cf003e01fc2d085a30112008a03fc1270a821932011c05b024a1684093867114ba1a2400fc023024e0f6411b82cf0a82016c09280ff003e0eb42e9867102c61ccc05a87650b060cb416b8233045212e4158860d10ea0cd40c985d1041201fc810810d0bfa0354390808b011a179c269891503aa096442a408d880202341c885af06ba35ea046c2fb20ae0ff474b8e771cd21f8c73e408b87f21ac2011c12707b208dc2a0859500b619c40b18733016a040c2c385a301160cb40c98fb10ba20cd4138822910020c2c011807f1e8e0e1c1ae86a5031d022e02d8125024e19c42a081030b42) (ReplayFast.packedGroup 6 0x27c5f58c1517360e8c8469106813f1a4433786930ce20d6412287df013d01a6022802b00861a4433786930ce201a45c383590842105c12287df01b6027e2aa866d0361010e154804280d300340348025013e03a4069409f813e228c06a83e9170a01145bd805716fe00ac1e88b7301b605f488386d5205a043c89e40db96f6015c5bf8b7304ba1a3c34982850cde19c442988a9021613ac5ba409f81aa0fa45c28351086601145bd805716fe102c2138b73013e1b443b583fa81ab00343378009008a015c11d8221017219c406d8475072a212422185c508f204ec085862d024e035206dc04500ae0034337823b001202e427986590d2619c4347865d02a2111c2e281d5003a05b4213900901b60a1457c81410c5a385439e8d6282a3003433780090172011402b865b0cb21a4c34785c902be21440a88507050a2e24439820482bf196c34785111712180420b820482a302e4006804500ae19bc42888af0a0e2fb45c48c1704ba08142138b9c8277015c32d868f01d20b0c0fa860281b72ec41ee8b7481632dec2cb8b82808f015c0238b971726095c5ca4093855218e2021c65b0d1e0a84301402b808a015c11d400d801a010c22d8d6c801b311c5c68043001a011401583d100ae306c5f780df007a01ec36286c7200a1b4c4b68bff031e2fbc02b8c1b0d261a3c0f8862301e203a45f08285173e11fc883818117a500ae5c6804307a2003402280570d221a4c34785ad00560fa44908c1b0096037c03d86c70ede024c892911b188200841a580b101ce12941ba840b081a2e7c0748d910c4609f2058c6711ad1024e02183d1008a00ac1f4804b171a015c60d80df00f61b1c38d86c5202241742d6800d097a1a44349868f0232039c5f7805718360c8c11d86f30386425c60681df179e095c1448241029a06ec49781fe8057010c02285ad001a0fc402b823b03860a9c0158455114501a632d868f0882111c3004043808a2e345f78c47001e05ca006c04517de2e3409d8c3b007a024c09d8043188e0f442d680570cb6196406d8c1b184e173c75180df051a0034154807b00d203c43628c4b0ee202c489e8c4081b704ec1f8804280d307140a840438276011405c815f188e02e402280570cde19c40b98b7f17022e14146806907a62e0c1ca8417084e102c5c38b730866010c06d825d1dea06dc0e28b790e4e2e2a0b9c0b900ae19bc34986710d1e0f841ed8c2918260e5421382851732097430c415f96f62fa41ed8bec8277024c022813a82a702e433881b9057904ee5c68c47001e24841e0817317de00f402b8c1b01be0f4403d86cb0f521b1c3698c270d221a4c347856f08c204ec0cb80e7094a054c28c810b02fa0ec4883815f17c22e7c0c88bd2832f065c2bb87f71896130c5e7419780ae025a09dc0570d221a4c347811901ce04ec054834882772fbc02b8c1b0cde1a4c338868f050a2e7c12e809f12ba27d2007c4430d221a4c34780b90412003c11c84bd00ba04640734093812601146258c27038a2e345f7803d00ae306c14680df188e054461d8f91041204ec0f6818f817a30320a8c3db087204220a2c05701be035c60980a9098204645d5413b80ae2e3460d8bef184e312c62680df007a0a340e2843d021104b6096809e81af015c06f80d7172d024e32d868f0126111402280570276012c6188b8d18362fbc06f814501e21c9c2bb847b07a2102c03d86c70da61dbc04f8b9f056631041a783750d221a4c3478c47094a0154073414580ae306c5c6804517de037c09d8c3100962f840a886cd0e86051411d415180f601e4102414580ae306c613828d0dde06f46068b9f054203a42b3404b83de2e0c0258b7a82773e440228057171a306c5f78c271876037c01e800d0e4e17c42bb83d10d3201ec20584270d8e2e7c369809e801b2e3401e805718360a34348866f0d2619c43478be1036e04ec2198c4108420d6420b8b9f0fbe0034073413b971a015c60d80df046a042202fc881117d011602282290cb2196c02f82390b9e091432d868f12c61802022c045049102fe2da8018808b011405f821f00ae19bc3388b89182e30b406f86c30d9a1d0c09d8bb50452063c5fe825505160aba09dc66f027e0f040a08bcb028a07340664045817e087c337867107e204ec1268b83008a2dd408c862d02a21c4c0cb404580ae2dfc3378671045239940c7812716fa03f412a817d05162ddc0a58b7903362dcc02288e4849b04ec1e880570cde19c40a68259045239940c780fd04aa2f0c5e0828b0499096609d815502a605345d08ba3067a05045d6866f078213645db869f052504ee3378671027603341e080a50391094602b866f0ce230445d584a502a6258405280cc849b093439f9055062a1b0c0a68bc4849b037c15740bf843e0f4402b86910cde1a4c338868f049224845c68c1b007e037c05f80e704522ffc14590dd0d9a1d0c863818e817f311c08c84bd171a054c33880be84930fc410fc0b9043e08545c6421f849202e41f1821e849302e45c1820918590916337867106b2105c1ce42398cde19c41f49024846b0f6c6234233971a087e1ef8b88842b0814104c3e507c230c2102cc2d04070f8c62341ef807e00f45f341d583aa09dc5c241d587aa0f745c14085809a02120a7c415127102fe26286ab0199015e3378671068e08e40ea8057024e)) (q (ReplayFast.packedGroup 6 0x19bc3388037872a375a00ec0b91bae30dc3378671003a102c002800700ae1a4432e8c1708ce105c21380df187e2e7401c8f8d0a360c341a082fd02fa15d2002c0070d2219bc32c86710cba024c00280b9006e00ec26f8dd7072a105c233852f012900ee00280b90126001c33786710076119c1ca82148077001405c8093042a00ec01b80050126001c31d80570d2219bc34986710d1e0e5421383572282102c11f88791d6205ec01f8153173a2ed41e480d9050e13fc5ef403f97da028c5d2403b800a02e40498057182e0f9460d4037988a001405c809307ca312a002c0070cba196400284df007a00fc002800708c60f44049806300ae19bc3388c45182e308c61b80df051a071421c81070d8a0fc46238853083601ec01b8bfd0076131c59c90f9174100fe32e8659000a137c338800708da117423880570d1e00fc62383530d72192201fc077000d001600380570d1e1924002803f055601e4467892080f3196432e84e308c611b4337867100ee311c6258079179d01de02b868f0c920aac467403f8cb2197400284e3000e00fc01e8c22807f196432e800509c6001c1f4803f007a30b201fc007000a196432e84e308c611b43378671007e311c0a7818506e631b201fc00701260fa400280770cb21974271846308da015c3378671007e2f0c60b80798986053c0c28373014a2bda01fc093007e001c1f4800500ee071432c865d09c6015c347864908c611b41e8863b0d2219bc33880df051a12640848255086a18ac0c9912517d614bc2cb826680ef18ec02b8c19179a31146178c25051a053401f8076800b001c02b868f0c920fa423880930c7601e40028c19185e312c61280df051a42dc36140799dbe06a2002c0070c76024c238846d00ae1a3c324807907d211740028c1d181e2f5c61380df0d86077401286cd03ae1d0c14382b4800b001c31d809308e211b402b868f0c9201e409783d1038a02c401f80a9182e037c1469113000a0422054c00700ae1a3c324846d08e2024c31d86910cbe1a4c33880a917c2306c0ee824708963fcc4488c0d02de08043f38bfe8153024c01f800700ae1a3c32483e908c611b423883d10cbe19c401280b317aa091c100844b04a222446018bf302de02a406b908a816700fc0e2863b01be0a3436181090d9a1f24315866f0ce2112c0598557124617ba058c3e900ae197c3388921182230b45ec8025048e08042258891180e2fdc0b787e680f30fa41e8805701ba01e44908c11185a00940aa81a9214e307489a86cc80f3015c03c8c17188e009436181a90d9a44d461140798ae2055403c86cb0e2e068a051c671153612f408c409f84ba028a049c0070cb219740498b8909c600f2049cb890097015c5bf80070d2619c4347803d097a04645ba80fd1ed239945b9828516f6097446c8619008b11b405c403d8ce201b42368af88057126c13e400d8d4a0054287400780ae19bc3388045001a035401e83f100562dfc5c480b10476001c87f83c1171e18f43d58b64800f011402b8007047500ae00680d5007a011402b802b182e2f9460885970476001c1f880250cde19c41e082230bd6053a015c04500ae08ec01580d507a2011401e804b01be003403d86cd0f920fc4012866f0cb619c4347800721fe0f04049863d17e230cc2cb814f0c060a842f54093878216b41e880250ce217b45908069844617aa003c65b0d1e001c26840438baa193a015c0d507a2011401e804b01be003403d86cd0f921d0c5f68c2d0b2e01a461f802b0126027c31e8c490bfa010a04fc11f0de6302a049c3d10b5a43fc2f4863d189101a60228bed001a00f4616859701aa0f441f8844300ae04f45ce80e9045e08ec1508043817a302a01ec0d507a2003402283e90056010c0348b89012600f461f409380ae305c5f6866f0d2619c434783590842105c04f87df050a2e740858150807b03541e880691712015c60b804517da00f486e86c50ee20fa461b802b001a0d4414c80f50b5a024c6244069801a03541f4802b0086009402b806901a6036c45180fb01de03745ea85f1028a306207dc0570d261a3c022812d1ebe09f400680d507d21c140be80e90cde19c406d88531146034c034802b00860f44012865b0cb204ec01e90dd021e1b2c38b815f0ace30e438386db17b62f24123845b0b9203ea0afc17d01d2066c5ed86db0ace30e209dc3e9008619c45f4810f00762ce45d2412d81b6228c0698069008a003406a83e90056010c06b80ef025a2fa45c98039021d04b634780570d260a14337867110a6228c02183d1007a437436386d3021e2e6412e910702fa22a408584eb1761043e087829881df0114006802b0086015c6098be5007a043c38040db801a03540158043004a1152069c06901aa0f44022805701a6102c20b842717d630540968b9a81a701a4022800d01aa0fa4015804307a2009402b866f0ce2036c074842100b230d45f58c15073a00f486e834b0d8a1dc407a8c43088e034a06dc66f0ce2214c034804501aa0fa4015804307a2015c349868f050a036c454810b0276057c5f28b9717560a0c04580ef09d5057e022810b0d1e015c34982850ce20bc40068045021600ac06a83d102a243e445c41518cde196433880bd04ba13ac21d85ff175104ee34780570d260a143388beb182a2e6c5d9825d09d5036e06b805702fa) (ReplayFast.packedGroup 6 0x2d4498404780fa16040f5838c8083161c01c4035808235b200ac0390c1a012c02482b7063e011c76a8393070623ec2a486a1024200d409c81710029012e09480388093203c01c40458a7a001a020c0390b0a1adc01c8041000a0ac44078613082e108c43a8fa6808300e42c288fb0082083c05c82cf0372184c4078047076a207c40c816b0c5e43a47418ed1062e1a04794873701360112023c2b10071011601c820f059e390a020c03921d200e42c38039041e1ab44328453059e167c72186a513062b6450181130132022400140398172029401c80410e621a943fa8a6b13162c341698f93022e02dc5958f1f06da001c6ad8ae08083029405c80410a222072020c0a50d4a010430581b2808300140528a6b0cf2262c28f8541007221d454481b3007e274408983cd0eaa166201fc005201d00f606881f6807700143c14039814a39aa01bc5dd017100d618d82070a92174c836807d1a7a21b438840158b0a18341c684871d2614ac26b4009871a115c1278e92800f001c77e8fdf000a00242a28014805f0dbc022401d8b0a012200ac31f1b7100361b880b8801302ec004800d168e005459f400d8012003400e800716823bf452f82d315f611b405c837107860682015c3730efe089200ec007000a002400689c114be2d0400e831d0c2e0b2477e8541185602740668a8102260ca4070823d08ce395200ecefd13fe07f452f82d3013a19fc00285410c1611b43aa88750172006454085d90afe07ec27b8df48037215c1aa4009800e00245a3400f8b0a43a439480c0801b001c51a4009859e3bf2003c6a50139001632e868f0ce21a4c32c8691000a001c007800907da3a8c0068009000a001c1f68ea3001e19c410d823100bd003625e84e50232072c5dd8bb101ce209c0064009800a006c7c58007000a19bc32d86590012001441f80b9001e001c348865b0cb21a4c3478c3101ce0f4c08c8c3b097a0074080400f800e015c3478649001e001c002866f0cb619643388c4703962ed411885cb027d003e00380050cde196c32c800f0036311c004c009003b08c42e5401b800e0072007c00700ae1a3c3248bcb00ae305c0038c490cde196432e8c470c7a00bc61b84e51d4616c400c8143094500362d88018800f001411b800f000a0fb400680350232006c0078007000a015c33786930ce21a3c06684f1145e2c2c0408bef007e07f401584ca806b311c00dc007000a00d401b8231003500de01a80050cb61964020800d023212f4337803d027d00d6007802f87da0012006c00f000e0014006823107da006e5fe8c470cb6196461b85cf017d003600280570d221a4c338868f001a0a1400d8127065600bc4938247008d00be00780050d221a4c3388081225200bc0938ff31ad2013c3478057050a196401a843f0936011c39188d880371a3c02b8693001a0a140078007000a1a44337865b0ce2039c00d88d9124e08c42368f490875003600380cd001e001402b866f0cb61a4c338868f046200e42238037007600345d28597161604dc278846d02563d240f681f304fa0212006c005009a023c00786910cb219c46b4812700aa44a4017800d006a15ec036403b800a003c34886930ce21a3c073805503962f840a58bce80733e2c0024037800a003c3388baf00aa072c5ec814b1789006e02b8ba517560974001400f8036001c00280570d221a4c338823718b20b8c1d0803704620c94007401b800e001402b86930ce21a3c07582371f5a020c00d8c5900a60a1400784cb008e0a94340400f8d1e015c34982850d2219bc0738ba517562ebc001859704ba2812003c007038e003c3528671000a01cc33780a500722c344c58a4114d6045c0ad86fb0e8e3dfa01cc0050cde1964338865d014a1cc40e48fef0171003e35286710cde003c0528792801f015c349868f000a001c11b80eb093609f43378c1717da302c12b80a5140d001e3388007001e1a9400683b8801f003c05c800500ae1a4434986710d1e316411b82e308b200dc5d58003174a08c40738ba70bce0a2c1e4400f8d221a4c347800f006e2ed401c80e7000a00944138081036a050201cc00f006e2ed433786710cba00e441380a50c52072201cc00f006e1a44349868f01cd003e003800d800a015c0378096800f001c006800f0ce2001434886590d2619741958039032a072c29884e300da0254622400f801a19c400286910d260b8c00686910d2604440d5800707a20444002866f0cb219c432e83ed07de137c0528e13082a2f2c3838bdf188a30b42638e8708720862006c007000a196432e800f006e0fb426f800d007500fe6258c471876130408c400d8ce219bc006403b8ce201b45da4039976a19bc33880a50dc100de3388126801f001c33880b90372001441f866f0ce218b45da40078d2215ea002c007001e015c348868f0cba192423880051f32030a002c0070d1e015c007846d0c92418c002401d80ae2102007c00f007600dc00384670071003e00e80b9001e00da01dc03b0039003e1f2800e807719c44944037803a00dc0258b76806f02e4097803704662e0a01bc01d000e19bc32c86710cba0e542338a9b014613940828b74803b2e2400280570cde19c400e8037182e30b41ca887306ae0e942058b9d10f23ac45e58bb5013e2fb201bc2030171007605c866f0ce2007401b40398172))) (q (q (ReplayFast.packedGroup 6 0x32ac00340dd9d220b3c017800a8117033404f88010116039406e809b00a634ac34f846d02763652072c09f1a76022c7488d2b059e11b400580750eda0392029c09f029634ac74f8e71059e119c236845f08e6026c0058e910116200403a83550f1e1c3c0c68189022216340ae80e70ff6014c06e81610ab603543238d7c81cb04542c68127109603946e2414b9a560b3c005863b013e34ec0458e9101363a7c73880e708da117c400847300ea0d543c487870f7e1e5c3ac8c6719b60e546ba8d850c8e1a7406a80d31b0e41a4174864502fe35bc465802a828b004403140d187a2034205cc3e70171050e1eb80b8827b141c05c413b89f602e209cc3ab017104de2f180b8826b146c2b440078a6a001a099c405000d04be2af8006825b14fc003412b8a76001a07dc539000d03e624b800680e701cc07c403d8c1e00f2007c3c7001d01fe2bb807e819f01ec42f40c580f61cf2048c0910acd029627882f8813f00ec695409d806a02e42f18729001501c641c84730c8e01c2028c0ed00a1021605280cf0652027203ac36f0171017e16a82d3013d015e43780848077185c18e803b00f620cc16490bd08ce395422f847303a500ee055805f063a0b248748617019a24a4062817d0076012c07d839500ea015c0d2819918b238fa03ac2c91e5602e412a82971b0608dc1148ce71de601d427740c580be02ac494831d21d2185c2c68127009603146f584230729031605c800b06e231b2055c31d0fc2031409582a3106602ac199412b80be0c7430b876909f10316136883313be213c0b1407791e2149202fc05f049620cc23240098d52002202fc0c5063a017c419861701860b1c14086050b2201dc2a5845d0811031641980c480130024319400b8012002a023c009008d04a600484a68243002419f40158012005208fc0090b790476004843a8117002404540cd8012033208dc009026904660048338822b0024178401980120062087c0090ab1042e004838082130024137410780121252082c0090801040e0048ff08203002449140ff80120cba07dc0090a0503d6004849c81df00242a840eb80121122074c009073d028600480a081cf002443e40e180122cc206fc009164503760048a3281b7002457440d980122b5a06bc00913b103560048a1a81a7002450a40d1801217b2067c00914ad032e0048a0c8183002450840bf801221a205ec00916b102ee0048a60816f00245b840b380122bb2058c009166902be0048b5c8153002453b40a580122c62051c009151d027e0048a4e813b002453f409b8012293204bc00913c902560048a72812700244ee408f80122692040c5d9017101e60048f93103500e6004844e802312440034009802200e42ae800880230044874803880230044636801100f21a9408e4079807201e404082d300221a943568d6d05620c841b38775139101e639d80118d4a00440478039059e020430680790d56024c026811b0a7229d478f800681270b3c35581ad13b501e601c808f059e14243d340118d5600e41678a91141e203c10681f9011e020430684d707e606b44ed811b03a2001c008807915d602bc4118528811f00e41678d768073029401c851f08da06ca040cd2b014a0204629408d8a860132042c345017102061678e6a80db0c7c2a5806e80c714bc00340538992001a00ec08d0039002e3fa800b0a8a2da418f86a700be2d92005cb6909ba1fd40298b0b00162a1c51f82d508da033405c80b708ce1132029c06300a6001a031ca3f00162a1c4e780cd022641d43a6870d0e8a3f343fa8b6902c224bc0c3869f1f8e2ca2029c7f500162da46e884a9082e14b476b400b80a61fd4036890516ca0b340668a3f0102273c0898a05062e24145b2806315be02640058a6910161d34386818d038e1d143a882d316d219fc474834906460cc417a814b020618840ab40818fea2da404284dc80170c5c5b48b2914d21fd4353800b16ca143402f860b042e151458589cf11762622029c7f50017024c5b484dd0a72014c248800b061a12e450289cf15be0264005808f147e0204001409396d22c2c3538b65061a033423680b90a0628fc30d80b681030204005ce5716d200fc005861509b9002e51f8a6905a6033456f852d0172002c7bf82e11d9a2c2a005ca6905a607643a2874d0ea21e6c2558b0b09221ddc1848b2904be002a047cb690a5a049c4e78b69019a044451f80b914d20b4c40387450ea21ddc59484fb0262032c79a8133150e0c8c0e3831706920b3426e40858636151402f4083863e017a036c31901062c2c5348b690fea1a9c5b2806d00a614e400386a716ca28fc4e78989022a128478f846d01fd020e5b487f50d4e1f845b24081939e044408d8d71161501de18e861700ed013e30e8543009d01f60fe82e6800b00140ce407b800a40da03cc0050b7d01de0028d5e80df0014374406d800a0de2035c00500d5018e00280ce80bf00146dc4057800a067a02ac00520f5014e0028c2a809f00147d8404d800a21d2025c0050d35012634281e2808f167c4ce8a1b210e28ca020c005080500d623084631ad9007e00281be802b28cc08989bc802300142c288fb129a004442e830703d6127c88c4009802a012401c8035003e001401c8049008200d42a080150096082c3068875041a161447d80471ae218342c280088097) (ReplayFast.packedGroup 6 0x10200bc8070085001e3ac831d00761d343868007020a009c00580a30e9a1e6c1128d76800f138455f8fda8003001c04f80070002005c01d810e802f001c00b803b002a266c02080fb100e1d343cd8d77090a0894874800a802f00ec02140078002001c00b8063859e002c00a846d0eaa0064040857f003627c404b80751b46201a00dc1fd107601f200bc0070002037474f8e91059e002c305846d0eaa00fc00c80811ce2006c6d740079a560004031810f06b6005c03180cd0002010c0038863013218342dc804d0a820452003c015100e1d2c3c58745021e218c1ad810501321bdc77580fb025e057404880b100f235dc0088411000d018e0d680179a56005c03183310646002c000854d019a0054035810f10c607f403e874b0e8a1d343e087f30f3600ac6bb88a500ea0544681859d003204dc2be864b016e025435180a10c3e0c9c6f4406b802e0c5c0058001005e033400a810f10c60d6c0fe807d01321d34423870d047a06340c580c902ba200418980030cca19a416c83ad016a079c03581650292315a031c0170016000401780150e4620c40e38d2b021e218c1ad818300f9005e0058001005e0054046801700c6106404d406380fe1d2c3a6810f10c60d6c08285170e1a026473182fb0315005e0178001011a005c00580151a5601fc031874b0e9a043c431835b020a145c38680991cc607f40b0818d0b2604bc05281c71002350c0f388da814b218c1ad810f013203347ee80ad087e000c84b81e71a4a355431f811a811b005439183231fba033c0ae8d2b00c724bc082400180da119c02180630a9a033400a860f011a34ac03f805d0e8a1d6400a835b020a08740b0848509123bac8348d77016200041d940a3890a35da031c60f00c502863538d2b09aa0382031c12f009e153400a808d08ce34ac08f80cd00fe1d14050809100c50286066807f0e8a1e7c08c80f5016202946bb8035002204ec07284cf0b16042a048c7510fb2023e35380e080ff017c170406990c6026408740638d4e028a02ec35b215e0412017c02f045a0cec44f82bb0faa1aca017c02f0c1a16141754043812a1a9c054402f80320aec16582c1059a0ab4005802f1a560b04166801500b900be017800b00320054012811d04ea0a4c040804303fa01f40a880350ada1d2c3a2836701b6378c07085171f9a120400882650ab61034290402f8016006400a802f00c6047413a804302a2118407f4063802a34ac005805d90c607f458d807c805f002c040802f001a35da017c00b1a56340c4314015805e00542c6405981f2018a017c11103b2151418f81ab00f616ec24680cd00da038c0a340158222033400a81d900b900560668059059e01fc00581110ff611b400a8069027600bc0478019010204e46d7877d0171023e3aa805880ff119c02c40699d22044c4d740659a02147464f405d8a8212ec7c58c9b028d0166088829b018a03a406686a70136044c049404982260fac0474023806e030406f802307160e4c02e8059053a002c8a0813701c2330c06680650426025416985bb0092035c4d9875280cb00940328302804701a41c780c1071209e406f807f00461504199860d0099008e06f8389019a03cc07680f1018e0e3c060827906ce1c8c0ed8697101e028401187fb0282190448b407f818201a41c78389021a11e4223881880d3037c01b807f06b2105c1cc827b08de0094034889680ff041c00580d1026e0fa401b80df07de03041b38091001604dc2a08663096a00d401281e7024a03f408180cd0a821b940b3807f01161a9c1ad88630ca604240594103801634ac075c1fd10c502461f4837d01be11bc01a8037004a190c11085cd03b20c7c067822702f20242068c0eb018200dc06f80b7006a036c1f4800b0a820d9c3318cc3096a044408380cb0206034406b83550ca61e22068c5ad01a21f1c802800b004a1e1409180e103be01f4066867d012a1d1416981310ea20bdc14a8f3481d7037c2a080c1006e009466180eb1b421b5c24585d3012a048400980a3016e0ca415b80d702ee001c270875d070a0332090c0c1198603ac0128da10dae174c06d83990016037c2a083670196084408186530f120d5406b80c102063e2c06f80cd20be076437240eb8182330c00580df006e109408380cb02063e2c075858b011a23fa075c00b0b1e0884090808d01d50486835874b0a2e0f3c0d7823d04c208ea083c99b01bf03046b640d98256018a023c119008e017c35d84890242037a060c755006f0304083814f006e0a4a060c0370032041c057809b0076030406c8081071e083c05980930152019c06640d9813600ec0608367006a0e24059800b03fa177c3e187c50f1a1d3c1aa8153012502f600d85de806f006408383670d5200dc01a838901b2002c02180bd0156167c29381fd0bbe1f0c3e2878d0e9e0d5462d81538b86017c16f40378d5200640838367006e020405e838f0b3e083c06c90e918b6149c1aa878905a221940fc8e730175053e1c48824827f004409584b4820f0d9c0a7846d0712041a084c78906a9041e0058107003204fc0a8899b0211054603e88370bbd053e00c8081006e0b3c1c780cd06ce1834050c0db1986150402680a305aa189401f80cb0142035c1aa824305c1020600c808100150536220856482972f44057854f01610396099804511fe)) (q (ReplayFast.packedGroup 5 0x22f200bc31f002d007e0f080cc801300bc004837305ca19543a6879b0055002600483b8803b000475e401b8036123c00e802303d10076066801d003e006c0408687038204ac2a485410d2a002c2478029004a34b43188023026a09a467a4025826e032c07780d71986025403380da8037006c0124027920622f40178e4300ea073a012c03f01560094013403f803a00e600084748037151c00d842505dd006e2a3801f091e013401c83670766397c6b681110a8e002c01d846b1d7a00bc48186530106006c3d78e43014e15f4328842f01ca0fcc48980768073007c06685470016001c01d846712063af404180491a0500be75e8d6d03fa00ec4814027819a007c005801d005e390c01381131d7900be00f801d0ed9009e4818ebd004e22f2014c0ab1ad9007e014801f005233d40148dd90ff6007466788650b4205a4066812b0c2642b488e8447004615e40a6813500e60e5c2468064805300a401c802f0b461bc201cc089005f001c84b801d12d500a6177801d091e152425880290b5219842c181e4805300a407e84b10d2a016c2d28edf0d6900a600e83b7005215046b64029896236ca00ec48f000e00742b18cf91022434c2a9812b0b12016c0148fa11cc20efc09a402981fa3b7c1bf401d800e007411580290ff6333c095845d026900a600e848f0b6500760178029000e006400082cd08e203344818ebd0052001c247801d0226390a00ec00b0afe00740a883670966030c1a6402f800e00962a48082803f1fec6b6401d804a02fc00d80e6802b007c3068015007e35b200ac015005e007400fc01f0072170c0034039800235b406680010082002c305875500723af400c804306e622f2021c11702a1010600a8863008215140ec8015017e01c2020c015120500e602a8c6c805f03dc0304017825a012a00ac07b007635b2003cd6d0003005c2338d2b002e119c2a1806f062e01040038001019a005403f805f0e961d143a687c10ea21e7c3608043009e046401780190b1600e474481311e6a021401a87650276002c0ac80eb10c6041419480b7013a36d42cd8143220500be0178038809f00542a1806f062e013c476805c809f04cc02c402f84a61d4402f8e891e6a021401a813b005e04cc0a2402f8912069a00bc007005e018c0218007008220040178017002a201c3a6870d00d206340e3804100020e9c08a402f80820004017809b01a6022c02981c706460ca441880d480830004113402780ea340a00bc007002e39c4031835a802f119c1ad4007800e01ec01d835a800f266c003803b009e043a003c09f007600540038745002d001e017809f0076005400b800701f6) (q (ReplayFast.packedGroup 4 0xd40028019003622f475e89031c861aa405e852506ce015c066850b01761bdc095400d801235b400380030de200d405588010036013409580cd0282052c27a80230d5204a469840098c1635b2003c0070c1e182c01c4007800e00242338ebd0006001c00480ab1df21bc400c858700be002c2bf8003007a006c0668e4302260b843a28fcd008e15ac0064009800e0004001801b000a0f2c2c38003003600247b28f9a8013020400c8003003600340a580091ec50036099800c800f001c001801b01561bc4066800108521a240078b050b0a36cc0288305010e00dc7ce8676801f00440054005801e16440108031005a00cc001801b00021a2400282dd002a004c25b80b50706443c1be813f001610a40a584f5005e3b82007c00309260d646f1800f1ad900460408026801f000c30586f106b212da006c01101b100260858139011d000e0008c6d003a000c08b80cc8007000475e80010006005463680cd00fe1d343cd80030002001c01d860b064201b400b800b213a3cf40804003824e000448c8007000618540008c6d1d7a0094022804d00fe1d343cd80cd001212b4231800d001e002a012c00700023af463681751e3e0334004c4630279000e2c68007007600046368ebd117a008c0018e8302ea0b4c43280090015008e4818e430132) (ReplayFast.packedGroup 1 0x235b43aa80010006006c00486f1000a026c05880af0126007c0544005801a35b4003800300121bc4055855d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31234 : (runProg 6 (evenMask 217) (s31234,get4 s31234 0) p31234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h92 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3986 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R Z5296 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1900 117),Z6446,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7176,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4312 u90 90) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1126,(R Z5564 u124 124),Z1126,Z1126⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7366 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4731 u124 124) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5771,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R Z6881 u116 116),Z2254,Z2254⟩,⟨Z3443,Z7622,Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4887 u76 76) u124 124),Z654,Z654⟩,⟨Z1743,Z5994,Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z7010,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R (R Z5361 u90 90) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨Z2831,(R Z7211 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z272,Z4478,Z272,Z272⟩,⟨(R u71 Z1167 71),Z5669,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6778,Z2136,Z2136⟩,⟨Z3231,(R Z7430 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z473,(R Z4770 u76 76),Z473,Z473⟩,⟨(R u126 Z1546 126),Z5799,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6900,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7683 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z693,(R Z4956 u91 91),Z693,Z693⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨Z2596,Z7042,Z2596,Z2596⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5407 u90 90) u127 127),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6666 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u64 Z2896 64),(R Z7274 u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4582 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5700 u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2194,Z6807,Z2194,Z2194⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z4812 u76 76) u91 91) u127 127),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5826 u124 124),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u126 Z2386 126),Z6934,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z7778 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z722 7),(R Z5034 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨Z2656,Z7071,Z2656,Z2656⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4228,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5492 u91 91) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2067 104),(R Z6727 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4670 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5742 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2237 u108 108),(R Z6852 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3386,(R Z7561 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4862 u76 76),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5855 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6973,Z2429,Z2429⟩,⟨Z3595,(R Z7829 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5206 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R Z6342 u116 116),Z1833,Z1833⟩,⟨Z2677,Z7119,Z2677,Z2677⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3994 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5305 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,Z6470,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7186 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4344 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5576 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),Z7377,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4736 u76 76) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z5776,Z1485,Z1485⟩,⟨Z2258,Z6886,Z2258,Z2258⟩,⟨Z3451,Z7637,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4892 u76 76) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1752,(R Z6014 u108 108),Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z7016,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u76 76) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5373 u90 90),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u104 Z1965 104),Z6602,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2850,Z7232,Z2850,Z2850⟩⟩,⟨⟨Z295,(R Z4508 u124 124),Z295,Z295⟩,⟨(R u71 Z1174 71),Z5677,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6786,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7457 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4777 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,(R Z5805 u124 124),Z1566,Z1566⟩,⟨Z2330,Z6906,Z2330,Z2330⟩,⟨Z3506,Z7706,Z3506,Z3506⟩⟩,⟨⟨Z700,Z4969,Z700,Z700⟩,⟨Z1771,Z6122,Z1771,Z1771⟩,⟨Z2611,(R Z7049 u108 108),Z2611,Z2611⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),(R (R Z5415 u90 90) u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),(R Z6698 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7280,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1223 96),(R (R Z5707 u124 124) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2210,(R Z6816 u116 116),Z2210,Z2210⟩,⟨Z3353,(R Z7510 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z551,(R (R Z4825 u76 76) u127 127),Z551,Z551⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5836 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u126 Z2393 126),(R Z6942 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,(R Z7785 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z769,(R Z5041 u127 127),Z769,Z769⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨(R Z2660 u116 116),Z7076,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R (R Z5497 u91 91) u124 124),Z1104,Z1104⟩,⟨(R u104 Z2071 104),Z6733,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2962 121),Z7325,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4688 u124 124),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1352,(R Z5750 u124 124),Z1352,Z1352⟩,⟨Z2241,(R Z6861 u116 116),Z2241,Z2241⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R Z4867 u76 76) u127 127),Z621,Z621⟩,⟨Z1713,(R (R Z5862 u124 124) u127 127),Z1713,Z1713⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6980 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3613,(R (R Z7838 u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),Z6374,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2689 u20 20),Z7145,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5312 u124 124) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6502,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7193,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4384,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5585 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6763,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z7385,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4741 u76 76),Z440,Z440⟩,⟨(R Z1497 u125 125),(R Z5781 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2262,Z6890,Z2262,Z2262⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩,⟨⟨Z680,(R (R Z4901 u76 76) u124 124),Z680,Z680⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7025 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5381 u90 90) u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1977,(R Z6622 u116 116),Z1977,Z1977⟩,⟨Z2857,(R Z7244 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z302 7),(R Z4547 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R Z5686 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6793,Z2180,Z2180⟩,⟨Z3317,(R Z7472 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R Z4789 u76 76) u90 90),Z503,Z503⟩,⟨(R u96 Z1581 96),(R Z5814 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2344 u125 125),Z6914,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,(R Z7716 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z704,(R Z5011 u127 127),Z704,Z704⟩,⟨Z1779,Z6142,Z1779,Z1779⟩,⟨Z2619,Z7055,Z2619,Z2619⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4120 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1064 117),(R (R Z5452 u91 91) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7289 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4616 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1228 96),(R Z5715 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2226,(R Z6825 u108 108),Z2226,Z2226⟩,⟨Z3372,(R Z7518 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z559,(R Z4843 u76 76),Z559,Z559⟩,⟨(R u1 Z1672 1),(R Z5841 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,(R Z6955 u108 108),Z2403,Z2403⟩,⟨Z3572,(R Z7799 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z782 u32 32),(R Z5046 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z7089,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5502 u91 91) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2075 104),Z6742,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7336,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4707 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1361,Z5755,Z1361,Z1361⟩,⟨Z2246,(R Z6867 u116 116),Z2246,Z2246⟩,⟨Z3424,Z7606,Z3424,Z3424⟩⟩,⟨⟨Z632,(R Z4873 u76 76),Z632,Z632⟩,⟨Z1726,(R (R Z5872 u124 124) u127 127),Z1726,Z1726⟩,⟨Z2461,Z6986,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5266 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6398,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u117 Z2746 117),(R Z7156 u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5330 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1952 104),Z6522,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2815 126),Z7203,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z267,Z4396,Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5662 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),Z7405,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z457,(R Z4746 u76 76),Z457,Z457⟩,⟨(R u126 Z1535 126),(R (R Z5788 u124 124) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2268,Z6895,Z2268,Z2268⟩,⟨Z3473,(R Z7669 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z687,(R Z4936 u127 127),Z687,Z687⟩,⟨Z1761,Z6074,Z1761,Z1761⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7033 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5402 u90 90) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1995 7),Z6642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2876 u127 127),Z7265,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4556,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1210 96),Z5695,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2187,(R Z6802 u108 108),Z2187,Z2187⟩,⟨Z3322,(R Z7485 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z518,(R (R Z4796 u76 76) u90 90),Z518,Z518⟩,⟨(R u96 Z1635 96),(R Z5821 u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2377 126),Z6921,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3533,(R (R Z7728 u108 108) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z714 7),(R Z5019 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z6162 u116 116),Z1789,Z1789⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5472 u91 91) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2059 104),Z6719,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2949 121),Z7300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4656,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5737 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z6835 u108 108),Z2233,Z2233⟩,⟨Z3378,(R Z7548 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4848 u76 76) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5850 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6964,Z2412,Z2412⟩,⟨Z3589,(R Z7819 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z800 96),(R Z5054 u124 124),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1826,Z6318,Z1826,Z1826⟩,⟨Z2669,Z7109,Z2669,Z2669⟩,Z3835⟩⟩,⟨⟨⟨Z163,(R Z4303 u90 90),Z163,Z163⟩,⟨Z1121,(R Z5530 u124 124),Z1121,Z1121⟩,⟨(R u104 Z2079 104),Z6749,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z3022 57),Z7347,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4726 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5760 u127 127),Z1447,Z1447⟩,⟨Z2250,Z6873,Z2250,Z2250⟩,⟨Z3430,(R Z7616 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4881 u76 76) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1736,Z5970,Z1736,Z1736⟩,⟨(R u104 Z2495 104),Z7003,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3649⟩,⟨⟨Z864,(R Z5275 u124 124),Z864,Z864⟩,⟨Z1893,Z6422,Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R (R Z7168 u108 108) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3988 u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u20 20),(R Z5297 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u117 Z1903 117),Z6450,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7181,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4316 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1127,(R Z5570 u124 124),Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z6755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7370,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4732 u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5772 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2255,(R Z6883 u116 116),Z2255,Z2255⟩,⟨Z3445,(R (R Z7628 u108 108) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4888 u76 76) u127 127),Z657,Z657⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R Z7012 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4032 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R (R Z5362 u90 90) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1961 104),(R Z6586 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2833,Z7221,Z2833,Z2833⟩⟩,⟨⟨Z287,Z4480,Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5670 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6779,Z2140,Z2140⟩,⟨(R Z3237 u61 61),Z7438,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z484,(R Z4772 u76 76),Z484,Z484⟩,⟨Z1553,(R Z5800 u124 124),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6901,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R Z7684 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z695,(R Z4959 u91 91),Z695,Z695⟩,⟨Z1766,Z6110,Z1766,Z1766⟩,⟨Z2605,Z7044,Z2605,Z2605⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4096,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u53 53),(R Z5409 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6670,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u104 Z2907 104),Z7275,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4583 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R Z5701 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2196,Z6811,Z2196,Z2196⟩,⟨Z3339,Z7505,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4816 u76 76),Z547,Z547⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5827 u127 127),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R u126 Z2388 126),Z6937,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z7780 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z6190,Z1805,Z1805⟩,⟨Z2657,Z7073,Z2657,Z2657⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4234,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5493 u91 91) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2068 104),(R Z6729 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2956 121),Z7313,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4671 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5744,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),(R Z6854 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3388,(R (R Z7562 u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z611,(R Z4863 u76 76),Z611,Z611⟩,⟨(R u65 Z1703 65),(R Z5856 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6975,Z2432,Z2432⟩,⟨Z3606,(R Z7830 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5207 u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6354,Z1834,Z1834⟩,⟨Z2678,Z7122,Z2678,Z2678⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3996 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5306 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,(R Z6478 u108 108),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7188,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4363 u91 91) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5579 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R Z6760 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3088 64),(R Z7379 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4737 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5777 u124 124),Z1487,Z1487⟩,⟨Z2259,Z6887,Z2259,Z2259⟩,⟨Z3454,(R Z7639 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4893 u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,Z6018,Z1753,Z1753⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7018 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5375 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1966 104),Z6606,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2852 117),(R Z7234 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z296,(R Z4510 u127 127),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5678 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6787,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7464 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4782 u76 76) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1569,(R Z5806 u127 127),Z1569,Z1569⟩,⟨Z2334,Z6910,Z2334,Z2334⟩,⟨Z3517,(R Z7708 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z701,(R Z5000 u124 124),Z701,Z701⟩,⟨Z1773,Z6126,Z1773,Z1773⟩,⟨(R Z2612 u116 116),(R Z7051 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),(R (R Z5416 u90 90) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),(R Z6702 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7281 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4596,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5708,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2212,Z6818,Z2212,Z2212⟩,⟨Z3355,Z7511,Z3355,Z3355⟩⟩,⟨⟨Z553,(R Z4839 u76 76),Z553,Z553⟩,⟨Z1659,(R (R Z5837 u124 124) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6947,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,Z7786,Z3568,Z3568⟩⟩,⟨⟨Z771,Z5042,Z771,Z771⟩,⟨Z1815,(R Z6218 u108 108),Z1815,Z1815⟩,⟨(R Z2661 u116 116),(R Z7078 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5498 u91 91) u127 127),Z1107,Z1107⟩,⟨(R u104 Z2072 104),Z6737,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2963 121),Z7326,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4691 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,(R Z5751 u127 127),Z1355,Z1355⟩,⟨Z2243,Z6863,Z2243,Z2243⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨Z623,(R Z4869 u76 76),Z623,Z623⟩,⟨Z1717,(R Z5866 u124 124),Z1717,Z1717⟩,⟨(R (R Z2452 u79 79) u127 127),Z6981,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3620,(R Z7839 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z6378,Z1848,Z1848⟩,⟨(R Z2690 u20 20),(R Z7148 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4012 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5317 u90 90) u91 91),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z6506,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7196,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4386,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5586 u124 124) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),(R Z7386 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z452,(R Z4742 u76 76),Z452,Z452⟩,⟨(R Z1498 u125 125),(R Z5782 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2264,Z6892,Z2264,Z2264⟩,⟨Z3470,Z7661,Z3470,Z3470⟩⟩,⟨⟨Z681,(R (R Z4902 u76 76) u127 127),Z681,Z681⟩,⟨Z1758,Z6046,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7026,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5388 u90 90) u124 124),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1990 7),Z6626,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z7258,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R Z4548 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1206 u32 32),(R Z5691 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2183 u108 108),Z6794,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R Z7475 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4790 u76 76) u90 90),Z514,Z514⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5815 u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R Z2345 u125 125),Z6917,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,(R Z7719 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),Z5012,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨Z2620,Z7056,Z2620,Z2620⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5453 u91 91) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7293,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4643 u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z5718,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z6827 u116 116),Z2228,Z2228⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩,⟨⟨Z561,(R Z4844 u76 76),Z561,Z561⟩,⟨(R u1 Z1678 1),(R Z5842 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2404,(R Z6957 u116 116),Z2404,Z2404⟩,⟨Z3574,(R Z7801 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z783 u32 32),Z5048,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1820,(R Z6286 u116 116),Z1820,Z1820⟩,⟨Z2665,Z7095,Z2665,Z2665⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4276 u90 90),Z141,Z141⟩,⟨Z1115,(R (R Z5506 u91 91) u124 124),Z1115,Z1115⟩,⟨(R u104 Z2076 104),(R Z6744 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3019 57),Z7337,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4722 u124 124),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1363 u28 28),Z5756,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R Z6870 u108 108),Z2247,Z2247⟩,⟨Z3425,(R Z7608 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z635,(R (R Z4874 u76 76) u124 124),Z635,Z635⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨(R u64 Z2464 64),(R Z6988 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R Z5267 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7159 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4025 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z5338 u90 90) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1953 104),(R Z6526 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2816 126),Z7204,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z268,Z4412,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5663,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6773,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7407 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z459,(R Z4748 u76 76),Z459,Z459⟩,⟨(R u126 Z1536 126),Z5790,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,(R Z6897 u108 108),Z2295,Z2295⟩,⟨Z3489,(R Z7674 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z4946 u90 90),Z689,Z689⟩,⟨Z1762,Z6078,Z1762,Z1762⟩,⟨(R (R Z2582 u54 54) u58 58),Z7037,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5403 u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6646 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z7266,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),Z4558,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5696 u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2188 u108 108),Z6803,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,Z7489,Z3323,Z3323⟩⟩,⟨⟨Z519,(R (R (R Z4797 u76 76) u90 90) u124 124),Z519,Z519⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5822 u127 127),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u126 Z2380 126),Z6925,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7729 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R Z5020 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z6166,Z1790,Z1790⟩,⟨Z2651,(R Z7064 u108 108),Z2651,Z2651⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5475 u91 91),Z1082,Z1082⟩,⟨(R u104 Z2061 104),Z6723,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4666 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5738,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z6837 u116 116),Z2234,Z2234⟩,⟨Z3382,(R Z7550 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4857 u76 76) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),(R Z5851 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z6965,Z2413,Z2413⟩,⟨Z3591,(R Z7821 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u96 Z804 96),(R Z5055 u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1827,Z6322,Z1827,Z1827⟩,⟨Z2671,Z7111,Z2671,Z2671⟩,Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4307 u90 90) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,(R Z5531 u127 127),Z1123,Z1123⟩,⟨(R u104 Z2080 104),Z6750,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z3029 57),(R Z7349 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4727 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5766 u124 124),Z1461,Z1461⟩,⟨Z2251,(R Z6878 u108 108),Z2251,Z2251⟩,⟨Z3433,(R Z7619 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z651 u79 79),(R Z4883 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1738,Z5974,Z1738,Z1738⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7005 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3651⟩,⟨⟨Z869,Z5279,Z869,Z869⟩,⟨(R Z1894 u53 53),Z6426,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7169 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3990 u76 76) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z5301 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1905 117),Z6458,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7182,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z194,(R Z4328 u91 91),Z194,Z194⟩,⟨Z1128,(R Z5571 u127 127),Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7371,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5773 u127 127),Z1476,Z1476⟩,⟨Z2256,Z6884,Z2256,Z2256⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4889 u76 76),Z663,Z663⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7013,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4037 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R (R Z5371 u90 90) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1962 104),Z6590,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2848 u53 53),(R Z7223 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z293,Z4486,Z293,Z293⟩,⟨(R u71 Z1171 71),(R Z5671 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7440 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4774 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1564,Z5802,Z1564,Z1564⟩,⟨(R (R Z2320 u46 46) u61 61),Z6903,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩,⟨⟨Z696,(R (R Z4964 u91 91) u124 124),Z696,Z696⟩,⟨Z1768,Z6114,Z1768,Z1768⟩,⟨(R Z2607 u116 116),Z7046,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1047 u53 53),(R (R Z5410 u90 90) u124 124),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6690 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2914 104),(R Z7276 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4584 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),(R Z5705 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,Z6812,Z2198,Z2198⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4819 u76 76),Z548,Z548⟩,⟨(R u96 Z1646 96),(R Z5830 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u126 Z2390 126),Z6939,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,(R Z7783 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),Z5039,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,Z6202,Z1808,Z1808⟩,⟨Z2658,Z7074,Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5494 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2069 104),Z6731,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2957 121),Z7314,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4683,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5745 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2239 u108 108),Z6856,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3390,(R Z7563 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z615,(R Z4865 u76 76),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5860 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u79 79),Z6976,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3608,(R Z7832 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5220 u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6358,Z1838,Z1838⟩,⟨Z2680,(R Z7124 u108 108),Z2680,Z2680⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4002 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R Z5310 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,(R Z6486 u116 116),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7190,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5580 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6761,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7381 u116 116),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4739 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u125 125),(R Z5778 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2260,Z6888,Z2260,Z2260⟩,⟨Z3456,(R Z7641 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4895 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,(R Z6022 u116 116),Z1754,Z1754⟩,⟨(R u121 Z2547 121),(R Z7020 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5376 u90 90),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1969,(R Z6614 u108 108),Z1969,Z1969⟩,⟨(R u117 Z2854 117),Z7241,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z297,Z4531,Z297,Z297⟩,⟨Z1182,(R Z5679 u127 127),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6789 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7468,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4783 u76 76) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1574 u32 32),Z5808,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2336,Z6911,Z2336,Z2336⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩,⟨⟨Z702,(R Z5001 u127 127),Z702,Z702⟩,⟨Z1776,Z6134,Z1776,Z1776⟩,⟨Z2613,Z7053,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4115 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z6710 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7282,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4600,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5710,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2213,Z6822,Z2213,Z2213⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨Z555,(R Z4840 u76 76),Z555,Z555⟩,⟨(R u1 Z1663 1),Z5838,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,⟨Z3569,(R (R Z7792 u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z779 u32 32),Z5044,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1816,Z6222,Z1816,Z1816⟩,⟨(R Z2662 u116 116),(R Z7080 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4256 u90 90) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5500 u91 91),Z1108,Z1108⟩,⟨(R u104 Z2073 104),Z6740,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7332,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4703 u124 124),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,(R (R Z5752 u124 124) u127 127),Z1358,Z1358⟩,⟨Z2244,(R Z6865 u108 108),Z2244,Z2244⟩,⟨Z3417,(R Z7584 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z625,(R Z4870 u76 76),Z625,Z625⟩,⟨Z1723,(R Z5867 u127 127),Z1723,Z1723⟩,⟨(R (R Z2453 u79 79) u127 127),Z6983,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3627,(R (R Z7849 u108 108) u116 116),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z845 65),(R Z5256 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),(R Z6386 u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2691 u20 20),Z7152,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4014 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,(R (R (R Z5325 u90 90) u91 91) u124 124),Z928,Z928⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6510,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z7198 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4388,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5660,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z7387,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R Z4743 u76 76),Z453,Z453⟩,⟨(R Z1499 u125 125),(R Z5786 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2265,Z6893,Z2265,Z2265⟩,⟨Z3471,(R Z7663 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z683,(R (R (R Z4903 u76 76) u124 124) u127 127),Z683,Z683⟩,⟨Z1759,Z6054,Z1759,Z1759⟩,⟨Z2560,(R Z7031 u108 108),Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R (R Z5395 u90 90) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2863 117),Z7259,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4551 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5692 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2185 u108 108),Z6799,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z7477 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z515,(R (R Z4792 u76 76) u90 90),Z515,Z515⟩,⟨(R u96 (R u92 Z1633 92) 96),(R (R Z5816 u124 124) u127 127),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R Z2346 u125 125),Z6918,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,(R Z7721 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z6154 u108 108),Z1787,Z1787⟩,⟨Z2623,Z7057,Z2623,Z2623⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4196 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5463 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u104 Z2057 104),Z6716,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4644 u124 124),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5723 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6832,Z2230,Z2230⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨Z564,(R Z4846 u76 76),Z564,Z564⟩,⟨Z1680,(R Z5845 u124 124),Z1680,Z1680⟩,⟨Z2407,Z6958,Z2407,Z2407⟩,⟨Z3575,(R Z7812 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z784 u32 32),(R Z5049 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1821,Z6306,Z1821,Z1821⟩,⟨Z2667,Z7101,Z2667,Z2667⟩,Z3830⟩⟩,⟨⟨⟨Z156,(R Z4284 u90 90),Z156,Z156⟩,⟨Z1118,(R (R Z5507 u91 91) u127 127),Z1118,Z1118⟩,⟨(R u104 Z2077 104),(R Z6746 u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z3020 57),(R Z7339 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4723 u124 124),Z387,Z387⟩,⟨(R Z1364 u28 28),Z5758,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z6871,Z2248,Z2248⟩,⟨Z3427,Z7612,Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z4875 u76 76) u127 127),Z644,Z644⟩,⟨Z1734,Z5958,Z1734,Z1734⟩,⟨(R u104 Z2482 104),Z7001,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3645⟩,⟨⟨(R u65 Z853 65),Z5268,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,Z6414,Z1873,Z1873⟩,⟨(R u117 Z2749 117),(R Z7161 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5353 u90 90),Z943,Z943⟩,⟨(R u104 Z1954 104),Z6570,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2818 126),Z7208,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R Z4415 u124 124),Z269,Z269⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6775 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3219 64),Z7417,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z461,(R (R Z4749 u76 76) u124 124),Z461,Z461⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5794 u124 124),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,⟨Z3491,(R Z7676 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z690,(R (R Z4950 u90 90) u124 124),Z690,Z690⟩,⟨Z1763,(R Z6086 u108 108),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z7038,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5405 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R Z7268 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z316 7),Z4562,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),(R Z5697 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2189,(R Z6804 u116 116),Z2189,Z2189⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z4798 u76 76) u90 90) u127 127),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5823,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z7770,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R Z5027 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6174,Z1791,Z1791⟩,⟨Z2652,Z7069,Z2652,Z2652⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5479 u91 91) u124 124),Z1088,Z1088⟩,⟨(R u104 Z2062 104),Z6724,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2952 121),(R Z7303 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4667 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5740,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2235,Z6849,Z2235,Z2235⟩,⟨Z3384,(R Z7553 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4859 u76 76),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5852 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2427,(R Z6967 u108 108),Z2427,Z2427⟩,⟨Z3593,(R Z7827 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5056 u124 124) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1828,Z6326,Z1828,Z1828⟩,⟨Z2672,Z7112,Z2672,Z2672⟩,Z3839⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4308 u90 90) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1124,Z5544,Z1124,Z1124⟩,⟨(R u104 Z2081 104),Z6751,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z3030 57),Z7363,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4728 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,Z5768,Z1464,Z1464⟩,⟨Z2252,(R (R Z6879 u108 108) u116 116),Z2252,Z2252⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨Z652,(R Z4884 u76 76),Z652,Z652⟩,⟨Z1740,Z5978,Z1740,Z1740⟩,⟨Z2507,Z7006,Z2507,Z2507⟩,Z3658⟩,⟨⟨Z882,(R Z5283 u124 124),Z882,Z882⟩,⟨(R Z1895 u53 53),(R Z6434 u108 108),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),Z7173,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3992 u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z5302 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1914 117),Z6462,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7184 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4340 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5575 u124 124),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6757,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z7373 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4735 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,Z5774,Z1481,Z1481⟩,⟨Z2257,Z6885,Z2257,Z2257⟩,⟨Z3447,Z7636,Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4891 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z7015,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4038 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R (R Z5372 u90 90) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1963 104),(R Z6594 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2849 u53 53),Z7227,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z294,(R Z4506 u124 124),Z294,Z294⟩,⟨(R u71 Z1172 71),Z5673,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6784,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7455,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4775 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1565,Z5804,Z1565,Z1565⟩,⟨Z2325,Z6905,Z2325,Z2325⟩,⟨Z3505,(R Z7701 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z699,(R (R Z4965 u91 91) u127 127),Z699,Z699⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨(R Z2608 u116 116),Z7047,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1048 u53 53),(R (R Z5411 u90 90) u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6694 u108 108) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2920 104),(R Z7279 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z322 71),Z4590,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1222 96),(R Z5706 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2207,(R Z6814 u108 108),Z2207,Z2207⟩,⟨Z3352,(R Z7508 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z550,(R (R Z4824 u76 76) u124 124),Z550,Z550⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5835 u124 124),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u126 Z2391 126),Z6940,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7784,Z3564,Z3564⟩⟩,⟨⟨Z758,(R Z5040 u124 124),Z758,Z758⟩,⟨Z1813,Z6206,Z1813,Z1813⟩,⟨Z2659,Z7075,Z2659,Z2659⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5496 u91 91),Z1103,Z1103⟩,⟨(R u104 Z2070 104),Z6732,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2961 121),Z7320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4687 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5746 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u108 108),(R Z6859 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z4866 u76 76) u124 124),Z620,Z620⟩,⟨Z1712,(R Z5861 u127 127),Z1712,Z1712⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6978 u108 108),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3611,(R Z7837 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5221 u91 91) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1839 u40 40),Z6370,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2683,Z7139,Z2683,Z2683⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4006 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z5311 u127 127),Z909,Z909⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6498,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7191,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4382,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5584 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z6762 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),(R Z7384 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R Z4740 u76 76),Z436,Z436⟩,⟨(R Z1496 u125 125),Z5780,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2261,Z6889,Z2261,Z2261⟩,⟨Z3458,Z7642,Z3458,Z3458⟩⟩,⟨⟨Z679,(R (R Z4896 u76 76) u124 124),Z679,Z679⟩,⟨Z1755,Z6026,Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z7023 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R (R Z5380 u90 90) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1975,Z6618,Z1975,Z1975⟩,⟨(R u117 Z2855 117),Z7242,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z298,Z4543,Z298,Z298⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5685 u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2171,(R Z6791 u116 116),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7470 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z493,(R (R Z4787 u76 76) u90 90),Z493,Z493⟩,⟨(R Z1577 u32 32),(R Z5809 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2342 u125 125),(R Z6913 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,(R Z7714 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z703,(R Z5010 u124 124),Z703,Z703⟩,⟨Z1777,Z6138,Z1777,Z1777⟩,⟨Z2617,Z7054,Z2617,Z2617⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1062 117),(R (R Z5429 u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R (R Z7288 u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4602,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),Z5714,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2214,Z6823,Z2214,Z2214⟩,⟨Z3359,Z7516,Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z4842 u76 76),Z557,Z557⟩,⟨(R u1 Z1666 1),Z5840,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6953,Z2402,Z2402⟩,⟨Z3570,Z7797,Z3570,Z3570⟩⟩,⟨⟨Z780,(R Z5045 u124 124),Z780,Z780⟩,⟨Z1817,(R Z6226 u116 116),Z1817,Z1817⟩,⟨(R Z2663 u116 116),Z7083,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5501 u91 91) u124 124),Z1110,Z1110⟩,⟨(R u104 Z2074 104),Z6741,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7334,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4704 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,Z5754,Z1359,Z1359⟩,⟨Z2245,Z6866,Z2245,Z2245⟩,⟨Z3422,Z7599,Z3422,Z3422⟩⟩,⟨⟨Z631,(R Z4871 u76 76),Z631,Z631⟩,⟨Z1724,(R (R Z5868 u124 124) u127 127),Z1724,Z1724⟩,⟨Z2454,Z6984,Z2454,Z2454⟩,⟨Z3633,(R (R Z7851 u108 108) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R Z5257 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R Z6394 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2692 u20 20),(R Z7154 u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4020 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1951 104),(R Z6518 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2813 126),(R Z7200 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,Z4392,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5661 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R (R Z7393 u108 108) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z456,(R Z4745 u76 76),Z456,Z456⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5787 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2267,Z6894,Z2267,Z2267⟩,⟨Z3472,Z7667,Z3472,Z3472⟩⟩,⟨⟨Z684,(R Z4935 u124 124),Z684,Z684⟩,⟨Z1760,Z6058,Z1760,Z1760⟩,⟨Z2576,(R (R Z7032 u108 108) u116 116),Z2576,Z2576⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4068,Z35,Z35⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5401 u90 90) u124 124),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1993 7),(R Z6638 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2864 117),(R Z7261 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4554,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),Z5693,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),Z6800,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R Z7484 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z517,(R (R Z4793 u76 76) u90 90),Z517,Z517⟩,⟨(R u96 Z1634 96),Z5817,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2347 u125 125),Z6920,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,Z7722,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6158,Z1788,Z1788⟩,⟨Z2629,Z7061,Z2629,Z2629⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5471 u91 91) u124 124),Z1077,Z1077⟩,⟨(R u104 Z2058 104),Z6717,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7296,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4652,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5736 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,Z6833,Z2232,Z2232⟩,⟨Z3376,Z7546,Z3376,Z3376⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4847 u76 76) u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5846 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z6959,Z2409,Z2409⟩,⟨Z3579,(R (R Z7813 u108 108) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u96 Z798 96),(R Z5050 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1822,Z6314,Z1822,Z1822⟩,⟨Z2668,Z7107,Z2668,Z2668⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4294 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1119,(R (R (R Z5508 u91 91) u124 124) u127 127),Z1119,Z1119⟩,⟨(R u104 Z2078 104),Z6748,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3021 57),Z7346,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4724 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5759 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R Z6872 u116 116),Z2249,Z2249⟩,⟨Z3428,(R Z7614 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z646 u79 79),(R Z4878 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u104 Z2489 104),Z7002,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3647⟩,⟨⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6418,Z1876,Z1876⟩,⟨(R u117 Z2755 117),Z7162,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),(R Z5356 u90 90),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1956,Z6574,Z1956,Z1956⟩,⟨Z2825,Z7209,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4416 u124 124),Z270,Z270⟩,⟨(R u71 Z1165 71),Z5666,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6777 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3221 64),Z7428,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z462,(R (R Z4750 u76 76) u127 127),Z462,Z462⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5796,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2313,(R Z6899 u116 116),Z2313,Z2313⟩,⟨Z3498,Z7677,Z3498,Z3498⟩⟩,⟨⟨Z692,(R (R Z4951 u90 90) u127 127),Z692,Z692⟩,⟨Z1764,(R Z6094 u116 116),Z1764,Z1764⟩,⟨(R (R Z2586 u54 54) u58 58),Z7041,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,(R (R Z5406 u90 90) u124 124),Z1024,Z1024⟩,⟨(R Z1998 u40 40),(R Z6658 u108 108),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u64 Z2887 64),Z7272,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1217 96),Z5699,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2193,Z6805,Z2193,Z2193⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4811 u76 76) u91 91) u124 124),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1640 96),Z5825,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2384 126),(R Z6928 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z7776,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,Z6178,Z1796,Z1796⟩,⟨Z2655,Z7070,Z2655,Z2655⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R (R Z5486 u91 91) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2064 104),Z6725,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2953 121),Z7308,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4668 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5741 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),Z6850,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3385,(R Z7555 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z602,(R Z4861 u76 76),Z602,Z602⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,Z6971,Z2428,Z2428⟩,⟨Z3594,(R (R Z7828 u108 108) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5194 u90 90),Z811,Z811⟩,⟨Z1832,(R Z6334 u108 108),Z1832,Z1832⟩,⟨Z2674,(R Z7114 u108 108),Z2674,Z2674⟩,Z3840⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4311 u90 90) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1125,(R Z5549 u124 124),Z1125,Z1125⟩,⟨(R u104 Z2082 104),Z6752,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z3031 57),Z7364,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4730 u124 124) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5769,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,(R Z6880 u108 108),Z2253,Z2253⟩,⟨Z3441,(R Z7621 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4886 u76 76),Z653,Z653⟩,⟨Z1741,Z5986,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R Z885 u20 20),(R Z5290 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1897 u53 53),(R Z6442 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z7174,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z3984 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31234 ok31234)
