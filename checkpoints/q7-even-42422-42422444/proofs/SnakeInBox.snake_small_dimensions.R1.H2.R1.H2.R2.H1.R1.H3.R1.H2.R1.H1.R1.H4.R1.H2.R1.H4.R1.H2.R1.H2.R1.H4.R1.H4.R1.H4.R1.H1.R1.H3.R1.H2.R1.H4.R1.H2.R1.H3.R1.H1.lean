import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s29682 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125353654517824) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 1035927976698921014) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 101165002326036) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7305703380186586021930) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 116553870016540) (lf 1433739) (lf 1433739)) (node (lf 4362543159) (lf 981894675969933370) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 104465013653546) (lf 6510288969) (lf 6510288969)) (lf 3178773)) (node (node (lf 3825475605) (lf 4295327784) (lf 3825475605) (lf 3825475605)) (node (lf 112713432342661) (lf 1026943867054456896) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338081) (lf 6272613637970259607564) (lf 6510338081) (lf 6510338081)) (lf 3490133)) (node (node (lf 15235063971) (lf 1144039658134208552) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 9150548947436481200212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892553) (lf 7010456384819777716246) (lf 1892553) (lf 1892553)) (lf 4295196683))) (node (node (node (lf 7158066364012550996100) (lf 1035937872303685643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 104463671476246) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781975) (lf 7305793459875714990136) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1053942375476805660) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 1117015860944044090) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570696) (lf 114361557975096) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309863)) (node (node (lf 981871590588432522) (lf 963870381587218472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56629748359235) (lf 8412634141893413404744) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 125355399856260) (lf 109955995140140) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 8412724221582542372950) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 7674566195271317061658) (lf 129207851638955) (lf 129207851638955)) (lf 109960223064104))) (node (node (node (lf 188423) (lf 1035945571099918422) (lf 188423) (lf 188423)) (node (lf 1351829) (lf 9150539923744552026166) (lf 1351829) (lf 1351829)) (node (lf 135804653084887) (lf 101165807632416) (lf 135804653084887) (lf 135804653084887)) (lf 140204310257855)) (node (node (lf 14161191059) (lf 128649974513692) (lf 14161191059) (lf 14161191059)) (node (lf 35737953509409) (lf 1117002666804314176) (lf 35737953509409) (lf 35737953509409)) (node (lf 999919527894007962) (lf 111063962566726) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035)) (node (node (lf 6375596055) (lf 123151745286184) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665412) (lf 9150548940839411433544) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 195719848296484) (lf 7969876222341210996748) (lf 195719848296484) (lf 195719848296484)) (lf 3506539)) (node (node (lf 26940786663461) (lf 1026930672914726956) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8634112177562782056544) (lf 16040845519) (lf 16040845519)) (node (lf 17114718439) (lf 7969786161343779700768) (lf 17114718439) (lf 17114718439)) (lf 117656804573228))) (node (node (node (lf 42334217805837) (lf 1144037459715145824) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 9371981917422762115126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 114360215797796) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 3691241495) (lf 1008923970718318620) (lf 3691241495) (lf 3691241495)) (node (lf 15235375299) (lf 1053958868151468096) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862815) (lf 7969660049559096819724) (lf 140202833862815) (lf 140202833862815)) (lf 3490121)) (node (node (lf 6510092321) (lf 1117004865827602472) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 9371972920119112007752) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007335) (lf 6272631656766815633428) (lf 15504007335) (lf 15504007335)) (lf 3473785)) (node (node (lf 24741897609229) (lf 1026940568519524396) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 93467883945996) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 7969759141945038684196) (lf 974947) (lf 974947)) (lf 9328656442)))) (node (node (node (node (lf 1204357) (lf 136348502523968) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 918834384642506806) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 111060607123476) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 8191183124523274141738) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 136347495235612) (lf 1695879) (lf 1695879)) (node (lf 8120639543) (lf 1053952271081603130) (lf 8120639543) (lf 8120639543)) (node (lf 119311441764553) (lf 104465416306736) (lf 119311441764553) (lf 119311441764553)) (lf 3375389)) (node (node (lf 1261056277933637652) (lf 117653515894824) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 125908377247941) (lf 1144037459110920256) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179345) (lf 7969714092754625363980) (lf 123710025179345) (lf 123710025179345)) (lf 3424599)) (node (node (lf 12013887651) (lf 1144050653250650152) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 8486511196778003169364) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16711983305) (lf 6125057705276382412822) (lf 16711983305) (lf 16711983305)) (lf 123154631229468))) (node (node (node (lf 4630618117) (lf 963882479503720524) (lf 4630618117) (lf 4630618117)) (node (lf 1466515) (lf 9150485880549023481910) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 114359276273686) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 7674737348549831868472) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 109955995090972) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 1117019159478976570) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275530) (lf 107764890763326) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391789)) (node (node (lf 18143888187405) (lf 1116992771199516712) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 7896161336625625464904) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 56628540153895) (lf 119852807749676) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 129207784521898) (lf 6789167515727921758234) (lf 129207784521898) (lf 129207784521898)) (lf 125353654517800))) (node (node (node (lf 1368199) (lf 1117010364661170262) (lf 1368199) (lf 1368199)) (node (lf 34638441930775) (lf 9150548930943806783542) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 111061412429856) (lf 135804250415255) (lf 135804250415255)) (lf 140204243140798)) (node (node (lf 12013756563) (lf 963880277192015900) (lf 12013756563) (lf 12013756563)) (node (lf 5570601027) (lf 981896874993221696) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701911) (lf 130855172161606) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 14966595743) (lf 136347495432232) (lf 14966595743) (lf 14966595743)) (node (lf 13490512069) (lf 8486484168583169130568) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 6125012668180596998164) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 10920724719606218145828) (lf 954875276826345516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 53331750363153) (lf 9150621013826612281444) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485287) (lf 7969822190140798730272) (lf 140203773485287) (lf 140203773485287)) (lf 139646432804875))) (node (node (node (lf 112709673787525) (lf 1117019159478976523) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642841239) (lf 112155286831162) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 93469628776486) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 118209782145171) (lf 1026943867054456860) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 1008923970718318656) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579599) (lf 6272568601973985820684) (lf 140202699579599) (lf 140202699579599)) (lf 3391821)) (node (node (lf 123156108132496) (lf 1117009263874179112) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314784459) (lf 9150639012831959007304) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 7969741118750436147220) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 1351104630041640972) (lf 1053967664244621356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8265082710607389065360) (lf 108861046964236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 7010591500505180471332) (lf 811059) (lf 811059)) (lf 128652189450298)))) (node (node (node (node (lf 1335431) (lf 139646432968715) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 1008906378532094006) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 130851816718356) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986667575) (lf 7010591507102250238000) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 112155286667292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8120639529) (lf 1144026463994478650) (lf 8120639529) (lf 8120639529)) (node (lf 123709622493385) (lf 114361021104176) (lf 123709622493385) (lf 123709622493385)) (lf 3490077)) (node (node (lf 32437673631771) (lf 126450682658856) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172896167502018) (lf 1144039658134208576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958062288) (lf 7969732107153134878732) (lf 123709958062288) (lf 123709958062288)) (lf 3440987)) (node (node (lf 24741763391523) (lf 954863182198259756) (lf 24741763391523) (lf 24741763391523)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 8781442895090918227990) (lf 61030076604459) (lf 61030076604459)) (lf 136348770959388))) (node (node (node (lf 10000375941) (lf 1117004867103031372) (lf 10000375941) (lf 10000375941)) (node (lf 12416606373) (lf 8633995060882726027318) (lf 12416606373) (lf 12416606373)) (node (lf 65426780905495) (lf 87971265249306) (lf 65426780905495) (lf 65426780905495)) (node (lf 16711884985) (lf 7674755362948341383224) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 109955995140124) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833759) (lf 918844280247222336) (lf 140200551833759) (lf 140200551833759)) (node (lf 12765570287405265141786) (lf 118760007204926) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522861)) (node (node (lf 1279039888305586188) (lf 125351036928040) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489772093574) (lf 8486457146985404858440) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 7231952416195958210572) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 88859811120685952352403462) (lf 128649974513708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 9150593986731289870426) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 8191183115727181119514) (lf 61030076833839) (lf 61030076833839)) (lf 139647037456424))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 9371927874227233570870) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 130852622024736) (lf 135804653068487) (lf 135804653068487)) (lf 1040481)) (node (node (lf 5704491029) (lf 1035937872303685660) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 1053954470104891456) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 122059750096976) (lf 123710025195735) (lf 123710025195735)) (lf 3408193)) (node (node (lf 12819095703) (lf 963880277192015912) (lf 12819095703) (lf 12819095703)) (node (lf 14564270277) (lf 8412724213885960978504) (lf 14564270277) (lf 14564270277)) (node (lf 56631493189671) (lf 7305604288900155785236) (lf 56631493189671) (lf 56631493189671)) (lf 3473779)) (node (node (lf 1400875) (lf 1117004865827602476) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 9372063008604333998182) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452495) (lf 7969885240535582031904) (lf 140203773452495) (lf 140203773452495)) (lf 963870384875814966))) (node (node (node (lf 112159649513604) (lf 1117021359777448042) (lf 112159649513604) (lf 112159649513604)) (node (lf 7010591510958326464662) (lf 125351036977210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 108862791794726) (lf 8120901719) (lf 8120901719)) (lf 3244301)) (node (node (lf 963870385950048390) (lf 1144037459110920220) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 1117010363385823296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918371161194654) (lf 6125012663782550487052) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3539277)) (node (node (lf 2617548835) (lf 1144031961552699432) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 9150548943038434689100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 127008828350631) (lf 6789194534027151147028) (lf 127008828350631) (lf 127008828350631)) (lf 117656804573195)) (node (node (lf 3288719399) (lf 1117021358502264876) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 122055186694156) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 7969849213937586257956) (lf 2023635) (lf 2023635)) (lf 116557292929088)))) (node (node (node (node (lf 1597579) (lf 963880280748900424) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 1116992771199598646) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 91269531746326) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 7969849220534656024624) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 100059853537308) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 1008923970718318650) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843240136) (lf 104465953177656) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309861)) (node (node (lf 86871821664394) (lf 100059450884136) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172895966150788) (lf 1117021358502264896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709555343520) (lf 7453232280287582666764) (lf 123709555343520) (lf 123709555343520)) (lf 3162463)) (node (node (lf 10773348921001831055364) (lf 109955995090988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362968260748) (lf 9150639019429028773972) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630361895557480490) (lf 6272613645666841002010) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618266664))) (node (node (node (lf 13221666949) (lf 1117009263874179083) (lf 13221666949) (lf 13221666949)) (node (lf 12013838485) (lf 8265096208204882935862) (lf 12013838485) (lf 12013838485)) (node (lf 122610110882003) (lf 122056126218266) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523735103) (lf 8781560015069509140550) (lf 8523735103) (lf 8523735103))) (node (node (lf 5570224147) (lf 119852807749660) (lf 5570224147) (lf 5570224147)) (node (lf 139650795946142) (lf 1008916274136809536) (lf 139650795946142) (lf 139650795946142)) (node (lf 122060489244874) (lf 111063828348996) (lf 122060489244874) (lf 122060489244874)) (lf 3359031)) (node (node (lf 6375612447) (lf 112155286831144) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 8043744296414825070664) (lf 48933166964805) (lf 48933166964805)) (node (lf 195719848542276) (lf 7969822179145682452492) (lf 195719848542276) (lf 195719848542276)) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 954873077803057196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 9371981937213971415130) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 6272640670563140157472) (lf 16040943847) (lf 16040943847)) (lf 9328656428))) (node (node (node (lf 1269899) (lf 1035951066443415563) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 8634103147273783115830) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 101166076067876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 794689)) (node (node (lf 116558232961156) (lf 1026937269984591900) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 981901273039798336) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 6272559594774731063308) (lf 123710025162959) (lf 123710025162959)) (lf 3227973)) (node (node (lf 35736342749213) (lf 1035937872303685672) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979623499) (lf 9371954905720602493000) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400242012121219110) (lf 6789122476433113088020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375481)) (node (node (lf 128654538793098) (lf 1008923970718318636) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027432137) (lf 84671790792716) (lf 14027432137) (lf 14027432137)) (node (lf 1958065) (lf 7010510435711887654948) (lf 1958065) (lf 1958065)) (lf 1053942377691824182))) (node (node (node (lf 1302673) (lf 2953117724) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 139646432968762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 122056931524646) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 5972877333) (lf 1117021358502264860) (lf 5972877333) (lf 5972877333)) (node (lf 125907840311491) (lf 1035947767908483136) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 6644097059) (lf 1035951066443415592) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478159274122) (lf 9150621000632472748108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892581) (lf 7969885233938512265236) (lf 1892581) (lf 1892581)) (lf 9060057116)) (node (node (lf 7449468971) (lf 954863182198292534) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 87970862596116) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7453313359374526644262) (lf 1728691) (lf 1728691)) (lf 123151745286155))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702695) (lf 1053942375476838454) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 104463537258516) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 7969786166841337839658) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 123151745089564) (lf 1695883) (lf 1695883)) (node (lf 66524816023607) (lf 1008916274136809530) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 108863060230186) (lf 8120967257) (lf 8120967257)) (lf 3227927)) (node (node (lf 5972959253) (lf 109955994976296) (lf 5972959253) (lf 5972959253)) (node (lf 125908377215173) (lf 1035951066443415616) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 6789122472035066576908) (lf 53332287299617) (lf 53332287299617)) (lf 3539285)) (node (node (lf 11476983971) (lf 1117019159478976552) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 9371909876321398472788) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999689) (lf 6051252714582900473878) (lf 16711999689) (lf 16711999689)) (lf 9328656412))) (node (node (node (lf 1089541) (lf 1117002667811340360) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 118761551593620) (lf 107762206408726) (lf 118761551593620) (lf 118761551593620)) (node (lf 16577781943) (lf 7453367412465659838520) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 1116992771199516700) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1144037459110920250) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 118759604551736) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408169)) (node (node (lf 18143888236565) (lf 981884780365135912) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 8486421118188385828936) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 1368103) (lf 112155286831148) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8634085150467459645526) (lf 7449747535) (lf 7449747535)) (node (lf 130857656139978) (lf 7969714100451206758426) (lf 130857656139978) (lf 130857656139978)) (lf 116557292929064))) (node (node (node (lf 319495) (lf 1035945568885194763) (lf 319495) (lf 319495)) (node (lf 101167016476820) (lf 9371900852629469298742) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610110881943) (lf 104464342564896) (lf 122610110881943) (lf 122610110881943)) (lf 140203773386943)) (node (node (lf 10403111059) (lf 136347495432220) (lf 10403111059) (lf 10403111059)) (node (lf 4362477601) (lf 1144024264971190336) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 114362497499206) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 10805829787) (lf 125351036977192) (lf 10805829787) (lf 10805829787)) (node (lf 1477229061658452038) (lf 9371909869724328706120) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15369789637) (lf 7969885229540465754124) (lf 15369789637) (lf 15369789637)) (lf 3285391)) (node (node (lf 31338833174565) (lf 1035937872303685676) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7010591498306157215776) (lf 16040911055) (lf 16040911055)) (lf 125353386082348))) (node (node (node (lf 80999653353768227677749252) (lf 1117018060974129252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 9150639002936354357302) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 118758262374436) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 5838725143) (lf 1117010363385823260) (lf 5838725143) (lf 5838725143)) (node (lf 8338874188302428700867) (lf 1117009263874179136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 5682272791614206427148) (lf 140202699612375) (lf 140202699612375)) (lf 3162443)) (node (node (lf 10805821584) (lf 1144026463994478632) (lf 10805821584) (lf 10805821584)) (node (lf 129206509478091) (lf 8634112164368642523208) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577847527) (lf 6493992585651732906004) (lf 16577847527) (lf 16577847527)) (lf 3506553)) (node (node (lf 26941055082509) (lf 1117012562409111596) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 96766418878476) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931)) (lf 109960491499578)))) (node (node (node (node (lf 1335429) (lf 136347495432203) (lf 1335429) (lf 1335429)) (node (lf 12819226795) (lf 954863182198341686) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 114359142055956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 7969849217236121141290) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 139646432772124) (lf 1433759) (lf 1433759)) (node (lf 4362543145) (lf 1117002666804314170) (lf 4362543145) (lf 4362543145)) (node (lf 136903762043093) (lf 107763951239216) (lf 136903762043093) (lf 136903762043093)) (lf 3391773)) (node (node (lf 1261056277933719574) (lf 119852807585832) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 117111747289221) (lf 1035953265466703936) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 6789140486433576091660) (lf 123710025179297) (lf 123710025179297)) (lf 3490135)) (node (node (lf 15235113123) (lf 100059450884140) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 8634085149367948017748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040009) (lf 6493992586751244533782) (lf 2040009) (lf 2040009)) (lf 126450682527755))) (node (node (node (lf 2483200005) (lf 1035940073541779532) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 9371846809433940754486) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 118757322850326) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264353848) (lf 7969885253729721565240) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14027202705) (lf 116553870163996) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705591) (lf 1144040757645852730) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275482) (lf 108864402407486) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440941)) (node (node (lf 1279039888305635348) (lf 1144014369366392872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7896134315035445444742) (lf 8043735289215570313288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 7305703363693911605260) (lf 15772475619) (lf 15772475619)) (lf 3539301)) (node (node (lf 56628540203047) (lf 123151745286188) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 9371981935014948159574) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 126452897726504))) (node (node (node (lf 1630343) (lf 1144031962157006934) (lf 1630343) (lf 1630343)) (node (lf 31339772698647) (lf 9371909859828724056118) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 114359947362336) (lf 122609976631495) (lf 122609976631495)) (lf 140203706269886)) (node (node (lf 14161240211) (lf 981894675969933340) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 1008918473160097856) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 114362765934666) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 10671579287) (lf 139646432968744) (lf 10671579287) (lf 10671579287)) (node (lf 119311039013063) (lf 8634058121173113978952) (lf 119311039013063) (lf 119311039013063)) (node (lf 125909249589412) (lf 6272586620770541846548) (lf 125909249589412) (lf 125909249589412)) (lf 3359091)) (node (node (lf 1333096278779019300) (lf 963882476215304236) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12396576851988690042896) (lf 9150639028225121796196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407411994831) (lf 8191183119025716002848) (lf 131407411994831) (lf 131407411994831)) (lf 100064618348598))) (node (node (node (lf 79174300680324) (lf 1117019160754192486) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015642742935) (lf 116553870213178) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 96768163708966) (lf 6510288983) (lf 6510288983)) (lf 3383707)) (node (node (lf 118209782210711) (lf 1035951066443415580) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 1026938369496236096) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 7305586270103599759372) (lf 140202699579551) (lf 140202699579551)) (lf 3440973)) (node (node (lf 123156108132496) (lf 1144030862041055272) (lf 123156108132496) (lf 123156108132496)) (node (lf 129206509461699) (lf 9372062992111659581512) (lf 129206509461699) (lf 129206509461699)) (node (lf 15503777959) (lf 8781397857995132813332) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 1351106279510409228) (lf 1117018059967332396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 111060070252556) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7453313358275015016484) (lf 679987) (lf 679987)) (lf 136348770959418)))) (node (node (node (node (lf 1597575) (lf 139647305891904) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 1026920777310011446) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 84672461881366) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800375) (lf 7305739412282139934768) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 123151745122332) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1008922871206674490) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 118759067680816) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 32437539397651) (lf 128649974349864) (lf 32437539397651) (lf 32437539397651)) (node (lf 7822338331541218279556) (lf 1053968763756265536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958062240) (lf 6789149493632830849036) (lf 123709958062240) (lf 123709958062240)) (lf 3473755)) (node (node (lf 24741763391493) (lf 1116992771199516716) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912724033677) (lf 9371972926716181774420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 7010591492808599076886) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 139647037456412))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 12416606357) (lf 9150503894947532996662) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215151174) (lf 101165404979226) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708208312) (lf 7969876249829001691198) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5570207763) (lf 112155286831132) (lf 5570207763) (lf 5570207763)) (node (lf 105015575691422) (lf 954873077803057216) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066955) (lf 122058542137406) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 2214846491) (lf 136347495383080) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 8634031099575349706824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 7305739392490930634764) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 127005875298467) (lf 136347495432236) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 9150612001129799385178) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291535) (lf 7969849208440028119066) (lf 69826438291535) (lf 69826438291535)) (lf 139646432772107))) (node (node (node (lf 352267) (lf 1144034161180262490) (lf 352267) (lf 352267)) (node (lf 93696104730989123407855654) (lf 8412724203990356328502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 91270471270436) (lf 122609976533143) (lf 122609976533143)) (lf 1040449)) (node (node (lf 10182981046450943836164) (lf 1117002666804314140) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 1117004865827602496) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 122060286967896) (lf 123710025195727) (lf 123710025195727)) (lf 3522881)) (node (node (lf 14966579351) (lf 981894675969933352) (lf 14966579351) (lf 14966579351)) (node (lf 14564335817) (lf 8486511190180933402696) (lf 14564335817) (lf 14564335817)) (node (lf 61029808136231) (lf 7969687075554907602964) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 58827831877675) (lf 1008922871206674476) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448521) (lf 9372063010803357253738) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452463) (lf 7969903254934091546656) (lf 140203773452463) (lf 140203773452463)) (lf 1008906381149601846))) (node (node (node (lf 81605370723245044590002182) (lf 1144050653854679160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 126450682822714) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 111061815083046) (lf 53332287332425) (lf 53332287332425)) (lf 3293453)) (node (node (lf 963870386419851398) (lf 1117018059967332380) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111478853827) (lf 1144031961552699456) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 6272586616372495335436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178833)) (node (node (lf 2885984291) (lf 1026940568519524392) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 9150566957436944203852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805726941351) (lf 7969786154746709934100) (lf 135805726941351) (lf 135805726941351)) (lf 123154362793995)) (node (node (lf 7449485359) (lf 1144050653250650156) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 130851279847436) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 7453250308979743342630) (lf 2023603) (lf 2023603)) (lf 117656804573248)))) (node (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1335443) (lf 1335443)) (node (lf 26941055115281) (lf 1144014369366474806) (lf 26941055115281) (lf 26941055115281)) (node (lf 118761551708356) (lf 93468555034646) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783975) (lf 8781541988576371720240) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 900819985864507420) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629418) (lf 1117010363385823290) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008925627905638600) (lf 107764488110136) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162407)) (node (node (lf 981871590588432522) (lf 100059853537320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167501956) (lf 1144042956669141056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 6789167508031340363788) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 10773348923200854310916) (lf 112155286781996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713499443340) (lf 9372062998708729348180) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411962059) (lf 6789122479731647971354) (lf 131407411962059) (lf 131407411962059)) (lf 9060220968))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 8412670160794827784246) (lf 1515685) (lf 1515685)) (node (lf 119311441748167) (lf 90170691190816) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826438225983) (lf 7969930299621600002122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 123151745286172) (lf 10134659219) (lf 10134659219)) (node (lf 1144019320927797406) (lf 1026930672914726976) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122060489244826) (lf 114362363281476) (lf 122060489244826) (lf 122060489244826)) (lf 3408183)) (node (node (lf 2080595991) (lf 116553870213160) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 8265105225299742343240) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848542244) (lf 7969849200743446724620) (lf 195719848542244) (lf 195719848542244)) (lf 3391851)) (node (node (lf 1035927981061849222) (lf 963880277192015916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 9150639022727563657306) (lf 16040714443) (lf 16040714443)) (node (lf 17114718443) (lf 6789149504627947126816) (lf 17114718443) (lf 17114718443)) (lf 109960223064108))) (node (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 107763145932836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 1237015) (lf 1035944469373550620) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1008922871206674496) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 6789068428839538032652) (lf 140202833862871) (lf 140202833862871)) (lf 3227975)) (node (node (lf 4362346525) (lf 1117002666804314152) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400238163494748198) (lf 7010483405318030360596) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408249)) (node (node (lf 128654337392778) (lf 1026938369496236076) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724066449) (lf 87970325725196) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040730801) (lf 6789167521225479897124) (lf 16040730801) (lf 16040730801)) (lf 1116992772206690358))) (node (node (node (lf 1433745) (lf 100059182333980) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 918844280247222330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 130853024677926) (lf 5973385289) (lf 5973385289)) (lf 3260687)) (node (node (lf 3825475607) (lf 1144050653250650140) (lf 3825475607) (lf 3825475607)) (node (lf 125908377182403) (lf 1053962166686400576) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7969687071156861091852) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 11208532131) (lf 1117015860944044072) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 16711999717) (lf 5903651740395191353366) (lf 16711999717) (lf 16711999717)) (lf 100064886702108)) (node (node (lf 4228243495) (lf 963870381587251254) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 90169885884436) (lf 14295916691) (lf 14295916691)) (node (lf 135255098540210) (lf 7969822193439333613606) (lf 135255098540210) (lf 135255098540210)) (lf 123154631229504))))) (node (node (node (node (node (lf 1106053) (lf 126450682822667) (lf 1106053) (lf 1106053)) (node (lf 12819243183) (lf 1116992771199549494) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 107762072190996) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7305739408983605051434) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 125351036780572) (lf 1302663) (lf 1302663)) (node (lf 3825655849) (lf 1026930672914726970) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 118758665027626) (lf 8120901705) (lf 8120901705)) (lf 3490073)) (node (node (lf 5973155861) (lf 112155286667304) (lf 5973155861) (lf 5973155861)) (node (lf 117111478853765) (lf 1053965465221333056) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510288929) (lf 7010483400919983849484) (lf 6510288929) (lf 6510288929)) (lf 3359063)) (node (node (lf 12013854883) (lf 1144040757645852712) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 9150566961834990714964) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040037) (lf 6789122477532624715798) (lf 2040037) (lf 2040037)) (lf 117656804573212))) (node (node (node (lf 1409392645) (lf 1117002668079775816) (lf 1409392645) (lf 1409392645)) (node (lf 1499315) (lf 8486403093894271664182) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7674728341350577111096) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940557) (lf 1144014369366392860) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 1117018059967332410) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 122058139484216) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 18143888236557) (lf 1026920777309929512) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 8633995070778330677320) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 7969759128750899150860) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 56627600613411) (lf 116553870213164) (lf 56627600613411) (lf 56627600613411)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (node (lf 130857656139946) (lf 8781370839695903424538) (lf 130857656139946) (lf 130857656139946)) (lf 117656804573224))) (node (node (node (lf 581639) (lf 1117010364392734806) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 107762877497376) (lf 135804250415303) (lf 135804250415303)) (lf 140204243271902)) (node (node (lf 12013723795) (lf 139646432968732) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238511067168) (lf 954875276826345536) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690034775) (lf 118760544075846) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 10805829783) (lf 126450682822696) (lf 10805829783) (lf 10805829783)) (node (lf 1477229061658452036) (lf 8265123239698251857992) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15369789605) (lf 5682272796012252938260) (lf 15369789605) (lf 15369789605)) (lf 3309935)) (node (node (lf 31339370061863) (lf 1117002666804314156) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412361) (lf 9150639026026098540640) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 7305739403486046912544) (lf 17114718415) (lf 17114718415)) (lf 126450682658827))) (node (node (node (lf 81000833945388945089052676) (lf 1053968763756265483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 9372062982216054931510) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 122056797306916) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 5838921751) (lf 1008926169741606940) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 1144030862041055296) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 5903633720499123699724) (lf 140202699612367) (lf 140202699612367)) (lf 3195211)) (node (node (lf 123156108132496) (lf 1008922871206674472) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410282221763) (lf 9150620998433449492552) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911047) (lf 7969732111551181389844) (lf 16040911047) (lf 16040911047)) (lf 3187075)) (node (node (lf 1351106279510458404) (lf 1144034160575987756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399313) (lf 101164465455116) (lf 14027399313) (lf 14027399313)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899)) (lf 117656804573242)))) (node (node (node (node (lf 1597573) (lf 136348770959424) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 963870381587300406) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 118757188632596) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 8781541985277836836906) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 4295327772) (lf 1695903) (lf 1695903)) (node (lf 66524816023593) (lf 1144024264971190330) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509769) (lf 108863462883376) (lf 123709622509769) (lf 123709622509769)) (lf 3440925)) (node (node (lf 1261056277933719572) (lf 123151745122344) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 125907840311429) (lf 1053967664244621376) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025113761) (lf 7010501415318493364236) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 100059853537324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 136354878750920) (lf 6789140491931134230550) (lf 136354878750920) (lf 136354878750920)) (lf 136348502523932))) (node (node (node (lf 4630683653) (lf 1035940071326973963) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 7822338321638029361206) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 122055857782806) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130777) (lf 8191246182614638837816) (lf 16712130777) (lf 16712130777))) (node (node (lf 936845490254913676) (lf 136347495383068) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 96114251527134608588390430) (lf 1117021358502264890) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224209946) (lf 111063425695806) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457325)) (node (node (lf 1279039888305635340) (lf 4295442472) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 7969786150348663422988) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 88858040197222780681601030) (lf 125351036977196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 9150639020528540401750) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 6789194537325686030362) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523944))) (node (node (node (lf 1138699) (lf 1035947767908483083) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 8634058111277509328950) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 118757993938976) (lf 122609976631447) (lf 122609976631447)) (lf 1148553160883421374)) (node (node (lf 7748434236364146507923) (lf 1008916274136809500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 1026932871938015296) (lf 5570617411) (lf 5570617411)) (node (lf 105784551419033653416149022) (lf 118760812511306) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 12819095707) (lf 918844280247222312) (lf 12819095707) (lf 12819095707)) (node (lf 14027399367) (lf 9150566955237920948296) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 6789095454835348815892) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 1333096279248805926) (lf 981896874993221676) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12396644407632502292496) (lf 9372063007504822370404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485263) (lf 7969849211738563002400) (lf 140203773485263) (lf 140203773485263)) (lf 100064886784054))) (node (node (node (lf 918813498284261508) (lf 1144040758250029158) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322647) (lf 117653516058682) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 101166210285606) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 1053965465221333020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530236715013) (lf 1035945568885194816) (lf 55530236715013) (lf 55530236715013)) (node (lf 9371954918371161194702) (lf 5903651734897633214476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3457357)) (node (node (lf 15033704592) (lf 1008923970718318632) (lf 15033704592) (lf 15033704592)) (node (lf 129207314800843) (lf 9150539935839179931724) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143526599) (lf 6494019607249497178132) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 1433647) (lf 1053968763756265516) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 114358605185036) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 8781478931584518651940) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109960223064128)))) (node (node (node (node (lf 1204363) (lf 954873081225707592) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 1035927976698970166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 87970996813846) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 7453313364872084783152) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 136347495268380) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 1117009263874179130) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 122057602613296) (lf 136903762026697) (lf 136903762026697)) (lf 3178789)) (node (node (lf 50031738724379) (lf 136347495268392) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 1117019159478976576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709957996704) (lf 7231871351402665394188) (lf 123709957996704) (lf 123709957996704)) (lf 3490139)) (node (node (lf 55528357437477) (lf 1144014369366392876) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260804) (lf 9150621005030519259220) (lf 114362968260804) (lf 114362968260804)) (node (lf 1630363545429098538) (lf 6051252716781923729434) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 139646432673803))) (node (node (node (lf 13221601413) (lf 1035944469373550603) (lf 13221601413) (lf 13221601413)) (node (lf 1466533) (lf 9371864823832450269238) (lf 1466533) (lf 1466533)) (node (lf 103367511432038939215151126) (lf 108861986488346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7969903274725300846660) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 116553870213148) (lf 1812127763) (lf 1812127763)) (node (lf 139650796011694) (lf 963880277192015936) (lf 139650796011694) (lf 139650796011694)) (node (lf 122610245066907) (lf 130854635290686) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 2214846487) (lf 139646432919592) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 7453313345080875483148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506535)) (node (node (lf 127005875364007) (lf 139646432968748) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 9371972930014716657754) (lf 16040730831) (lf 16040730831)) (node (lf 13503516619794991923246) (lf 6789140497428692369440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060220972))) (node (node (node (lf 614411) (lf 1026943869403299936) (lf 614411) (lf 614411)) (node (lf 93696104730989123407855638) (lf 9150593966940080570422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 93469494558756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 991329)) (node (node (lf 14295408787) (lf 1117004865827602460) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 1144026463994478656) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 130856380121176) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 14966841503) (lf 1008916274136809512) (lf 14966841503) (lf 14966841503)) (node (lf 972891882211819716) (lf 8634085142770878251080) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 65427854647335) (lf 6051252713483388846100) (lf 65427854647335) (lf 65427854647335)) (lf 3539315)) (node (node (lf 95668988559498) (lf 1117009263874179116) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206735) (lf 81373255860236) (lf 15101206735) (lf 15101206735)) (node (lf 9372022478413690945710) (lf 7969930276531855818784) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1035927978913873974))) (node (node (node (lf 1187979) (lf 1144050653250650123) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 128649974513722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 114360350015526) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 2214780949) (lf 1144039658134208540) (lf 2214780949) (lf 2214780949)) (node (lf 125907571876035) (lf 1008926169741606976) (lf 125907571876035) (lf 125907571876035)) (node (lf 9371954918370892693662) (lf 6789095450437302304780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211601)) (node (node (lf 2886000675) (lf 1117012562409111592) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 9150593979034708475980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135805189808295) (lf 7969822183543728963604) (lf 135805189808295) (lf 135805189808295)) (lf 126452897726475)) (node (node (lf 3154468903) (lf 100059853570102) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 82473304375316) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 7453277330577507614758) (lf 1859795) (lf 1859795)) (lf 119856096297024)))) (node (node (node (node (lf 1597587) (lf 1026930675532202056) (lf 1597587) (lf 1597587)) (node (lf 11215841098488869093392) (lf 7527172402059630149686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708308) (lf 96767089967126) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783959) (lf 8781623053369664536624) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 954863182198259740) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629402) (lf 1144031961552699450) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570708) (lf 108863999754296) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211559)) (node (node (lf 119857371897994) (lf 900819985864507432) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 1144050653250650176) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 7010528436916257636364) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 15369281699) (lf 136347495383084) (lf 15369281699) (lf 15369281699)) (node (lf 114362968211596) (lf 8265123247394833252438) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411962027) (lf 7010483408616565243930) (lf 131407411962027) (lf 131407411962027)) (lf 4295294987))) (node (node (node (lf 882795696851353733) (lf 1144030862645379156) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1515669) (lf 8486457137089800208438) (lf 1515669) (lf 1515669)) (node (lf 119311441748119) (lf 91270202834976) (lf 119311441748119) (lf 119311441748119)) (lf 14093884494345342271550)) (node (node (lf 10403094675) (lf 125351036977180) (lf 10403094675) (lf 10403094675)) (node (lf 35738356228145) (lf 1035937872303685696) (lf 35738356228145) (lf 35738356228145)) (node (lf 122060489179290) (lf 118760409858116) (lf 122060489179290) (lf 122060489179290)) (lf 3424567)) (node (node (lf 4228112411) (lf 117653516058664) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 8412679177889687191624) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603336999258325028) (lf 7305793435686459179020) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 1035927981531652230) (lf 981894675969933356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 9372063002007264231514) (lf 14966972615) (lf 14966972615)) (node (lf 16040943823) (lf 7969741125347505913888) (lf 16040943823) (lf 16040943823)) (lf 109960491499564))) (node (node (node (lf 1663115) (lf 1117015860944044043) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 9371972910223507357750) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 108862657576996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 3691175955) (lf 1117009263874179100) (lf 3691175955) (lf 3691175955)) (node (lf 15235342531) (lf 1026937269984591936) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 7010429357724455305228) (lf 123710025162911) (lf 123710025162911)) (lf 3342663)) (node (node (lf 6509830173) (lf 1144024264971190312) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911075) (lf 7305631310497920057364) (lf 16040911075) (lf 16040911075)) (lf 3424633)) (node (node (lf 26941055131685) (lf 1053959967663112236) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 90169349013516) (lf 15101206733) (lf 15101206733)) (node (lf 1712305) (lf 7010528450110397169700) (lf 1712305) (lf 1712305)) (lf 1116992772475125814))) (node (node (node (lf 1695889) (lf 4295295004) (lf 1695889) (lf 1695889)) (node (lf 1515577) (lf 954873077803057210) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 96768432144426) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 5972959255) (lf 100059182366760) (lf 5972959255) (lf 5972959255)) (node (lf 117111747322053) (lf 1117012562409111616) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 8191048000041778364428) (lf 6510338129) (lf 6510338129)) (lf 3424597)) (node (node (lf 11476967587) (lf 1144037459110920232) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 9372062994310682837068) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023753) (lf 6051225692985136201750) (lf 15504023753) (lf 15504023753)) (lf 9328607260)) (node (node (lf 7449468967) (lf 1008906378532044854) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 91269397528596) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 6789194546121779052586) (lf 2023543) (lf 2023543)) (lf 125353386082368))))) (node (node (node (node (node (lf 1138821) (lf 128652189450304) (lf 1138821) (lf 1138821)) (node (lf 16040468655) (lf 900819985864589366) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 108861583835156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 7453313361573549899818) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 128649974317084) (lf 1433735) (lf 1433735)) (node (lf 66524279136297) (lf 1035937872303685690) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509781) (lf 101166881374256) (lf 123709622509781) (lf 123709622509781)) (lf 3522841)) (node (node (lf 5973155873) (lf 116553870049320) (lf 5973155873) (lf 5973155873)) (node (lf 125907571875973) (lf 1117015860944044096) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510223393) (lf 7305631306099873546252) (lf 6510223393) (lf 6510223393)) (lf 3408215)) (node (node (lf 15235080355) (lf 1117021358502264872) (lf 15235080355) (lf 15235080355)) (node (lf 12248998395249496195084) (lf 8412724220483030745172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1876169) (lf 7010483406417541988374) (lf 1876169) (lf 1876169)) (lf 123154362794012))) (node (node (node (lf 2483134469) (lf 1144024265575612488) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 8633977046484216512566) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 111060741341206) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372063017957162926262) (lf 7453376419664914595896) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11879587985) (lf 4295442460) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956091) (lf 1144039658134208570) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 130854232637496) (lf 52232909840411) (lf 52232909840411)) (lf 3522857)) (node (node (lf 15944730714125) (lf 1035927976698888232) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 9150503904843137646664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 6789194529629104635916) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 56628003282983) (lf 117653516058668) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989323) (lf 9150611998930776129622) (lf 6375989323) (lf 6375989323)) (node (lf 130857655943338) (lf 6789140494130157486106) (lf 130857655943338) (lf 130857655943338)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 1117010363385823243) (lf 1237127) (lf 1237127)) (node (lf 34638441930791) (lf 8634040096878999814198) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 108862389141536) (lf 119311441649815) (lf 119311441649815)) (lf 140204243271870)) (node (node (lf 14161207443) (lf 954873077803057180) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 963882476215304256) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 122059079008326) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 12819112095) (lf 128649974513704) (lf 12819112095) (lf 12819112095)) (node (lf 114912455614661) (lf 8412697192288196706376) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 6051225691885624573972) (lf 125909316706469) (lf 125909316706469)) (lf 3342703)) (node (node (lf 31339370061861) (lf 1144024264971190316) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750395977) (lf 9372063005305799114848) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 7453313356075991760928) (lf 17114718383) (lf 17114718383)) (lf 136348770959404))) (node (node (node (lf 81000834017446539126980612) (lf 1117019160485757030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 109955995140154) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 130852890460196) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 1117012562409111580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 981902372551442496) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 6051207673089068548108) (lf 140202699612319) (lf 140202699612319)) (lf 3375437)) (node (node (lf 15033704606) (lf 1026937269984591912) (lf 15033704606) (lf 15033704606)) (node (lf 129206375243971) (lf 9371981927318366765128) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911015) (lf 6494001592850987663380) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 1351106279510458380) (lf 1117015860944044076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206673) (lf 107761535320076) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 7969786163542802956324) (lf 811091) (lf 811091)) (lf 126450682773515)))) (node (node (node (node (lf 1204359) (lf 139647037456448) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 981884780365217846) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 122055723565076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 7969903260431649685546) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 109955994976284) (lf 1695919) (lf 1695919)) (node (lf 8120705081) (lf 1117004865827602490) (lf 8120705081) (lf 8120705081)) (node (lf 136904298930391) (lf 111062486171696) (lf 136904298930391) (lf 136904298930391)) (lf 3473693)) (node (node (lf 1269787) (lf 125351036813352) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1117018059967332416) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 7305649320498383061004) (lf 123709622460577) (lf 123709622460577)) (lf 3391835)) (node (node (lf 1351717) (lf 900819985864507436) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 9371954912317672259668) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 7010501420816051503126) (lf 1925227) (lf 1925227)) (lf 136347495137291))) (node (node (node (lf 4630814725) (lf 1117004865827602439) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 8412634131997808754742) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 130851950936086) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 8781541992974418231352) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 139646432919580) (lf 1543675923) (lf 1543675923)) (node (lf 140200551833775) (lf 1144050653250650170) (lf 140200551833775) (lf 140200551833775)) (node (lf 1558295504352788506) (lf 114361960628286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506477)) (node (node (lf 1279038238836817932) (lf 109955995090984) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466154191170060422) (lf 8412670170690432434248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 7010591487311040937996) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 88859811084653856798556166) (lf 126450682822700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 9372062999808240975958) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833871) (lf 7969822186842263846938) (lf 61030076833871) (lf 61030076833871)) (lf 136348770959400))) (node (node (node (lf 106507) (lf 1117012562409111563) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 122056528871456) (lf 118211661586583) (lf 118211661586583)) (lf 1040505)) (node (node (lf 1220629) (lf 1026930672914726940) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 1035940071326974016) (lf 6644359235) (lf 6644359235)) (node (lf 105785658228184424395685918) (lf 118761215164496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3350935)) (node (node (lf 14966579355) (lf 954873077803057192) (lf 14966579355) (lf 14966579355)) (node (lf 14564270279) (lf 9371927884122838220872) (lf 14564270279) (lf 14564270279)) (node (lf 61029808365607) (lf 7010456383720266088468) (lf 61029808365607) (lf 61029808365607)) (lf 3424627)) (node (node (lf 1333096279248805924) (lf 1026932871938015276) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 123709085573325) (lf 9150639029324633423974) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 7969876233336327274528) (lf 140203773485231) (lf 140203773485231)) (lf 900819990092513334))) (node (node (node (lf 112159850864778) (lf 1144040757645852683) (lf 112159850864778) (lf 112159850864778)) (node (lf 135801968320663) (lf 123151745286202) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 107763280150566) (lf 5973401673) (lf 5973401673)) (lf 3195149)) (node (node (lf 963857191810515078) (lf 1117015860944044060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 1053959967663112256) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 6051225687487578062860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490125)) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 8265105227498765598796) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526567) (lf 7231889370199221420052) (lf 131407143526567) (lf 131407143526567)) (lf 9060024331)) (node (node (lf 3288719403) (lf 1117019159478976556) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 118756651761676) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7231979450987862016036) (lf 2023651) (lf 2023651)) (lf 112159514787904)))) (node (node (node (node (lf 1335435) (lf 963880280480464968) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1053942375476887606) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 90170020102166) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 8781478938181588418608) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 100059450884124) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 1144030862041055290) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 130853695766576) (lf 136904298930377) (lf 136904298930377)) (lf 3195173)) (node (node (lf 50031738707987) (lf 139646432804904) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670170696942895236) (lf 1144040757645852736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976446263456) (lf 7305658327697637818380) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 4295442476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936861435992506508) (lf 9371981933915436531796) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545428901930) (lf 6125039693076896153626) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9328492584))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 1466517) (lf 7896161326730020814902) (lf 1466517) (lf 1466517)) (node (lf 103367511432038939215052822) (lf 118757591285786) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800639) (lf 7969930296323065118788) (lf 8523800639) (lf 8523800639))) (node (node (lf 3422740499) (lf 117653516058652) (lf 3422740499) (lf 3422740499)) (node (lf 139650796011678) (lf 981894675969933376) (lf 139650796011678) (lf 139650796011678)) (node (lf 122610245001371) (lf 108864805060676) (lf 122610245001371) (lf 122610245001371)) (lf 3326257)) (node (node (lf 4228128799) (lf 109955995140136) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 9371900862525073948744) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069)) (lf 3539303)) (node (node (lf 819750800901554310) (lf 918844280247222316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 9150621008329054142554) (lf 13893198023) (lf 13893198023)) (node (lf 13503584176538181550126) (lf 7969732118148251156512) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 4295327755))) (node (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 93696104703966975552176150) (lf 9371954895824997842998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 96768029491236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 991297)) (node (node (lf 14295408773) (lf 963886874261880860) (lf 14295408773) (lf 14295408773)) (node (lf 15235326147) (lf 963886874261880896) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 6051198665889813790732) (lf 123710025195679) (lf 123710025195679)) (lf 3178821)) (node (node (lf 1318945) (lf 1026930672914726952) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219142) (lf 6272613642368306118676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3252619)) (node (node (lf 1053937981793255562) (lf 981902372551442476) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085556937) (lf 82472767504396) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958097) (lf 6789149506826970382372) (lf 1958097) (lf 1958097)) (lf 1053942377423388726))) (node (node (node (lf 1187975) (lf 1144050654123114616) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 136347495432250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 118758396592166) (lf 6510288981) (lf 6510288981)) (lf 3211535)) (node (node (lf 3825393685) (lf 1117019159478976540) (lf 3825393685) (lf 3825393685)) (node (lf 117111747289283) (lf 1026940568519524416) (lf 117111747289283) (lf 117111747289283)) (node (lf 9371950412022486253726) (lf 7010456379322219577356) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342673)) (node (node (lf 3422871587) (lf 1144034160575987752) (lf 3422871587) (lf 3422871587)) (node (lf 8634058123378647646346) (lf 9150611993433217990732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870067985174806694) (lf 7969849205141493235732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060024348)) (node (node (lf 4228243499) (lf 900819985864540214) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 84672327663636) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7010591501604692099110) (lf 1859763) (lf 1859763)) (lf 123154362794048)))) (node (node (node (node (lf 1597603) (lf 1035937874518523976) (lf 1597603) (lf 1597603)) (node (lf 11879694480) (lf 8043681236124437119030) (lf 11879694480) (lf 11879694480)) (node (lf 972894631594852500) (lf 101165136543766) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 7231979461982978293816) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 1008906378532012060) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814563866) (lf 1117012562409111610) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117012018962530504) (lf 111063023042616) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227943)) (node (node (lf 119857170497674) (lf 954863182198259752) (lf 119857170497674) (lf 119857170497674)) (node (lf 47833655337027) (lf 8265060189303468556360) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181475939) (lf 7231889365801174908940) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 15369281669) (lf 139646432919596) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 9150566962934502342742) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 7305631313796454940698) (lf 131407411765419) (lf 131407411765419)) (lf 9328656424))) (node (node (node (lf 1105927) (lf 1008923973335646294) (lf 1105927) (lf 1105927)) (node (lf 12416491669) (lf 8634031089679745056822) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 96767761055776) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388959)) (node (node (lf 12013707411) (lf 126450682822684) (lf 12013707411) (lf 12013707411)) (node (lf 35738356228129) (lf 1053952271081603136) (lf 35738356228129) (lf 35738356228129)) (node (lf 120410617757850) (lf 122058944790596) (lf 120410617757850) (lf 120410617757850)) (lf 3522871)) (node (node (lf 4228112407) (lf 119852807749672) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095364) (lf 8634040106774604464200) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1603336999258325028) (lf 7453367388276404027404) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 8486322024707295297670) (lf 1008916274136809516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 7969759139746015428640) (lf 16040943791) (lf 16040943791)) (lf 116557292929068))) (node (node (node (lf 1155085) (lf 1117015862219309152) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 8634112154473037873206) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 111061680865316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 5838659603) (lf 1144030862041055260) (lf 5838659603) (lf 5838659603)) (node (lf 14161633475) (lf 1035944469373550656) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (lf 3457353)) (node (node (lf 53330676293661) (lf 1053954470104891432) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 9150611991234194735176) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007367) (lf 7969714097152671875092) (lf 15504007367) (lf 15504007367)) (lf 3449251)) (node (node (lf 26941055131661) (lf 1117010363385823276) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 91268860657676) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973613744) (lf 7453250307880231714852) (lf 15973613744) (lf 15973613744)) (lf 1144014369970962486))) (node (node (node (lf 1302667) (lf 109955994943516) (lf 1302667) (lf 1302667)) (node (lf 35737953558569) (lf 963880277192015930) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769417) (lf 101166478721066) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 5973155863) (lf 3892674600) (lf 5973155863) (lf 5973155863)) (node (lf 125907840344261) (lf 1144034160575987776) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 6051252709085342334988) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 12013838499) (lf 1117018059967332392) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 8265105231896812109908) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040039) (lf 6789095455934860443670) (lf 2040039) (lf 2040039)) (lf 9060220956)) (node (node (lf 7449600047) (lf 1026920777309962294) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 96766955749396) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 7010555475006696325162) (lf 8523817079) (lf 8523817079)) (lf 125351036977163))))))
set_option maxRecDepth 524288 in
private def p29682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e3ab831684db09b413485fa9cb7084c72d4f198a4a16a278bc63105293c561d8832a9e2715941994f118142058a787c5bb0a693c2600f83149d8f05fc0d04ec58d9617b248cc919056539a61df82d10659246610986448edb19d478447698c3a19123b3c549062d1d9633485ec8ebf02941c9806c8eaf0b5c16a85fa8eab0acc15a82130ea7187426d864484f309e4077474f80663c2a13cc62504e509c613885f304f11d260278ec48e8f010c48c473f812a3b1a398c04b1cd1115e22b84588cfb07ec33e41ad808606b2033c04f00cd018e027806286bb01541ae4327808a0c9a0d8c043036106be02181ae86b701541ad4065809e0192392c75f0e9d1c7e3af87308e131d7c38446bd8ebe1af2374c75f0e491b8e3b486e88d531da4354468b8ed21a2a32fc7570cbd19d63b286748cb71d9432d46d58eca1b8a369c6d50da51b2e36a86ca8d631b5435846a78daa1a9a349c6d50d251a1e36a86868e2b1c7c38a470b8e3e1c2a380c71f0e011bbe38f86ee8dc31c7c37046918e3e1a4239cc7490e7d1cce3a487328ddb1d2437646df8e921b7a393c7490e4d19863b686608e5b1db439c471d8eda1cb2367c6cf0e8d1c6e367871c8def1b3c37b46998e361a6232ec7670cb91a5e3b386968bdb1d542f647518ea617b23a5c7510bd919863a585ec80071984001465f8cbe000a32ec65d0005196e32d80029d47185c7514e7b80b639ea73ec05b1cf939be02d8e6e86e301741b8407180ae01c20dbc049036d0dce02e837286ef01741bb41bf809206fa0ddc049037506e602481b8837b01240de41d580b607520ebc05b03ad076602d81d89c93016c72441db80b6076a196c04b065903b602380ec81e7011c079406d80ae01b2037c05700dd03c602380f081df011c077411b80b2046a08cc0590231047e02c811e865f012c197433180960cc2195c04b0655398e16c8e629c7f012471f4eb7828a011c75b4f0d8a620082356c7490d593c2e050806b80ae01aa784c6f307993c1e28781668667012c1994f05829213da781c3fd097d3c062dd864a9dff07146474efd8be2192277dc3d907293be6027809703c6009c0314ef7803a0c6277ac17b04223ba60248ee89de705140484ef182f60682725c05b1c953bbe1d985de8cf7194446240738cf601ca776c0ab07660242762cec500cd225e44b82a9114d3bae285845a9dd3159c0dc4ee78e9a1cba372c7670dc90dd602e837486f301741bc4ee58092080c048467d827a014433e4745876613da33ec0b5049e039a2dbc0730cfa1c6c3a285b68cff19fc0394eb38832128a33ac67500e5246675981ae8e9b1da43a685ec8e870a9c48c46cd8e861b3275dc00300e63aec32e4ee3808e054c22180ee8db31d5c36c4ee181761a7a36ec6cf0db93b1676280728cef19dc0394edf8146087a76ec3f1098a12aa76dc20505713b660a6827a8d871da43614ec980ae028c76446a58e921a92387c7690e1d3b5e3298bd28ebb1d7c3ae4ed58cfa01ca37dc7690df53b4e1ee85de9da3195c5e94ecf81423afa75ac9e30996277a757c07900fe3aba34fc04702a23ad2341c7570d3d039e02080730d06039a360c76d0d813b36054850f02d53b0658c864f163519be3378ec104393b2e3b3866e8d671acc10e4eb18bda3ac43904ec9806601aa763c133024a01cc0328ec58cea1d9433646658dba01cc332867e8cf319e403946db8eae1b6a761c3b909ed3b063b386b48d071a0c3ab86789d7f015c7574ebd841e09da34dc7650d353aee3b38676823b016408e4eb980f2087a75bc0bb01d93ac63b6874a9cc3016c75846a180ba3982331c6630d411cee3b4873a9d6b09740764eb38d4201cc331867c9d63082c0ec412180b2030c09046b380e61acc3b286749d5f00c40354ead8092083c0bd81b89d5701640904ea9877a13da15bc3bd0a210ad615b808b05693a9e04682b89d4b170432346bf85fa106a334c6690d7d3a8e24586329d4306140c385fa9d3f04540954e9d8c1a0c942194e9b82fe008235cc76d0d713a661f7840c9d2f039412a474f8e9e17b274ac68d0dfb1d7c37e470d8e1a1db434446858c26191a333c6670d0919ae335870d09513a4e255829d1d231c5438f86c89d1f102c2548e8d8df23a2e3b6870c9d13029c10f4e8787ce1462742c4ab0bda1c443af874e9d0710cc37c87058eda1c12740c5fb1cff006c00e85349cfb082c0ea4e7b8412075a73cc30907291b5e17880030dae1d9432d4e7786d20e5273ac4651ce70fb42054e71801200741894e6f82fa0752728c2d91ca139b602e83b705b20de2735c3bd02a6114c277416580fa02340b24e69865a399e2af85690bf539960418089004105fe0bf81810bf5115e310845700960edc1964e6380960edc1954e6187720de272fc631094539760a281629cb70f040484e598182101a72bc5ef0bea116272ac14909dd1c663b2871882db02ec06c416782da01e40b34e538c2618ca728c05d076e0dc222ec45d0be2115a727c45908ae18841a344f180ba0b4c72743478762012c1a382d1065913b6278808d09d9393e1c683af06e139360cf819d0041392e10681d89c93060c0ea4e4786b2165a391c7690e4539161ac84ae8ed71db43b5411b8196046a721c3f907f60082720c223054a0a6a71fc183041206fa71ec1a904fe072219fc325067d) (ReplayFast.packedGroup 6 0x121c7fa8fe31ff2144475b826907ea115420d83470ada17ea813c7390e2540967b68398a04703bc13d5021809206e400b80909d0b088c08a8e84a03f12ac386c70d025940160309004a03b170480dc61b0c8940661fa90178c4a17ea80ac4950d7d404e17590118a3e14e2807c3fd09723e0c22f500d85d214e2805c3f70a1a143c25d8f591efd40260a38faca00f1bbc3944f818c4a1152183c51f1f02164a17ac2f5060e0082802c1311d2a103a77bc0091ded400e0ca821903d53c8601a80709bb3017402d8f20849309246ec4feb81a23faa752c61b1d4940060ca85409fff017402c84bc9ffb0b2c75d4ffb891e3f727fcc3f509b6187422c4d4d99ea07846d347518ea2338e380840a99bb1c043a84cdb9ab235340928cda99b3336466e829719c53fde248841a9feb121c4164cd79aaa049466b4ce380ae01646718cdc9fe7070463e4d2983c207746944de59a1a077c6f24d5780ba015c1ee83989a97065469d4d0180ba016426a84bc99b3016c6a58cd9024a049c6ab4cd99a96015c02d8cd9024634027f8c51f03a616527f7c35909513fb6245882c99e3017402c8cf09d2f184474b4feb87da11a42064f37802a001c06c4ddf86b2377a6a2c51f03a60d642cc4cf187ee12fa671ccf1049e35146bd812919c5365e03f8f369a9315742fd4cf180ae01646cb8d49025233c27f4c1d305421654363c7390d8d3f9e39385389b3306547cd4d4b80ae016c02c8cf31b3204a46a54d5b8e72165269dc51f0a75130602e805907fa138c2604cf780ba016c7964cdd80ae016466e8cf69a0b35dc0938d3a99bb33746ad81271a093f9636186ba99ef33dc6ce4fe389b6144a3c4c6550f111fee32a87fa9fc3017402c8f029fbf203432c885e9fbb185c3194d4f8b76177a67bcd4f025233da66ec123024a3372684c1271a1136be6ba8daf024e34e27edc209030606e27ecc2031fa53f5e2f085e708653f560c4818b0bf53f4e0bd81b89fa3142c27a465b808605c432d4f3985a23ce21d4c3a90596154c1934fcf9f260de27e6c055074e19d27e5c09701362f6a7e4c0a71f8f051c0484fc5877e0cc27e1c2011cdd3f060a38fae9f7f00747d38e4301b111461ff845105ba17ea7dbc0471f6d3ef628f853e9f7700ec78d4fb98dfa1cf252cc51d0a4229627dbc04b08b93ed61df86449ad707c40f98d6a9f6710fc16e86450ada0cb27d8c6171f6100a60ef80289f63123c26d84589f5f08141594fad80b6082c0484fab985e16446134fa9807600827d3c52d1f4b188c2fd466f83c619bc0334fa3887e3e861de83309f070edc7c14f9f829a082c1594f9d8c320a4c3194df7835209fc6fb4f9b8a3a14ea7ccc3ed08c610327cbc71d0e413e56391853a9f270ff425d4f91817a04627c7ce95025d3e3617e84229f170b942054f8987ee1afa7c3c3f708353e162498f7e9f070b641964f818a720c6e374873c86230c44006831a90df0294036404d809a21ba7bfc3f708393dee1b48f5a99fb1bec39185390bce102a432c3f7084121661848420909b189422f48438c4a09d241ac3e30a3120b61fa841c9043089412148058612152a3f3c6fd0d891e2e29285a28eeb1c4437e840c8dd7082c15c44b18a52149c010438987ee12e2026c04d07121c4a026c05100aa01341f584b1095e2132258c86510b212c402685f10c8a16ec2e285c70c921dd4028804f08060ff4202833310861bac25e837307ba14540a38f7119fa33e421780ef19c51bae20285f10c92053408c404d809a1e2a1c3c3e70a290136402883510ca21642588775009a01540278f7b109a12ec3f383c307aa0f9c1f183dd104220b417383870dd61bf473a88430c3a1924322814d10d3171c04847e790ca2164258851502ae1f9c43486488fcf0a8c028804f00a604b434487e70d820a7a402c86510b212c47bf8511092620127bfc86510b212c443486450b8a171c3248775009a0f9c048814d09763dec4264f7d814e058a434c613100b21a432b88048963014402a84c309aa136c426884307e212c2378c6f10d6207a27bdc86510b2014402a8f73095a12bc41a84c307d60fc4421861d090e1154288834708353de636086889eef1bb4389475d8eba1cf27bac15f02591f161d983e701210e261c487c48b2f147c2cc438980a6013c35681e7042e1ce437680550b2e0f0c1c4882d07ba2164432c6591009165e02a80530bbe16ac2cb88650b7621be437865310093dce1f784ae9ee3015c05080909dcf3b9c2ac4f6f806a01b27b6c37506f20b4c1ce4169815205a27b5c52b0b4500a604b838100521d227b4c05909be13540488f67801e3aaa7b2c14b1ec7030c08c44b5896a046a7b0c61d0c8d3d7e06481189ebb052c0764f5b87fa134425c4f59817a3d5e0a181189eab046408e80cb09713c362998f0c9ea714d42fd4f518c3e19127a7c4db0a213d3616e82db0bf53d2e3ab83129e930ec41964f4787ea106a7a2c7250e2212a27a1c5c50c893d06102821e9e7f08147444f3d87de12a279dc683035939760538e5c9e730d241964f37802a03b279ac04702a20242799c61d09b61922798c15301d93cbe2e686449e5b16ec2d34f2b840e087a779c0471de53ca604581629e4f023c1f441698a1a05a2792c15505653c8e0a381629cb7055472d4f218a5616a278fc48907ea1afa78ec5bd0121)) (q (ReplayFast.packedGroup 6 0x30ac65f82cd10ae414441f84f5086218fc315804b00921d6c39188550b8215da166c50310b60c941664555a0b200022a8c65710b514f6000804b085b08f464e42cfa0e2140c42d846d059b20fc81e864f10c1000600081798096301a05bc549207d00066078001016e140c2478c0d06760ce40bb8c0b02f2301205bc001181e41c405b833b0672302c602817702f2121442d4179866a00fc009800509a23fd483b84f10ece0c4c5fc8c0917f60dec1c98f6700aa0e945ea906f17ed02de212804917fa011c5fa8c0d0872110405b84db09a241dc2848bf9181604d404e83a102ee3d9c5fb8051016a19f40738c03048a1e1205bcc0d00922ff40238bf5066a00fc3b9885b1ad6302c62783a102f20b3483f8c11016e15342ec8bff00922ff43d3858d038215245fd40b78ee602dc42b42cd810a01dc04e80b882f3011c5fa808500ee04d405cc16b17f102de0bb804917fa011c5fa803f20fe0b3460882211a91000660783350002140c83a84a1181900060248bfd008e2fd46008089007e41dc5fc813501fa30342848c0b189e0e8419b809d0c620004192842d086202dc0bb80b9009e01540288bd518122fdc25b903682ef01245fe81fd03e230442ec8bfe817304d476a8663017102de6068c010c6201245fe817102f202dc5fd87210eb2152429e862b10c502e60d88245052902de0bc81770cc100060248bfd008e2fd401f8771108a41fc16781fb049e19e407386db000202dc05c83270aaa154483d42cf90963042166c6790db60c9c00082cf059a039c128907aa0ff154c0fe86790db60c9c00082cf059a039c128824d20f718ac3308758a0ef142c2868c0d0676302a425cc030c9e190c425485585ca146c2a1853910a935ae19a808900ee0fa40248bfd008e2fd40258c07007e128c250842507ea412c2108bf9071a0e4c09a8c0917aa01541d280950bba175c5ff8c111ad619941d4507189f23342837c0270e7d41a62fa85ef08b532fe044808508360fd41fb84ef19a60ce465f506583e200fc76a866301ba06b282dc0510e7d414631090728ecf004c00287669b3f41446cf81271a0d4146094812319f1413e2f585e5086521661fa8858a09b0da42d150418092012c63881fd03f633243218caa9ecf02147b34785810e021415d45b7809231dc01f8cd5208607f42db463f809231dc0238c2b0c3e18fc30d864120861e14658503d8c3a41ca668c5031057195432c8808905320a4192882a98632f645fc8bd5024a2fda5eccbd917b6049c6184bd98252048c5ec47d583fa07c465385d9190d140e042807719a2140c318903d209a1f540b59041066e326c20c8814a08318c482047d58096327419a8013000a0cdc3ea8c9aa09b41342c187cb0f330a2c3cc504d85020a143cd503d8b1640f2823c64304f531e628e8538989f012c40bcc07066e301240ac04720b5037607080dd1d751f562c283168f0b093c3ea45038f0a20542c187850a06411c83b47858a06334466990650526021403b816b066a012c0238013000a30ac6628c4d066e32f4827858501ca0c5c83487850fe6057c41f48158b161e82281c5030f4e11ac83786170f49160e30c82932089140e63c881719a2021403b804b008e313c149816b102a309460a833b0a0641342c19070989f41946524815810a01dc0b580fd102a313a63cc815009231e240bccd104fa4194023804b08ba331c828833b0b16205a834c61720e5418e19d8c70a08f15fc2c59046a0a707046495043809633542a98cc499a3021403b816b19a2418c8349043008e41fc83b8c2b199e313407a9053181a08fc83d8c62a0ff41bc024804720fe03f40818c1918522fd411f8c170382177460e507f8092011c61e8c4b182a03e45fc823f1876070483ec5dd187d41ee0e085dd192541e65fd80f9182d41be3d3906f08d641cc3d24815a0f2162c40a5079a0c641cc2c59074a0ef012463b5075a0ea20fc2408816a0eb11ac237881aa0e7012c02383f508b5205640a847b08ee206a40ac83309022052838c7d30352215a837c7a708ee1e8a831c089010a185c831506d8096011c6128c17185e3074835c5530f5707043d54cd199a2410c828c04b008e334c616842b198d334602390430096117482886130c8a175c6685069a086012c024804720ca11746698ca5185a31e4663824b08561f44833c6190c65419604480850c663f74831c61309e9415e82b804720bf313460a80ff1881415e0239057194603f460f5057808e041c07d8c2aa087022404280472086415c27a848b209618c482c905ba0b6417c830cc0101f62fd282fc0470202417607a8c1ea0b7011c60a8bf901ee310282cc00f000a036282bc6312096011c6528c2d01f6313a82ac047185a313c07a8c0ea0a71e9c0b0879aa0a3212c328883ea09f1f4c0b087caa09b206c0b087eca08718c4821504b810a01dc0b550498c1e3a12823c7cf0352207a821c6132086175c3428087010a0acc822c049008e089413b5043810a01dc0b58ca1008e30a407d8c4aa083012c64e503f800a00440d0503d903619643f6474783e21d1a81dc5f50bf2063220fc00d0026006400f8e43083d40e61df832ca06f0e4481ac2d306e140ce30f8646a06307cc04b8678a05f03041fb80d8a05b3a840db502b87fe40a617085fa9ff30eec2cd82e106e509a626d87531e66) (ReplayFast.packedGroup 6 0x31b460f8c9b0756050421782c70bae17746538c870aa60c9c36e80970d050e4e05c804b072613ee64e8c9b07530cdc6504393817213ea167c04b059331146258337188d05e605c80030002012c0bc83a90b6a0e4c27d850f20fa011c27d850f182a10bc5fc84c3047e14f416482ce89f708f427d4097809e07c404b867e875305e405c80030096327464d8c41066e143c650417982f202e4000804b02720ea464e8c9b07560cdc1638ca10cbe19f4341c53d17c919f601f804f012a1f5433f465f809632740238c1f085e0eac36e83270aa6175c65343a980960ea42dac23d180d0ea6000800301720ea22aac0471846153e19b8c2889f7313c60543a9808e0ea411e8bf4875308ec21784c302ae145400283a9099b0f7443743a982ae14541d485dd047a2ffa1d4c2c9059e0e4e11e8c04859f1f042da84870a961efc17587c282f30124636823d17f9019e0f180668173000c27d8631066a0b3c2508005002602e4189841902f20004261804717ea10bc2a785550a290b3e00084c30096011c00183350026001405c83130826117c3128f1709f502e600182cf017105de02381390282305205cc1790002011c05c842f17e902e605c800102f20eac0238c0b17ea13341c68393028230245ea804917fa00fc2eb85dd18222ffc1d486db206102e60008179075613ec001833501720c240bb84f91cbd05de2668177008e2fd40a0837b010a01dc01f876d013a058c5fc44cd809e01545ea8391181102e60bc84fb000600040238bf5085e0dec1d583350026001418b80b902ee18c40238bf50282022401f855517f202741e686f30e323f3433a84cd1812013c252903717a9155682584870aa902e6000808500ee13e427f80b882f3197c0bc4663810a01dc0b1465f859e000a2dbc1d31c8116d602580470bea17bc22f44fb800613ec20c8c0089f7416460044298bf217cc22f4251993a0ce464d40038002130c128842909f61444042807702d6000a27dc4c31f6e0cd428890748853012c2618fb7008e330c6628c2509f610a4288883e8aab1fcc32b884484a300042618fb7066a012c2aa8c9d1946109c19c8c9b08620124636804b193a004c00283dd0bae0c541288ca68aab08f400084c31f6e0cd40258047180e2fd4606842f06723014218854f80922ff40258c07002600141ee85d7062a3044128c57904a110c619a907484a3154c420400389863edc0238c4d199e30ac27f842f107d0006001800104a208f402582cd993a328c19d8ca084a30b3400182510a1a415c1668001000609442188555066a012c2da85b70a9e2fa419c8be68b6f012c0248013000a0c542a78be917be17742eb823f0af22f8c5f9906b17b916d62aa850d0092011c2da8c1901fa30f22dac555066a14340258013000a16d418a85370b6e311c04a823f0bba31746468171004e07040f181f1032e087434b86b48b6f0cd40028013062a143411f85dd0bae15e42c2906d085616dc433884109b6193c43645b7809e00fc191855318a2325c6338135012a07c40e081e30d6516d628680470b6a308c07e8c448b6b012c0238339184a03f4623455581121434042804b0092011c01f8013198a30ac63b8c4d026a153c5f7804f012a155465e82c70bba175c649904319aa07c41d686790cee19fc2db86db0dca1b3c31a83270b6a10942c784f706e61294666838106b5155619a804918ee004c0028315047e17742eb857918c6324c82187aa8a9f0014437443383e205c40f184328a7b01dc002806a88671d2403383230ce21a0c0d742c9810e00440ea82c917ba07745f0443187ba0b32164c1df03c63152128c08500ee06c60b1851280070b3400080030a1208f465240038002000c0d88337047a0b3c64d424d810e01dc10f41b1800208f465040b599960e045f640038096330c12684310096327431882cd198e142c623800108c20cd4212849f083232dc0258cc7010a022421284f7208202740238c25026a01246388c9d010e01dc01f823f1ed2317461a802f02e2014405a853d0c0618ac3b087590e661c1421983f30cbe000c33c866301ca0e8c0d88fd70aad09360258c9d0c620b34000824d0ece2112126c431009632741668cc70a16311c04e8001009231c40238c2508c20224042803f0aaa0944126824f0c5632ac3ad87610df61b7c1a0864f0cfa13dc3b890410c86190466483a30a9e1d34164823f18ba00bc0b880dc8a9f012c024851b0a9e15dc420467d88c2121c26d883d1d32214a2aac04b0a16311c04e8047184a04d404480850aaa32ac33e84f70ecf121c82c467d8096011c6128085001e136c82086430ee233241d18eab01ce02d461a45558096142c623809d009231c40238c25193a021c042800f00220a8c2aa84db0fa240cc3f28eab186a19f414b839f1906330431fc59f03ad155604480850092011c27b8441046609ec32787de8863012c64e82cd198e142c6238631086214f6404815b0f1910c602582cd198e142c62384d50c9e1e4c0ad880e859f106482c42cd800208f4838850310b60b3c42b82cd08c21804315875b0df614f4000804918da154c65385d719420cdc64d8419082220ca167c2cd0a06000419a8eb320e214f402482cf18da326c19b8ca10bba15e464387a7038240fc62c42cf847a0002166c5550a7a41c4281885b0112021402382cf19a6))) (q (q (ReplayFast.packedGroup 6 0x2bfc32b8bbc8fbf3a4415047d592aa196449b469d8db6194c34e46db95ca195c5cd46b38d661b6a3e8c08d01d91f0e76086531da11efe3df87c18caa195c3278b088f7f1efc3298659178d1efe58e8651160d1eae58c865917891e960a682b88f471ce42cb479385c20de23c6c48f0c2e11523c3c40f0f0b1c0439447778c3615da090c14b02411dce81583788ee310042fd476f8c263d0a3b3c3ef1ee63a3420547498c9e23123a3c40101d2213239fc3bb0bbd1c6e3298657155d1c6638c86530cb22e3a38ccadb0ca22b9237ac65317051bce2908ec48dcb1c9439e85988dbb0bac73a43db8b0a127a180c3db06020e7236dcb8d0cae2b6a36ac65716091b2e36582a08d67196432a8ae28d3b193c571469b8c9e2c4234bc47308c62ad234ac6130c911a0e239847508c62d0233ec4451f6519de6948de48ce308147e4466f82923f4212cc18504b119b60a280ee84d31874134465f81863d720b4c14902d102262b080888cbb082c73744b5829e12d232dc2091c91163e1ba837307ee0b4c21045558922144229ec613099f124c31944cd8912106a219c203037910c60ca81cb1f36109e39186a2879b080c76f425984b206ea1aec17b03750d6e7a68f48863f17e413b42cf814a01ba165c61d07fa138c22a41af89c63e4a0d6c2ef1f7906666828db2832f10c46848da282f31834301860917a104160828bf482ef1894311832e82eb1894229827682e32e541778b788283112c75440e782fa0682070c3f7097503760a78f90817314bc01040b78aca40e2059c1831cf502be15c8f510565025e29883670b4502262f785f51d42080c0dc406582e206b40cc86970d3900fe01a806a802711a423584711719000600080b9002600fc02380cf009230ac60c833b067230a461185dd183a05e40328fb7185a109c05b8c1703821e92032c04718561434031c103182900fe04b80130d0602e40008335011201dc023904b00ca0b94016855507d2175c61783ad0a7a011c0248c190bba30740f88c1501360dec057803f17ae0e6c094873f00c6304c0bb8f67096e30b2032c0972096011c00980b900020cd4044808700ee012401f8011183230540578c23016630a41f4867d06f60e345eb8c27004a0e9416580650cda1b541ad835d094a163c7b38c130e7e07d40eb8c1a8167004c02380b30a7a2f5a059c0010252197a04bc047002614f436d8bd7008e004c04b80b90d06143c2848c2d02ee0eac60a8001004a02540948063808e012460c803f0bba30740f886771d96018c11d8c16815f021c023801100a6075460d40978026011c05c8555012e02dc60b4097808e004c6148683017218c4000824d183a027c1d0804918321184067803f005605c40e087ad0ede025c3d28ff50f4603443bb409783e20c9418f86030e8e06bc315869d0eb21d8c32e87050cce02cc08581390869004e00986b3000202bc34180b9019e001407a80dd01c2143c2ee8c3f099a143c04b40e18002004c07a8663059d025e5ed8fcb012d037631883350942033c19a86310726128a009c00101ea004a033c4db2039004e33186b30d06004c05c8067000102661f7840a80cf18c419a80af019e022403b8049007e30f4625867d0bba2f6c61f80251f96025c25183e906f60c240334097809230f40f8804f007e13e4284905502820eac217809701ce1c6c122824f099e310c31a87848027000407a80b9066a1acc0008683019e004c04c904b17b618c412684a1094630fc06e837b0722216462480550596038481f8c3a81c302e40248c3d013e0e8400080af005605c40e0865b20ca1bcc0a08cd10799037603b800500d9026600980b90002198c03b800517b601b404c802b016e30ea04ccbdb07223124165805506f6012461e824d187e07c404f83a1015e00fc04c8549187605c40e0865d01ba1a740d6409980aa093461f809f09f20f3437a903f02e9004e05c83c30d6600040578683019e017c01286e5013203847fa866318920dfc1cc83350026001418a85791051038619a8013000a065c02f86dc81331acc00086830dca0264012804901c210cc1bd8309209630f4126903f187e30ec0f881c10cdd10ce19a80e10026000405c8025015e00140cbc3150a6e013c024904b187a15241268c3b187e05c40f881c103c6065c34a869b0cb60c840d740e18cc61acc00080b90d061b942498013011203841b8800100be0f0c28a84b709aa2f643c6864f0f2503860248c3d0dca0264012803f06f60c241268c3f00cf40fc61d817103e2070403384330ce2038479d46e587860cd40098005062e1b943188543093e198c28a8439088208bc2fd46e5866a397a36ec3c3073105d6024803f0dca19741ae858f0dba1c640ba817318a51c660248c6902e2315236ec0870022075a36dc04f00a6021c008853d03aa2f82367c4070bf510c6094812319f505e60bc84308d67000407c86b282f3012c023845d105a130c281817908e611e442d46b58be217e413d46b3800203d43318c4c8d0700040678663102919fe02f839a8cfb00143af406383c6018a32fc65f0f0d15462a887f68cbf13fc6684065825202540324179906611fc41b40b9809600040238c2501ea198c62340038bea1082000c003017205e400083350c6208f42dac4a309420e4e1fa842080030e4c05c800100960124023803f193a) (ReplayFast.packedGroup 6 0x382a8bdc27722f3031c2fd517780f601e415c4bd397a6074c55751758c4a1dc28b9c5a90b7e07528b8c227045200828b4c22b22d1452e0248087229545be8b585de8ebf00d43af516d889210f42fd516b80f601f42ea5141a282321a8b4c22d0041459e1d983e8a2cb0aa4155892ca2c700043d05161842206e28afc47d09062cb2857ca77055628625cfc4c9173d3ade75b90af171945060e08c6ca27f450489f515d8c4a100411685faa1130fc42658e9c93f717e41394473854e0aa44fd42bf857e2b045718473160d0afe844847908ea2ae215ec2bd057e3702859c4772165456e31385faa2af455c8acc281051624a28abca19050a25228aaca6b0556282a8a9c2a9054e28128a8c0eb109902fe05f80c10bf5453e0a484f4a29b051c15c514b808e021415c8270975718045d55147a29611ec8a3514b970611bc59b5149a29611ec8a4514b95ae11bc559513fa27e2b8a8a0c47d228145262348ab4a28f11a45a1514588060dca8a1c3dd0a3145062388ad6a26b44d423d8469168144fe2348af086bf0e647b6835f0d4144f623e8485137144ee2388485137544e6559846d15ad44de23d8b6aa26b2e042378b349e63116c7988454a2672ad40728a06a263285c0728aeea01b195c49b4ded8a3e40323ddc0010f7537ae6ed8ded0b2237aa897c2d1065d44b628f8592a257000441151298eb618aa893c3ef07da2b9a884c2ef221144961778866a2470a8c79951218ca62b4a88fc9b3223b194c4f9511b96d644663298ac0a1bf437c04c5117832a262288ac3ed197d444e35881e4a22343440f5510f86a20e52886c07d09ed442e1f68e8ca2130bac593510785d64002882c3ef07e22e023f6c0010fd9440e1ef83cf01212e862388ba0a04f409c72247d1a1421f42880c6210bf602e629680b89df70bf477d50ff85ee108287ec03b062a43ee00f81a0a1f30d6448250978986425a87bc03b084143d60728d84a1e7122441650f1898643be1ab84a89c83390439050ed85de2f7c0d650eb87fe3e9a874c6591365439e387873b0956435426185ab0c9943963c281aca1970fc486550e385de438a865d0cb0955438e1758b1ea1c31cac3538e3ca1bf1e147de50dd9eee0e1286dc66b0e4142d630890b4a1b30b9465f50bda17a400286bc0371de1435628f8594a1a707a4868c6b10e5510c60d48430a19f06a42ac50cd81ca18441f884c51dba432e8368434a1930ee427750c7877630d41bc50c5a04e164a861c01f080d43062078785202142fe1ac8384a17b1ca43708344a16f065485b49ed8a7214744f650bb9d161c8285ccf4d066542de17780991c6f1e142a04e3585ce38dc71a837f1a8142d61f68750a16712042358b28a16311ec2348b3aa15f120459a50ad811a0fa2855c5ab2153130c66350a787fe3932852c0c701e1428e1ff8840a1430ee41ba509f87fe17ea84ec3571ee5426e1dc8372a1330b9c73a50978b56191284ac3ef06b211cc17383c708160e14376c6ed0dfd424e1f784aa8ecf0d643b3509187de3912847c00b003e0c4a846c44d0bf53e962918fa49d6f11dc23d8b569c9f3adc7275089a1122b6a845cbb107de2e32844c47f1565421e1d983610729420e1dc84f48d07420c341848300262e02841d089210e420a844cb7f171a11b4596508788ce11e459d508587c20e62841cb5708ca2e92840c46b13bd41fe2388485167541f603e84eea0f714a40c64e6d8c0a180c50647d19cda0dd43e8845e906f20dc1cd5077811e13ba83ac2d306e541c61fa848b083520f61f8883ca0df0b4c1bb506d8e121c42672c0e519c9341e0ad8d06a0d72524832c65912f5415e5d88651177941565d890518cb22bf2825c623208714bc2fd50418062028c035503d8996131c5d250378b021282818c5f50be206cc2bb502987ee106c7bf82d300720c527ebc65911dd3f4656a806113693f3631085fa9f9700c41ce4fc98e7a1c7c2ac4fb787ee00ec01b84209f67195c5704f81884e07227b4cb8713a636644b24f678cae3d7632c8b8c99c70bac8098ce30e513d461f78f3b87da2e7a76acbbf0cb22c3a768c6550cae2c02765c2ef0ecd3b065e68653161d397e1d78e5e9d5300ec18b4cfd85de33f2746c2ef197f32fc37f840a9cf7195c56a4e5f87ba0dd2724c07d011e087a720c3ed0cc12f7e5ef87289bcb0bbc29c4c0980c2302218ec31d0aad36ce33885de9ad7188c13b4d2987fa3e0233dcd290cf622ea694c6530cb223c2684c0a71e52087a682c7850a7533ee1ee851499a31c0c343810c99970f742884cc78c261912660c38b200e14fa65fc7272021320e1c590072021313e1e185ab0bbd3126019807097b32f647de4c3585be40a2608c373011e01f46084c2d8a4216b42c94c2780c20e2a609c0ab043d304610f873e98131bbc1c54c078a96161c1894c05806601b25fdcbd717e7195432b88ba97db21b43a4c6570e912fa61d7851097bf1c042084bd9a00e0e2a3d5c7ab0dab195436a4bd791de19644614b8f95a619645ba486d91f6194c461486795a6194c5be473f875e1cfa431c3af06e5218630f864890b30bbc739485785b20edc1b9485582c61452429c2130bbd212e32c8651102121162eb8644908318742fd483f8c4215da41ec4cb095120de1bc83af073920ce0ae88bc90533d6428947f78fca194c3278afc8fcb)) (q (ReplayFast.packedGroup 6 0x14e2824c51d2091491e32b9138a48b13a47a152438ca62eba920c62304f5433e30790cea47f17242d2502d82aa13ba133c577205a099c2fd502d841e40b291ec2b101dd0b7e16f84b306f148ee139827702a245ec80c80ee81bb12fc06e84b89e13002c7845239806201c291bc309083545d68ba8020a46b1874275864884a706a41118252a46726bc58981d314e548c602080451849436e1f7851f05de14e41ac90daa45f3fd4243922d8072106a741ce7307da3a0a7f7c2ab04460a6a6eec3f11fdd354e2958ddc8d33354c34c81271b35030605e80c1097513361fa84cca4570f741ca4d5d8b723daa6a9c1290d3127ee2f889fa9aa32c5c53982ab142933d610681d694bf183c0d48a5e99c30ec41984cdf8a2202a42894c2b9856337a092cce11aa604946af4c2b9aba04946a846999a06048c67a46738d3219ca083c10701fa03ec6514107983e041c6155229983a03f4649522798c603f460b5225837a06e41318ea0a4473f540ea5221877212dc81a521f877240d290ec2d70629486e7ea8e7c9b0304dc6c05075875e41d290cc119241f0024907521784460a7290ac14f0231484e0a980f2a0c3040483051d1a3a22ffa908cb7101ca28ca907c01d062948366c682471b1123ae4758161117d482e44f8883035223aa0dbc183041206da904c21d037a031c04580ec8297030c0a54333876e0b64199520782c2057445b48f191e22c240ae88c491e305840ad88f0a40b02247ec854aa4070b4c84d520186d212fa8ffc4d5097547f605d80f0a3f708440de51f982a203ca5f4c4d317d212e28fbc3e30aa947d60688410a3e717d425d84bf05c2426a668ccd1082147c61dc8370a3df17e42f98458a3db275423b89e6a3d7120c23e89d29eeb390c20d473f8e7e16f42d14e918b7a169237bc32506851ade1b784b88d13088c7ba82a50d121b0414e43cb9d2212aa10ecea10375027e04f821d07961bdc35b418b83b207540c585a2a3cf14942d251e58b7616920d5c1ab0ab13b7608a8edc9f7f17dc2f7827690b731b42a98c9c90373e5c2ad47d386a210823d3c7a71eda216c3e980010b16206a3e9c7d31eda160c42d4f6d8c52154252fc223054a094a3e9c2850fa528fe001854a9057397c7b645519056154250bc01f1f7d228626d85148e17479c8f28493147e285c3858515092e289c2478a4707da118445087070986297a8f4c0391ce203628f2ca170e16146252fce9d0afe297a827c15b1d2936ce309864504261a52526c3251989285e1f185d7142d28c62488512942f289c3858753148e11bc8f387530c26331c270850901e618cc11e91a28ba7186c2e98646940700e418948a18e161bec387851509861354526809909520b941738357072a28c23ecc4e10a291c2e0ab870b147e1f6426a84db149a291c45084691d2a280a3ecd1e90faf19143248213028e0aca385d1e90fb21f5c38586450c923d0c10981470122285c054851109264792385c269148e47a426184d5149a0fc48ef8a630afe162c2c28a5f144e183452c83251b66191c2d585570e5e1cd43a6870b08de413a6d9c50d09be1f643eb86431b6547a630991e7a3be298a434c5c510d1479632b8a6290a7081442951e389be3d0a74ac3ef01a2103474a8e9ea3c3135428a51df8cae285a8eed1b11945476e2d2865b0aed476602b805d0735475e02c805d097d47567c18f490729474e074845b232211628e1c0e904ed45d68b4917484bf097c2fd42c1a3862b8a15ec2bd1c320b046e651d181ea30728e7c6572255204e3278812a39b17dc2f782749027195c40951cb909211bc412481988e2121440c45738ae617ea8e4c3ef081d40f60aa82b8973f40f45cf8bb0a31f463c58e509f8a52469a5d5c625213d05e60bc8baaa38f0a448e2c2891235470e560846515e147063278657090a2b0a8dfc2650bf546f62df82070bbd07960e981e4a27344e42338479156946ae2688f92a10342044f3505d98824174600518386ea39248c14e03864a2eba6f3c3dd0739378617d83f9084137762dc85a48ee318843b84d2d828e45dc0b54d1d9bfa376c0f18d1a8cef19dc6ff8d1d03c63772692c05d235534466888e031a5a07846f34d119a2207740f18d249a2334440ef8de093170aa4153898aa37701d4040821ea37308040ec501787fa405a103c201040e16928dbc20103a942b603c90ac8297052c07751b59c2234bc0f18de8a36708640e74eb981163ae27a0d1771e813cae8b58f2aa363303407b8c2aa35f14942ec85a4a35b053475551ab85a6008223fc2d30e7e0dc223ac475150611e4549447588ea11fa8d4c3770a4e0b4c2a551a78016007c60351a3a34630328d2c96503522e228d1cc2b234303d4626516f814645ba8cfc2df06e1467613b827302a203ba853d0a72315466e10c8974a14f45d4853510d80f244328ccc65309962bc28cbc49f0a31465610781b8a107420c25f5193842617528c8c3bd06592f4e5e989f2a31f2abc1528a64a31b14943c585a902fa45ca8c5c225202d46261b7878a84f309e41385187851a0a0c4955185a13612fa79dd1051e762e128c1c73f06e9454e31191690bf542be8a990aea3030a9c4fb517f94f2074c58d5165925624d4152894a8e8745943a1891aa2fb076c8b9878aa283450462c507f890641fa23fc47f14f9382e70c8df103ba) (ReplayFast.packedGroup 6 0x175c2884e4f9c9e106a970c0351e154b7e08791aaa5bb0bbc42c8fe79fce1bfa96dc51d0aad401617783ed01a2401296cc3f71f6e3b1a96bc4d5198d4b561888317006a0e62969c5210b5a15627aacf55097948f630f8273247a09da859c49d07c6127a858d0b321622cb42378b7ea4c300e4930445787ee121c26891ab1eb60b4c7b284569c9f14447278512a5a3029c0b552c188b602ec79850678ca62682334d067137219a430c8293044a16147ce89c10afe26842308999111e270c95992c10bea4b3c05d8f651dc6056c25d8e9513794b3e13a8277041e49ca960c51d08c218644dc80cf017e17ec1f5840d0dfe1c9c6f289b7111e11844dc815b01b23a5401889bd073a0ff41ee849a8cd308f4833898f120619a44dd8ffb0afe270c14281a9111e4adc0b389a102b606ec6dd4669a0ce263c30889b907da2664111890313420a9413f85850afe27044e192c10cd2094a965c20f037d419e83392c89ef304540ad82a51d3e3de490b506789263e744c792cb047a268430986171332419c15282b5137647f40728d92a59b17c420a92cb847a18ca964c9a10cb226fa963c1671a45164e1ac90270b254b1628e8de4a14f0894853474d84461d326ebd27d0bea48026c6c46310b1093e6eb8de9049e3632961c44324254b0628e860d0bd94afe2b391fa8ba3186c26f85d10c8932e665d837f19714af602f81df1a394aee1458285140d4ae67a6832aa56f002c00d80d8a56b083c7924f2980f63ca2959c0391e354ac6050806e9b7300d478d49198c3619220fdc9190c9107de0fb81fb1b714abe0a8820f05654ab68fe8ee1246a03b2955c2a505562b0a1d7c3af06e1044e02a8112a1830bbc860473784a61cdc86746c78b2a1b1c14d52a9817a3aaa953c03110dd01b6050803100d94a967a6832ea0db0fc46ee906d1d391d763ae862aa54710142018e4ca54345c42fd4f618b763d8294fc47314194a765cf8bc6a537007c0ea81db041a025a94cc61b0c26163294bc3691e59412e2dd836920954a5661d8c3f038230f2949c01b00120682888d1110a754a461708376a50f1954943862a9f2b16ec3234f1d8b7e3c72351cf950d454a3e2fa819f061e152a946c30b08414a1e943865715e94a1e94592870c061d4c32b8ae6a50f4a1c945c6290fed4a1e2e086010cae2be2009c013250e11f42418b7ea50f004c9438ba4a5130f5c1ce5287802611dc5c04c299852302c07b8ca0a193053c86451dda3ba041460f80f918014a162f885f904e93f2661685211f9149de04581b899ab334c66a863b196133165c98cc4a0cf09f41478281138a419c4c750dd86b243746ee521d8f1648742d1505f809249da083c10720bd48de1fa9236a507074c7f752818942107293fc4710c5549f61b485a8a4f7029403551b18bee17bc1394105a36203fc0824fc784263f1a1c7c38f00dd49e61b18f6aa4ef05ec777527585a20caa100c201043d49ce75081b8a4e314942a5463f841a18fa1d9c3b30aeb142427745738ae215d42fd456f8ade15ca825c6450bde168a818c34d1e2919e61159031209507fe1d181ff0cf146fe11680c7237d457e2b581b8a1d3053c32442df8b4a0b7a779c0a71de541d600581b89f5303148bc4eef8eae3ea2775c15301dd3ade1dc82de9aa30e3483a43278aa60b1c1d683269a933bac22f45638ac63522667c09110d23bbc7a14b93997a0cdc6674aa79d6e12148af48f591ea2e4c5538e951769336e7688ed4955743a44f346998d32336a530cd5115560a945304a5d94ba2c441528aa6a4df27fc50982ab14e127fe15482a713fd28066a882a9054e28024cfc445087617ea4cac995131a265c15589b4932b262c4ca82a5133d463e857918ea3db28441558a6ea3d747ac8f6526da2d2210a935c0eb0c4a1162934c3f119fd499e5e284771731469e00f8187234e0c620b8c1711791497e01d8318a303051476651479576195c5af477587de1dd425449fd854e0aa44fe50c5a18a05840ae887ca18b25040ad8882a0c31964328894aa0bb25047fec65312f9235e0dc827a91933ff446b847b11913ff62378469118d3f368a386532291367e1549180953b290c54b82a515c9292e54e8a4b054a2bca691d05d20c22fe407b8c1499e733cc561865916b133ce32986511571201e005801f062d1f861fa8fcc8f731f843dc47fb87da119c20647f587de1fbe068840c8fd3195c3fd47e18f06201c3fa87ef0fc2065e0e9805d00ae016c02c80611a4633cc1ac81150fd104960cb81249b2b124441a4d6386124762266c30309993556248841c9a8f217c678883b08ee01fc03a8015000e20340b5816101b2357c068879099ff0d6486284a883c307840ef8d6299af335c6a34c2b99fe36540938d5482270e947fe41118222044c75d4be39b3e30aa5eed25f24ce2f740ee8be2a4cf077c0f08c56a4cb015c02d8676a4c7020403f82b29f572034329887698373eac60d4c7b80ba016c2d44c6998d2164463d526188320c5a92fcbe118aa078c63e4495892a3e3292ecf831e920e62001c30900062012821c61b2085496e00e8403242b12fc90a84b8a4b3016c02e8f18a4af138c3b452559fb602242d252538cb229520f5c1eb21a214fa928c48d09a21442927c48d1e9d49365d2924b8cb22bc2924c65715d5401e80385408e6f19a439b4eb19d62)))) (q (q (q (ReplayFast.packedGroup 6 0x12c0438077008e087c3dd82192452198c61f47db847e140a3e7c27b0bf2116a3e5c10f1ebd1ed62fc84208f5b195c411479989a2403a2c1c5830f321eb23d8c0470f43305407c8bf88f33162c281827d22c5154628e9320885f10bc64e45038a06198c82c88148a07021403b81630f32140c0238107092215423ccc04b0a06473c281804b0f32411430f88728f33012c32b850300961f6c13f87ac8b07195c02545038b06012c04380850b16140c15d87990afe1e8415487b08f431e8414080008f43012440f8df70f411ec641387b104fe00023ccc58b0f9e00043cc804a8a071ed4281479985021e623dace53010a01dc249905902c62052281c613010a140c26181fa8857364470d842b1c391e6e0e28c568c2b1854319477f984603ec622404b8efe1e6c3f987b500961f2c822861f22951f2e0258087010a012402387cb05660a1c12747b58fda161c3fe879b032a1ed23f9c7ed0b0e40fa3f8c2ef1fcd1fb63bf87ed0fe21fcc02590448fe71dfc3f9861f0c9e203a3f9c77f0fda1fc63e582870f351dfe9ae87ed10121e6c14285830f95012e13e87ed26ba3db413e87ed26ae203c2c088030efe0f8c2c387fd0a3a4d64404860100960d5417282950c3e14e439387610c5611c423e87f320e61fc23bfc27d0fda1604401846126b61fcc306935f0f4e4d6424888090fe218ac3ad86fb0ff61dfa9afc27d0fda19549aec58b10114d6e13e87ed0b1612347b68808a6af09f49ab93598b161fb29abc64f10114d563088b40841b168c2d4820d24454d4e2fa841a8ff703443fd5235856248d266bc65512a930ae6158cd699df164470a4c2b985604a40918cee9c1b1ac40f24e01a2722bc42328ae283f3383470d81f91c0138360f781f31c1912ce25983b9233d4d4647d88e70996238a9a7c07f05714d36312845b20d217e48ba4ecb86b23b2a9a5c49108454d267218420a2eb2eac8ba5347a32a4d168b09032a6870fc456c53418bf64cfe202840300414cf699e8a5b124a0a34509533da67a25fc13f8b0ea67b0a1c141894290f721ec99e8899050e230a99ec27f051a228a43dc87b11120a0c43e4e0f8c8e13da1d1c05300aa383a1cfc3a107460e7c71c52c19fba185c2bf9071105a0fd41498f3925814bee97d8458a67714640a48510a673123c2885337882e396299ac3e306a94686324851323421442999c08d06e1361e1f385de9b03098c2fd4d7b84b640ca09fc4a1205104ee6bd813b026a04fc6ce4d7b9af604cc09e8d869af736046bd5331993203dc60148af8cb6398413948a5880a033244bc897114a22ba97ec4c7098a2d0a124c24b0491395e97e8e56a65f243432a8914a65b0db49964a37946e11a423e8a48946f28dc2388a4083c307845ea425fa2d2097a996c4d309794cae212907f08d62d5a994c219032a4442993c2ef17be3792992d07f168212045d25323873200fc1ca532187e204542c9531f89223fdc1f185f10bf20d542c082b721714c7628a931b80fa02340b145d3855e174a627d2b90aed0cfe192860d0e421ca438e86e125b6313c19f50938ada4c0274fc1151d3e1404849531982ba11dc74a53179ebe4c567f28a5e8197047c08e812101960074046832d08bd4c4e0a7811ca6231964550530f8cb22d12986c61d05a213a4196530b8b0e2ae2922c2d123212a366cf8a8ca2a3051c91a456d823e032c00e8625248a0474090808d029e45440a6856d06594c261969150a60f051c0fd5305854a0f2a439c6530cae21ca935c4dd24d52fd607e8bf490a7214c15c42b787620ada981c4db03614c062fb85f501d2033297fc1d11aa54bf68c89068a5f7144c0a281b0a5ef121455943cb822a0fbc1e59216a5cb4a14107831e9d7b02048b48ebc912f225c452c8a525ca231275ec6251d7a49b2857c64f215d4b9615588988363337c0d852578abe3ce27a7c6450c923d3c8d08fe29ebf0a9490b48a5854e0a9445241af89c606bc30e864905c24b92740c61707fa46ac268848f25ed21362fb92ce90833d7c74081188ae7152c93891f28adb15cc13d42e18c4a0ff42719257035e192442082b125f212e41dd8f6505c2166c08c884d003619f42b685870a694be61fe84e3035e187497bcf6508b14bd62b98276a5df138c0d7861d0c924b960a681faa5a7158413b48eda5de2c140ad88ec9ff33fe425c484187fa138c0d7861d0c922104957c14d1ebd4ab692d900ea4df46ac2688f570a29496e2218f651f2529769378a5ca48f46ac26888289f6b16ec92b44e989d23ed2922c0c9023d3b5e76b8b18a45f2e7c5de51a181524b928bdc60725a5456605d92ac86cb0d9492d4a5f84fe297a135c26b255d05e63148178a26b187492250c987ea48ba50bc019142d3eb6116917a8bff03e48d041798bfe05e25a7d24722690c06147915880d301a418044c996722d3c2648b449edf02847b74e9b876e398c21d8730896f12dc8644cc5806e3a6a661c03505a60e4418a4cbb829a3eb218fc5f1063d2e4e6618b9306760ce465d4cc3998a32dc19e8cc2a5e7124c28852f1841e06f27f3c51d08ce3f9a977c15d02c22302165c4e30596215c1c452ed854a3aea975c0d11abd094e307825289cb13947a14fe79fce39ca0e6c1a903994ba60d9818c9d77088c74b40e38926107206fc0e301be3aea973c51d219d4b961da8fc6a5c7) (ReplayFast.packedGroup 6 0x413c4684b51a09e21fa591c51d07ba2c8a52fd04f111d1aee1f7857f07ba1c9426186bb157a281c82488b08d772d4435d8a25260a2342392c6130d2a4c1c67d46bb87de14745ab82230c1e1d3439286bb0d8a297c7af811510fd2d5e28e889b123a04546cc93290e42017c745909d07312d4644789c31206263c4abc115262d164e5a38abb119e2d6c4ab8115262e164c5114b39844211d45428a670afe2a1c28e83dd133224bc0ca82191b324ca4395805f0d4e0e7471e82e5185e27da595d30f156d2ca65338b258cb22a0a591c19504323664888872900be1c047c5839c964305f48f24a818be617dc1138f951cfa4792513c52119b911d659a84750e2527060eb8cf50416191a389c713158219645ab47138cae195455c44758f1a088426f9147136e11843898474936f0f74665851906be02847859323104f0034350471387de0f743d181150e262afc4d085e5140e187c8f1902500be1fd40688f8e8e2704541f783dd0cae27145b481d3104e130c1af84ab00be1c4c80f86ad0586079a413d01d16ca1c7c4ad44df87ba16ec04b87530bbe209c26f832b0b1a4a644a6c52b23b5209e2dd85151e02191430f8fc08fcf0d5c91547a3904e234a3c6cd8f15151b263f392168d8f1b2469d45e58446147c0e98fe9054216ac36287530e4a184455a44a98e2a2aea15fc22305361b1c36285ab0e4a1d4c9aa4221857e088453d8b21156212a459285e5129a26dc38fcd99032a0864364ce0d0e5517962bf8b228b27056c4e08e948953184c2dd8f95198e0c763ed820b03162d7c90d4221857e1b245958b2f04422ccc2c98a7d156612a41f88b290bc60fac1ac85e50a3e331c2d5912d0cb21cf4596871f063a1e322f2c4db143d12a625485938afe2cc2254c359129e164c26184a90e221ba46cc89b88b27147c66385ab1502164a110ca7d15662cac30985bb04ce3e546638b3102aa1f6c1058fdb056608841f88a26844314742dd8cc70986184c7ca82a30f4608842f28f9d0526118413b80db08862ca48658a81822a231a3d1c5bb0f461834513cb290ea6287e32c8b2c8d930afc3648cb91502289c50f857f1691287e65c8a81144e2adc5a58a1f07d60fb459c8b510cb22d142478f9c96a32adc5a884db261d2d4655b86130d2a07ec0a88fb1261d287e177874b143e27047464a2785de32dc513857f16c5289e1f7874b16a2289a540ca81196e2a2265cc2ef0c2616ec1338f95198e0a8c0aa87db03a2082c1598c2f19721c8439486c10e020a6c7ce85eb08c2102a65ccde50a3632e42d14c2f95022a1c5a8cc790e521c0404c89c188c23e72364c57f150a2d1c1f78b5b0d922d741ac852116a2331c26184a90e261ce42cc81d313812d462d58d910b251b265ad8abb168e16ec66387db03a23f6c364860d167a1d4c38ac65916a11b262dd8cc70986184c7ca815505462a141f78c2f1c361e8c14d851b0d92168c38a90ee9c37130c1108f9d0526118413b80db08862cf48658d91822a233a3edcf2d0fb64792617c2a3150a288c159822304161e8c28d91e4857f0afc5588657164d099e75285c10c3614ac1338d5c8f471c947a286c506ae0a6c0e88f2c8e971474111860f1d610afe15f8475969a195c55b42bf88ea451c6c88b3507de0bbc3a58ac1157e32fc15f9139185e37da3a8c51f06b20fbc1778ecb10b21d4437f82990f451d2e1f782ef1c360d6428f90db202237dc26187210e4e16ac3228e8b0e5a17f4848859905321d2a70dc65716d137de1ac83069b23364459acb350cae2aca6c8c5bb1b22186c2958d5d1d4a099e7288b5f04cd36468a382ef0b7636445608abd1fce2ad432a87531571364617785bb0cb2195c5ab8b650ea631e43948701169e026223aca8514fa2a0454582ef07de364454483591bee2a1c2e0901d08ea130c7474df785de3f9c53f8c578c3a315a6c8ca7d07de16ec23a80990df23a2c32a8a830ea629fc7f38a87203a43c46ae4d8f8cae299a65cc22516be17ea65bc2ef06b2436c855830698af0d6417790db212e0c1a617c5ab0ea5306600d90c288eb29f423a84670ea629fa5afc5f1233e12cc79748738c1a147476248278cae22c2411c0310841207e0388f21006649c240acb3522122d7a35bc001267e1adc010459b89aa17d42f784b90b361fb2407c5430bf520263fe85fa9007184c24987f28ffb000478647f38002135468091a10fdb135432247db8a6247c23d6d32b26491e9e24f861d1f26197c807477989aa144a22cc4e308b1160e2e4901a8a072ae426a8ac289ff0a3c1408a2885e302ac772424f817603ba126cfa901dd092665c8be6810f31bc2a98cb6810b03ec6174077849e09249068d8e80970b1c17840499882329427f8ca0808f0704648401188fa0344993400f847e468a002c4691ce50006025850304fa093431880010cae16048954001802200042c18049000a068403b8087043e003c94a808502c5003e03b80870b06087c281824d0c6200042c6804b008e003c002815b02c21e9c248877901b208648e840018a060934318827d0002012c2c387ac8f63070483c424d810a01dc0b1824c8cc74a5491480fd244e070460c424d849a20d4331424d8b06012c042807700921e9c0b581610fda1ec43ed824d25291fb602587a702c2021403b816b18991eee2ee8f7d0a31198e2c1850304fa)) (q (ReplayFast.packedGroup 6 0xfc408a87df095d137e1de92b884cf099c389429f8e1a12ba133c7a3228e025c134829f158227145458b4102b62cf413384ff0c3e363426f83f723fe135436544df96d2187c8f18b4d07e21b1459383dd09bd099e04b87a315162cf41348b41138a099c2cd83f723fe13542f2901d1452187c35e4267812e1e8c5458b3d1582056c1348b41138a2d341f8826716d217943628a29164e187c1ee91e309bf409402f85ed0986407a133c09704d22d045a683f115162b0426f8d8d04ce187c5b2822114510a7e8a387a3012e09a427c86350eca16641448cdd051e187c55a8a671b1a11c4301829f07ee140c8ff86cba03a1af63a58648853f2afc0e9861f23c62adc08a83f10d8a0a7c558870707ba409402f85ed098610d407d901e8bdb187c3248cfb05623c422ccc09704d2451c3b284f90c6a195c55a8a6708e2180c2f6859b0a062afc1c4851f03a60d5c3ae85988bdb025c13487a3228e195c55a860308e2299c3b28ab7022a0fc42f686bd157e288c0e9861f22520a7e36190e705460a7a362d0271a8917b604b8269156a2adc1f88a670b76137c6c682670bde187c55e85a5140e14740e882230d9617b235ec7650bcb333c11184f90c6a2afc28f85e503a63fa41f882a10b562adc36285030d7a192c1518eba9b1b16ec2cd84df063b3e5418e864499bb13fc5034a239446281a5a3c11521992cf6087811519ea2d32542c7210e5a4352511c657145120a61fa8b32903b025c4148269150a207459e8a23168e337411182a507e204542618e929a6f118c20e4b5796ae1912414c3f71efe47fc26a88289a6304547224d25852224da67ecb3b1442056c87a4cf587ee47fa4e1c1d30b2d0336066928d004126ee0aa907705651fc627187f0870717ec863841307290e062b3855d24750df60a280f284930e04124837f06fa34c2124ce23070634d205ac249016a0df41c18bea870334dc71883811c49263e27086488da7270c4c789bb0a3a0a943694cdd8c262d5c6634ccf854a3d7c7f28eba998b093413d4c4f8bea17e46274cbf814601ba65dc51d197301849944cb7832a366410c90e0985f13bc03e8e4915650006000934896c700049a64b5d80024d025adc001267d2d5e00091a096a300048ba4b4b8002331212fc00104bd2d260008ebc9673000465d4b3580024a8a05cc00101712cce0009100966300049504b2f80023c72595c0011ddd2c8e0008fc6963f00049364ab38002333a544c00122a512c600084b094fb00047ba4869800221a253dc0011a49287e00090a6942f00048b8494f8002440a42cc00122d10bd600082f48f8b000480447858002285a39cc0011ee11c9600087c48d2f000472d467f80023bb2254c0011c99024600080908043000401044638002390a15fc73b0e5d0a66000861309b6123c7a7412b8a62428a04bc2bf012e04ac55982991d02287a14cc12b15660afc04b82990e4a287a14ccab30b36287a095c097129e04ac2548097057e0a6439287850d2e15fc39c846307da196455f8937157a147c65f82e51342074c0ca8d990e421cac39686b10b3207a41ab867e8d2f025c25482bf02560a6439286970f0b2ae45aa857f16a6255438f89be8e4b000430984e509aa1fcc3248db3203a1d2c8ff8661080610141ee8cfb0e4a19b40a38f710c620e7418f9075062d1d2e0a68119080a2102330c4d523fe451425e4299825612a404b82bf0b3626f42bf82990cc21ce632c8ab48cc34b2432c8ab1126e2af46c687851b310a6659d8b1f21c62d4c1f68c790e961ca451087011f3a118442c412b89520afc04b8abb0e2a233c55d861309aa4b5c2cd8e810fe640742d58b5d167a11845ad83ed0a4218340ad80d1081a1bfc37c87030e721984349812b0532165252fc3ed08c63a3234bc65915622ad455f869722150afe04b82bf0e26135480e8ccb0fe2127a4dec5bb06d24a5c826818b0bde26e61058f94857f0afc59a494f89c640743f848d1859e01bc05185de919b398c2bb42bf857e1c4a463c5bb1e0219142f885ef0c3e12ec7cf91e4857f12a404b84d5203a1fc415f91468fe3187495692f8857f135480e859b057e187c24f87f2857f1d9415f8ab115822ad43f88abc857f195c5a08a2916d20fb415282be8ecb268432b89c48b3716ec26a87ed0b363c042f8861f23ca3e7c8ff46d384461b4c30887648f1b09748fc46d384460a0474b42bf8a3e074c15f44ab99fa44a2254ca850f1a025c2548a7b14ce29f459280010c26139426a83dd0fe636cc34a904b19f64ce42308a89028e29fc7b883ed21b20e72254ca6714fa2c9430992d70fe616ec230848f1512442c53f44759dba42ec6cc409788ea025c53e8b2f1566253c463857f1662184c4dc815b051608646cc871f0e562ccc3698f9505460b12110c51d0441025e04b847516522cac25484ab15724c6445844ab8afe164c1f786bb022a232c32c89bf1b321c7c3908b551d1616ec85484aa919719644aa46bb8cb22332338c51d0446183c0d48e8521563b9a2c9c65916a50886111860f1d8a3d7a04bc0011672088423a8d570afe184c8f183dd0b261aec55b89bd11962d244a9851d0e3e06549948b4b00be16ec04b8a811f2a0e7466385df02aa0c5c9598671023a00ec61546bb8afe1aec7ce846111a2268455e8937116236643c287f491a30fbc52f8b511646) (ReplayFast.packedGroup 6 0x16c40d54b53900a358c5a9800291d307440f4489f913e2262419c8e902b620cc5804ee585b6106a33ec4e90cf9395e2fc8e569c8b18747224a878a462a1a466c5ef11991f7e30e87de9d8b4c348974e9b82f63b1216fc3b905bd36ce2f98db29b3f2cfc6cf42d585aa4cda274c61d09d12d8604b8b6081bf0fe487f40418082037a088c05102210b6616c8e9a8e6f183c39b4113808a044a76ec5ad1f913b2e10b92bc9d8b002c8d348e9917a0584474489f82c2227a75ec64f16893aee23e92f69cb717e41198e5a93ef26641b9808d1f2227da6d9c5f91b6647fa4ddc08d1375280e2fd8757082e280a758ce4f1fed28b61758a2c9d2f0fd47fa90c901aa2cca534ca6913453a4e24883e31b2a2fa4288931b1e092d0e17e84a08a5b14b4851446d81024d3a233c46d1686119c59b4e8f9fc20ff45994b838c52118420e8b4e88db11b423c8b829d0b4b7c1504e818bf2396e87f8e57844e1e8c9468a1695af4d0c56b4a3789aa1f5c8f04283a27e0a0c51b4e4f860a0bcc3d184631aa9393620d842307f21e8a5d0c48317413836210819f1c19391624687de9c8703c48fe83fb08392fa62488f871f120fdc5f48db905e60dca71ec01d06e52b465688ae49c63043c0964a6185fa0e72500c1510c911da6275876892bf28045304887910e244c030895e948b18045224a91860a0bcc50b4a35946a2b541528a909c4b45fc4da4e23803a0ffc7984e1d8bf208a47984287a30e252c1438a1a8ecf04543b34ad1934a29ac9418ae094d329a49418ad09c37195c3278a1a8b33088c2cc4a458c0618145224d8d80c23632376c6ed07151b4e26886d2978319545e04d838bde360a706c19d08c536e64cc8f7e9b67135495786489b3f13743694c05814a30126c8c28f238926b64d68b0d250629c26c7c9ad161a074c5384d8d81a22f526c5c03901b136261888e1e8a8f151c5464d838bea13547fc87ec9ab7195c694c655135533f6321851499bb479c78c8ccf8b9a0dc205fc0bf01b132de0638274985f21f44968115127d2d560928bf2956f100455b42af855e171c81943e585f60f925a9c5270a521e8a575c5ef0bee17d496780bb01de022c0a88aea87cb148c18783e4968b195c7e8874890ab02341e088549683135c28a4b3f87ea121c9354b3d87ce0f5479a4b3b8a4a4572594cfdb22c21692592c5bd20692bae29481b923612ade31291d29563056c4754a8d882617ea545c4a90a4e287a27ad08709e92a1e2938e5695070f841e8809094ff2c2c56e88bd15d626b45868a710ff614840e98d5b0dfd29660778274923b2bb45898acf15be29cc48e8af8944b39fc05f498f8c3e0ac44c7469b8cae1a6a511c291051e250a510c01f001a068250ec3f508bd27de07083b9133126fe0c585a69377219490c80e093330fdc06e44f380f201f4279495985620abc1e9495387ee17ea1f2c46315110f4e1e983e5012112f69498406880b100c20283731eae12f23c2c00d0f092546327892f8cae252a48ec6030ea11e8e06b87a2870f0e1c04848cf872a36e41cc48cd8bea15c422f48cba45a107244dce890a3121068648487062a3d1a40ec3b1257102f605e811e8fbf136c5ab47db89a234a23d1c0d500411d9605d82768ebb3eb48ce474b90b217ea38ac3ff16651c3605e80d88e0f025c338911a8da70fd436946e5890e3d1a369cff5090e393a365c64f0bd91af60ca86c68d770dbc2d144c78992131c2658b3a8ce3193c04b85ed8cae2b0a2c9c593140e164c9558a668b272a341528d9f145513fe4668f6a88eb088c133c1d309fd08867ea81da81c73d343984097812e099c309822101c60fdc37292d91f3a0a4c112848b104215fc06a80ef259d038e13380970442038c3868f9d091615fc2c985ed14ce2ad455b8abd126e2ae44d08475116117b63388b248b27184c2dd8cf71f2a331c15882af185d088638682670c26025c11083f70dca4bbc96c80f30afe08742c98abd126e281c89989a1035206546c44593812e099c309822125de15fc38680e30dca4b642c985ed137a19c64658659137e2d4c38f8b548bdb099c30980e3012e088437285ed25de03cc27283f702ce1aec42088cb097e47cc95d858f0bf608cc36545ed83f616ec7ca82b300f608148b385de8b2703cc5338a8313ee24bc4cc8a7f032a08640b080e51b064b446c5422184ce038c3868b290bda1c1c11086bb156e164c50345ed84ce025c89a848b2581088659487070d76088432c8b53168a19c451040e3812e099c2498f9d0e1a099c04b857f0e2a200c13485ed01c608844588ab7157a19c450345ed8bda1384401849307ba26dc28c85bb1efa177a071c2670e1a025c249857f0e2a394c40182690d7a088411e8267012e124c729827d0afe09a4071842307d60b94369874b032a086480086c70e422cfc35c92ec844321fc4a9811504411d2e44d8a25123a287452c8cb88e2b299c4fb892f133232dc543470d95761c5413380970926394c1498267012e124c55d881d119d1c1e80e89bb1d491b962738695029a0382365c65919f9164e08a85930ce20882362c4ef03f5164e2c98abc8ce3045498b867107e22ad2110c937123a25444ac83f104411af630985bb1f2a331c0aa82b304161f6a35dc6bb116117b666385d725e517960e98daa8b33074c3724503822a0fc436244ff86b2))) (q (q (ReplayFast.packedGroup 6 0x243c48988790fde241a2b4cce10ad240c2582c64f12b52ad62a48ad083cb2ad40e281e4956b2ad46fe8cef1c2d2bee8318c7495db328c573cc77038a324a56bc8f917322ab41e58bba95a343ec18b49cd803a003406c49c986562e4a2b4c5691e99266e4cd89cd11223a544e44acb98be319c2c88c5495933174630833718b513265648c74898f131c26492fd16b12b26637833718e12ad677f8a75992e164463e4a7398d231ca537c0fb049630f2534c46f13bd289e237896e941325bc4c484cb12e926c6240846f174926be650833b1939269e7d08fc5198d265e072896e925b2e040728a40923747e448cd2130c9120d64b0835912e91fbe06887cd85d62f7c80947b583a627523d3c8f3154a296c1e58bb28c233e641f686110446289a3b1c03924c2007406c47598ac2465237bc3e3106a4cec7be46df8c3e1fca36ad22b06f21a8498d8cfa8da7000c1848de1106e00cc035807d014a0de473c414188360f8c8fb93352676050222bc4570dc91aa62388ac68d4b11c457343bb931e187c26a87ed1eaa0eec1b98661003a0462333c61f0fd916be1ee835f199504461fb811105a612fa2cbcfa701722a22266c6010c062bb222ccf7f168621921efcacb05de2b6a1d4c48308fa2b6a190cecf00d60f7c28c42cb8422191a150c33307290a6e3da824285130ff430e845884af2b1404c8ac884ab0c24706421b833e00020f2cc9f194e164463f41cd86b2309a0e5c33306a906ae8938ad683270c24432411187ee4614070410b8222042c23e8fb30326042c2418657022218a458282690f85064e08584711ac60446085811108e2121424186570f9a28345038a111c8a386a088c6570326042c23e848315b618a489f828908c21a743a9861d09b6019c89a91fb0fe6332c08841938cae064c0858483090a11c498581ab04d2133436541ab8b0e2ad20c9c6570216121423882890c52193c33881931b2a47dc0a48f2926361ce40d586e504d23c7c369906f0fee2d1456a8359052a34d20d5c461116e269c57984d5136e2b9c1ba8ac706b201845f5419382161214338847109060a2423086290f7e2ba430e913507ea3c7c56582cb15ea0dd41ac89ab14de08840e982951c0d06461778df682230a541ba83a88217042c8ef865702160a24302862b0eb61bec36188c114ea044457087fb0fea2bbc57d86d52356043c327921722462c6a088c191021629d411189b11182251c14486050c561d6435c875b0d8618a414a8193022244c412b82550c9e06a41518b1b1d4a2c4a0c9c10b0da9064608589b11182251c14486050c561d6c37d8723161a40040ca86550a760b9458285e703221b943f78ae08323042c4d88947161a065414486050c561d6c391853b0bce36645898a7504461d6438286b922622bbc12a84350c9e0a8c26189191635042e32b810b1132246c148898d0caa28440c88a1313ea074c70d8579142a1804290862b0eb61d8435486fb0e761b7c2ca85ab0ea628343fd8a0b0326085c2ef858707861bdc503419383a607940f3818f00c22d4c5044191832a34ec70d87270ec218ac3008e6d00ce2852091c15d1355043629187e08217195c14d8579021a0a24302862b0eb61bec14d85971a521d843998ded02461b0c0858ad101a21fd4327840d15fe389453c85eb1d09043614d85971a5215e408584db0c3a1d4c0fd91510bae2282085c2890c0a18ac3ad86fb0ec6199c14d85971a521d843998ded0246042c4d089a501a21fd43fd8411021a26a44d382e702ae134467d89a2824718a414a82890536165c69487a70c0a18ac3b087331bda1d6435c875b0d8624b408885790215044624386e504d248dc7908a6900c234e2085c29b0b2e1e9c30282890c561d843998d291bda1d8c33387590d721a943ad86c3022248cc5398aed0446039415081090246042a088c6050a4206ac0d490cf0ab616bc022899706420c940e681cb14da086c0c8819303ba088c08882a0932f299c899822304ad24b64cb82231622269c0728257035215e44d747a78c521814144862b0ec21ccc6948ded0eb61bec361879f120224b449d87f50ff624fc49e895109aa1f7c2bc87a6925b24b4111928303a60a844a5810f19ea30ba6f6c8b110fa37b42bc88be9bdb14840d490cf22f6156c2d588c5064a1d4c45b4d29851218a414a8d290946328a694c2890c520a545f986050c5636ec3b087330d4a34a432a8ded159601842bc8b030a42433c0e685ab042e177c1678be49bdb2d4c0c78579039606a45814dbb8caa25026c7c2fb142d2c462438ca2935b10cc8fd85de8b2f161c14d43a992762b7c77381a91bf10a6e302862907524cf4315875b0d86165c32b88bd14e2363c4d6822305360a8458882a3021e045457b91ff09aa3bf2413c1a91b75165e76883a98cae1814144862b0eb61c8c39d8d3b20220b9432a8f1907523c446f383dd24560d5c89685970b56177c75c80a30c9e3df40358e2519f6478441343a98c0a0a24315875b0e4634ec31482950caa3c6480882e50dca3c343388ded07ba48ac73183a919393c36372931e9bdb19c47868ded032a268a78cc9ab032a2502788cf11032a269425589a29e2324ec25589389e1b24e46f689369ddf03445ef4eed83a616b486a4a25944a0362773cac506b22b6270ec5f31c3929a65348ad49ac7195c57741ab8a42) (ReplayFast.packedGroup 6 0x29045cc89d50b6e2a5271ecb8f05de1aca165c53f1f7a14745e741bf837e4b2c1654ce582ce26cc4618a1915a62bc47cb806119c933b674281671fae3ec40308ced20aa196408a8aa0975b166c202877921664782202c4d52636101433084b91c7a3d5a14fcd8d02b639b45d68b8513aa2db454a910506b20454030829e8ea339b445188f711aa23cc47188ad11ce183c23487509cdb03445ea903f00c239b283ac06117b541ce4d988c314322b4c5788a7715fa11d458c47d78a161f5a6c6c9b311862b4c6c68ae297d323cc5878a5b17663de455249bb90ca13545f489baa0df17c48ff5063972211dc5df406d80da4a9c28c49bb93760e22422c8450a2941667258e610c8d0cfe19f8c78a0a72efc5e28b8d21163a32825c4a3154e468a72ace550fad41260a38648a08b21947bf83510941383e86e89e28c9b075473e808b011e173c707864ca07f26cc4ce8993112a3de44f1503980f204622e6c00d0016173c2e681d506e216a2818c401089a1a7c32449198f1a2462816c11d029a43a2815ce7d04160acc00f933286d70dac2e685a2a0533c943225027882e17ea6b0c1e11ac11b3e3ab86ce841b17e42f9820d05a636cc1b8921f011a07ea6f6c371243e37b280fca830729404e81588cea01f1b7c4db5009931e21a2802c06b01463ea27e3c64f0cae3f1a1d4c65707513fe61f1924e87bf18a432a86570d66336c57483df1fce2c0a459c8a7116e230445988b5117a1d4445c47cd819e1f327f4c6290c9e195c3fb87c306b22b523e6c7ab0d661f3466d4fe5965e1692171cb5b05c53f862fa87a5239a3d9477584ba8f4b1e9481e84ba8d772c4402d87fd0d7600821d7c5bb075e1d342ef85ef236e47927e4c5bb07ba0f445b091e50bde3e54816864496c339bc73e808b09de3c021d7c74d075e2d8253ec0d501ae00843ab8a7c9ac7358c3d143bd8a3214441aa83bd1e093f1e23e8ae49f8311340d84fb3931e4c0a522ca4522b93e668868f3091270584449489985ee30d444c839a948b43cc8494a0199e23e6244cd27b07290a0e31482828397072c1ca428989c618741448a0103f51fee97c84890fe10c762dd861d1f6a0c723a6c5bb063906ae522862b0eb61bec0d58657114e29ac3fd8a6c83571bec522865703563ecc28e874d141e22643fa8a0a9f672be456f87f5117d160e26a85829127056c4494fb182c2056c4774a578dca1a724feca5713fa47b275aceb51f2e05844774fa9a2d6361a7cfc3e309223cc27ccc7fd12a53e5e75a88c29bcb0f64530478785de1e1c6f24c43807200c494440fd988603f46104f93a31e11c42394f8f883221e27c5cf831cd2168a1e0c3c109ed3dd6295865b0ade16927b8c5f50be2313c2bb83bd26360ec428a4f6d8a5613fa7afcb9117662a94479904f161d3d3e5d780e514c93d1e6188bec898f131c65949bf9f0626fc525c01f14950406601810118853d16595824290f3273443c4f31a676058c28c4e9181ae3a4253ec0d714f91d8e24987629e5f0adc1984f1999523c646584d8f861e363a78ec0ff0a1e391278cc33919553c4655281d313d53a3e7478420937741bc90189bb0b1d0216653808518a13c36056809099eb4cc46104aa38a3a155c7cb853a8f6b2e643da8a948a6314c494d8cf494af2a8c58482a514ad292e2988e1688e7292c94f82ab08e629b277fcb150ca62f4277ec6cb223117b62f6864f2231092e27d824b09910b8e1b782e28d1304543444ef99df23bf45c84a9d97da194c4d9806115a527e68c7847905532a748aa82a7055227e25b0c5ef1c2d2aee5b0865315753bf617382eb16ed3be617482eb16d93b9e3e381d30fd503fe65880ff19313ad60ae815b160d3a462318eb09d1f17d463d84629d0b39b446a40ff81fe308273cd029133139b65478a3316e63de45694e459932310c07d8c20937f0cb481c8f83011e26fa2f6c5ed16d5385e8b985a29c1b29ec8b9921c9bdb17343254d6386de266269ad0b906a90f2e52a88ef07962ec23d3c7a7172134a646e8b85152a2db49908b80975b27c447c8bcb175a2e648028b7a99eb0d9c2d44cefa10612ea657cb9508ee2f0a5cfcb9f253a48bc2628bae96df11c42418b6e8c17182c0d48edc98fb26c427d4a739bb231f20f2c1e514e5327e2a4858c992f2d6427d40b98c4202e42bb4b43992e2d0c0e28ca1067a326a64bcc9319220cf46454c8f888217ea641ce8f23591f463e8801d06ed2b4620c91e88ee3183c0d48770906b20d44c3481780762b4219bc3371951153e40b854e98fb14ac38a4c0b88f625a240bc2c901ea205a3b8c3591db91c563b887150041205e40b8c0a98eb14ac3f04c73a27a11ec4ea4c69911225fc4ba891512c2261c633c06106b2320a62fc01d062d19ce242848112f5066e01381e31df219cc0cd4aeb8a462baa62ac4f70a2930be1de8514843706742a4821a984b16e44a64997932e24a2611c5290a950cde6558337195d2fae7488370959706dc95f91e694eb29d40e38aca8497092c2a7c54f184529d653a8c8e97bf3ad44f949b185921dfc07d854f8a9e30923d6c9b10f592d6626481c5168b323464883371915289e2428a26936341fc4d84b4398ea0cf46374b1b9aa6479c2c640e781ce2c42516ca2d145d2c462d285a700ba1ff2586cc7720a6318a489c039017d21e601c83168fdf)) (q (ReplayFast.packedGroup 6 0xe3424f851926763cc42dd8f7d1b0d101665d8255019e48e42cd887b09aa10145d680c10ef228c406b824115a215ca43dc10b22ae3a148398475207e460c74a82191bda10cc8dc8d7503a621ec4564d759a3635d47034ded9c2a349c6bac35913c1166e12a85250b362e8c8f2902b1e02487c1209270997708f412a4bc18c561d6c39181951b3234ec5e04ba1974206544ecc48308e227624f6c48308e225b22e2c5c512f527a60578d7485972aa44568a8f197629da0b8c19502e20b2a4f0c8e700c22dca4edc47113b5273e391870f139e40444f649cf93d2273c4f08ddd13b5365e18d8d4482e336640b84a37821628dc5554d7582161acc5ba8cdb098a088e11189b29a7305a42a4839c9a5309fc929447588ea245268cc8f712912fce3598aab19b62dd451b822394322c545788a770446183c28e8e411b3128de32c8aa1146e2f125e7c1bb036e061c8f24ba38b763cb42d185ef13710fa65c9871286db16ec29291e70f162d841b683e8972b30c45f94b75821641aa1f4c07b237a161c1f44b619cde427c0ea44c5821613125a3c6c7262128de5e1871f177d02be2dd858d07b2177c7248eb909de3c0410280ae8d1328cc08590730d1219642814a338b761d342f791e50b4640ac78083b923e213bc00f808b03a9279e28f819504321b1c65c8a8e898b13147eb93110cb22ec44c9ca5512ae2f0a262c97512f625bc26288f688eb25d44c3888912de24a4499847512c1227e44f8aac91ef25d44b4888912524c1449948a5a13e46a40dd82669147239c46a88e3115a23dc45188f9220a0d6430689e684cf1aec10c84b710f62294111889f0b6e4c5413348a5945228cc5248a4f14c60b9c2328766913f2eec4ab8bce90f72aa45028a9f151e2ab40d4835900c237d465f8d188d772454273c99313de267444a895713c512de5c28a41172a25a44ab8a9488b340ac6f6429f91ce23e46ee88e284ab2d1c14f82950486063c12a8167096e139c08591571daa1aec22c849d00262d8235dc10b208a38f2273d29302ce0d742dd89bd118e3124273811901ce3edc24e8013113e049443d40e7a526039a25bc24304aa059c0ce819f214612740098ec9231a16ec46386bb242612dc452425589aa095494989bb07ba33ec51b8f5720dd26ee2cd89bb175909563bc84d5166a12e45ba8255173b161c24f4b758b3610145d6858f07aa478244fc1671a7237ec6ba8dc9218a04a444f81a911d52dbe2a48864968f01d403f8d9702c60a546914b219a522e624f3c5210b31140e28189e695332e8432a8b211a761c843968b6f08e2276454c8d4517392c862388ba28a072e945508bb1178a23bc2818b748b8b25d44b7892911122d1c499429f852a090c14f81670b8a12740098b211d93042c8ab8b619aea3d748484b218b760dac9498a2116421d44588c3d90b191d462ef8ec91f860e7401d8b1086d716ec0ce852523ce3de41b58b608b8b0a543a88fc90216455c8519293023e42a42c68efb1ea217141bc50a98216059c62490730d323f5a851c19d033e0004231830325013f263a885bb164209542c68f519bca0f6476485de96431d341d785ef16411d466f08a20853f0a54121829f144237843a8810b22ae428a439c587093e26da3a8c29f052a090c5108de1003a03c429391e50b0e39bc24f8f29020d0a7e14a82431f923d44854858d2156042c4398c49053e1d4447c50ab936e0d4436a50a98216429e8ab82952147161c83cc49f169e328a7a8c29504863d4494980f10b1a12448ee4fc9852a090c7e485250a66068401d80331bce0eba7e4c29504862c847bcc3af1f9247948de8e6e9ea30a5410dc21b04853bf65c682ef16e920a606b88289b8f0d646e34e95955a1c2c47c8f791775380e54d90b5140934161fb845919e2410c3d14b0195ea22ec56d8b011a0a1fd2538c83315ee22f45388e9515b92f2657a877515b5253e4a7839897533bf4329832515e1296e7018b6a837f089c0df8e8090e721cc57147dda18e233a379cb0f154a2f245c88a5b17522f2c7a8860f04461bca0dfc1bf0fb9418e36a8de70b7641046c3806a9ceb1b3c2a547a7961e41e43d346c99326267444a89b3138a27544ef89e3054a39d408a86c89ebf418c7af509d86f21a8498e432189223e3417e849106424a2284dc5f7142e0c342a55097963223e45568bbb209e2e624dcd059137240a2849c7531e66136c2e382b3028e33ea7aec013093a3d747d892eb1fad1de63f984d50ef217c40d881430975424646180d115c538f60098e3c86e703741b9909b011a3e4425d508b864a2a8a843d1250d393e667cc8510a107219c174911a902b3be440a4beb97d6385a83fc48b1ca515ce2b9854b00b212c2133c267155140a62dd90291f2941e655282a514b538f671e82cb0e521acc3808e7324993c467888bca975341e452d4ba796ee2f2c55288f314b62ecc4f58475174d099e47b8ba9176e2de413389eea0f32f2c55285b713d534a65ca85211a510b8e17180209cab059472a468996ee2a944798a5b177e2ecc4f580610d1141de4fb8c35133139b630f82751dd619220cbc8710f221fac3e38831032e2142676d07319da40fa667cb11199e16a266ccba71ebe11a45c847dd9b2e498c3c887eb19b21f725c0d2c303f521ce5208b8517022e545c88a951cda441411188729cdb) (ReplayFast.packedGroup 6 0x2b4c8608ae2898b25a448a888912c220d44bf806105de34fa253c2e7064a34f2202cad316320d6457e43cb82fe3d4a1bacb8d177e2f145d28efd222905c66cb817086d72dec5cc8bcb1776499c85b42cb86d62a3c54a8a9f154a315c5564223928a24ec49c89431b22088a0afc06106b2330203bc077035e01dc0af80670b323a9480e84eb0566082c6a9810b0546130c30e820d0d660b2c1e542238c0212aa0afc59900ee1874272810b06020dd484981670446057c165c10b22ae0a5481682ca82bf455c14a8a77115a17140af80d103764adc6ac437589ca042c8ab829500ee1874816913506ea10140b38572880b139403b913506ea042c8ab82950b3218743a98f3309b61d548fd80790c1e042c81689b900de131420284e703a6381c6d48d1b1c12129c4f0460f951e2aa44998a05153e2ab40d483591bf1139603b861d20523d842dd84e5040a082c8f38b110bbd166603b859909c640743fd459980ee187481682690b324074752857909d60a54159820b1aa6042c8ab8cdb1556083416585eb92f62c1c5e2819504322d1a2f2c60f0352206c6cc45b7906a25d44c38915022a17922ccc07707ea187410e902d04d20a540b385991e3e26e42db810b22ae088c16585c594ee2aa44998a05115a057c41345b78b762c6a2ccc07704d2059c14a83f50c3a40b4272810b0fa2455c2b9c223059615ca2c7cfd5138115ce53b8a8f115a2a7c556815f1b8d0b2e5eb81670596366c08a905089cb18743a644c5930624a4499898712d225d441a89150c1e14841f78598896f2a545478e8d154911665768231161901de22c80770c3626e46a98579096e1acc2c0810b19b61a0c38382eb0f56404428f8ce30e4217ac1f686c11c0629244ef85b715e112de752901d0c3626e46a9810b0af20a8c26184d50f4e346425b85811e761c1c26284e5032a086469d86c70e522a6c54a87010db913964ea82eb0d9113165718e0119c512de56b870a890717d459a854a88b3120c03b8ea50af240740aa861b256a0acc0478205096e13bc96c829522ae484c8a08458896f01dc30d901d09aa40b4752815505660814047807b256a498c2bc85c109060a548ab891b1f3e313c24c914114424a4c0bf8b4b21ee008224cc933111225d44cb81151afd120e08580770c3626e46a9419192c225d44bf8987032225a21b5ca9b155a2a945508a9514be2a3a0dfc483037d0c0625b8ae28447088c55042cb82be3e5a111cb07176225ec4c988ee841b4c4453b41bf88e22382060c6550cae250203bc0c100ee17e4165820d0216088c0df836523ae395c5f941bf80ee17cc06082cb041a088c08589e91caa08dc0df4223841a042c16580c100ee17cc6d991e307ba355c4db8237204a11843eb8e8100be33ec379822309861aec84b88f70a3e4ca2165c0c100ee17cc165820d02160c042728bf3021608a42fc92150b1e08cc8ab836a86030b2c06086888597030403b8db3041a042c5d3907308ea1aec202821904ab065436382ca818301dc060823504a9064e0c986d284ab08a411385f70be617e42a5830d05f229ec50b8e6500b201fc6ab84bf0d89030603b8235018201dc11485f70bf22a0412a854b060248541b6c2d318210c0608584c520e5095608585f70a96363c6788196818301dc1148db3023e0304118823918920834085819708ea41cc25484e71bc20c042c388a3169e127c6d7420d950201da060c0771b6617dc060810b032e11d4839858709ce152c6c788a5114503062fb820d24e102f692c8d8f24e101de06080bd00ee0db424c822304aa26f451b8b7484ab01dc1b682551976030405e84990ae6088e587894904462b8a2b9d0651a520daa24cc10b137a0f7a1b6c077017a030465d8255019e0c840858b750ae60db41b28587065e34a424c86830ae6042c71586590e262f0c1928ba48b37277c19289c48ae7042c5838a19162a2bc453b8ae30c222c621b6c10b16ea34a4085923916ea3f5c1b68219171e19640308a551786349c0d484331a250db60858aaa864326f41b64077817a030465d825523fa059c19080771daa455c555836b137a090422c8a37032a3e5c6da4459a2ae059c86289971b090dae555816723fa48e45c78ce51fae3ec40308d0280ef095465d80c1017a0c848fe80d701aa042c2dd8bcf118e280407386410cae19547688941135628440ca80768643059c8fe8cf101ae035425882410b0e2d4c2a58ad1020d02f60608321017a27a434440bd8642030412a80cf017a0dac08585870d0641543598e990df21c0c7458693098a2c1c4618e9f14ed10160858a631632227c47c436b8a4a2e8c1b5927123ca0e348de92b703a902f606080bd04a90c860608cbb04aa02f41208b53015e042c8ab858d05fa0f646f28efb20820ccc2ef835523f611848a085c4817b02f406792391466042c67640c1880a095419084d508b213540608bad01b2310c2c64459a3ee1632190c40504aa0c844e6858d08b242ac1f185bb1886177c83183510ded116665d832104aa4adc4e680cf24720ebc43d4321880a095406b84590642163222cccbb080a0954067923910f61d3467b85bb174617c42f7858d1d2216947fb801f08b112de25b88dc89cf139c4d9440584aa10141208b53256e15cc43984d50ef2030424f80d907ae0bfc7e5457396a614949388e1705fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19120bfc0af063212741fd841307ee0fe403b86c5104209f42fa818b02fe0ddc262c4610942187c1a984b719b6140c2a885cd0c8a16ac26245cd8dee01bc05a455193a22de45bd896115a61c7c54744c5841a196457888c3162a2b4c58c855115f912de6ad86550cae3b442668bc112810c6605786c5063207d424f83510fa512ce77b86ce863301dc0c580af1042187c2fa898f049a0abc11291e30d8a26ec08d83192166127c8cf91e504fa11841f58351096e101c00f8019001a12ca25bc077131e02bc4dd811b0c3e478c8cf85f503164794157824d104209f41f582250036005400484b383720244038827b0966085c79f877889671d5405685ab02ae12cc2628d8d1642336484b8e8d096e266c38f8b7889671c4c32b8a7f0a3a247218cc6c503eb12442c6417f8b4a173466740af80ee12cc057817f0476209a0bfc077015e1a2420e88210eb21a2403b86df044a187c2fd80af0a5626dc0fa40af83ea12cc03b82250c3e17ec18c817f1442068429a80330076379c057431980ee089430f85fb096607d4344841d0632174c0c58013015e39fc0b386f91d7203bc8d146f98026059c58690c50df236dc6df81dd1b8102be4de80ae8ba701dc36f898f03620abc4db8d570cfe0f4a18cc0770c3e3a848b086f283eb0c6480e84b30d1207d420e85d30026059c9498eeb2345209e1129293247a209c1358e6c8ba70c642e880770ba6263c1128fa7096607d4344841d24be410c0d0800701220f9c2c088739392025a413c2250c3e17ec11d92d283eb01dc18c8689104210740fa875982ce004c3ac8ea490371bdc277821f01062aca3c6c07100de002481c41f58d1201dc20e8821044a187c2fd83190a5612cc0c586df131e174c2e79291036219fc752825b0b020c445a781f4863312cc18c80770c3e089494982af1fa60ebe11d919c863301dc112861f0bf612cc3c683af0a6a003418c43af80160c6625983af0d1201dc20e82250c3e17ec3c683190b1a01c441082af244a004c0c580770c3e089440d85dd1c9234d240dcd11161a4cba18cc7570632002c29a478d80ee1a241d78821083a004c0b3861f1f2a1d663c691a2875f1a242598077044a187c2fd86df0eb205fc1d747598d1201dc4c786df0966089430f85fb104206c4157874d0cfe39fc0778755244a411a3aac5df0d430f8c2c6468980ee089430f85fb0d121d54750856f0eb2191a344c68900ee1a8424e898f093e12cc112861f0bf61f4c29585d31f4e17441eb83952512427439c91e08fa70f5c03b898f0c3e08941ca91d925120abc8f180910e72028c8f083d3218e177a3aac6a10eaa1f462c0849e8eab01dc30f875502fe1a8424e82250bf6360c25983af94420ebc29a47558d42127c2c080770d421274112861f0bf6360c25990b30e9a39fc36e87550f4f4ac467e88d08eab01dc11286a1093a187c2fd84b31b0611843a68e7f0dba460c859902d0d121d5432285df0a16085c3bcc77919b2425c2628255016a30c444847798cae133461888b28eab1a2435080770c3e089424e84b308c217ec6c1882104fa42cc3a691830a36062c2d585d90c8614540ab871319b23cec0c890971b1a2c84746899b13ce2352389c65714fe1334315875b0e4614ec3858195016a268a385cbdd0df11a2635086888df3240432b89148def01e483e46f380ee35ec41046dd8c3e09ec77186488d431a843e984a08c9b193483546a1896601dc30f82250922108436e88210d42096c75090330adf15bc8b046dd82fe00ec0d046a1896601dc30f82250eae0b944c7858d0ac63db42e985d12036199c28586a10aea40b42ef82172376087c051894f0dba30c4379865711e6225430788ad0d8e23e2379c88d114e230435e88bc8dbb31a4326c6571286240443e8939127e319c4a344b380ee089430f85fb1f4a14a49a38077044a187c2fd85450c9a01dc112861f096610740098fa50a6e062c12286dd0056161c9528013161a17741f4402b82ce43146af8db71b7a00ac6df46dd80ee089430f880e8c9b12cc03b82250c3e17ec2948fa5083a19348b086c9a32a191a326c54500ee263c36f85270a4a062c0d886a1055e26dc2e7864c8cff46ec7be867f0a3119362a18587169e1eec0facb0d03e9173e95882cf0a3107d66888797120a241c48187251c6900ae0fa802b00c917263f4819689ff195c48044b380ee089430f85fb0a86151451f8b9c8317062c190c0770c3e41620c5c65b00ee187c11285cf0bea062c0be8e6f1cfa022c662418b8d9201dc2e7832109fe0abc4de88c70b7612cc0c544ff80ee173c2fa865b0c3e193400d801f080e108c03b861f0dba17244a6834909fd1b7603b861f0b1a3e343a6432180ee1b242e7861f0dba1fcc1fb83208dbb17d403b861f044a193400d8e75100a1d32364c0770b9e1b241fb849d131e199c26a859f1ea91b2603b85cf0d9217d432d861f0c9a006c00f840700ee187c36985c9129a0d3c27f46d380ee187c2c68491015e1d32364c05b00ee187c362817d166a1932362c5f50a96104c344c351093d173e30f921b2446173c8194683851e471a320c43908960d5230dc9ed12de11ac4bd46119112258403089148c1f22540ca88f28b8b31c40e08c8c8b33175c056886887a716ec2ef83d30b1915ce5bb8bb306b22f2a275c195161d139e5428d3a89cb) (ReplayFast.packedGroup 6 0xc168c5854b07d60b941824365a50e18ac3008b13159e48cc4a283591fe637ca182c6fb0e1e102c12b8ad914d622d46988ae0832708945458193143d0ac6586802a851b12242c641938c3e4c04074811d056209ea0bfc01300ee0fd4112901921e610842a1858c8027004c1208077055e004c30f82250326273495b817f037207546a985610b0217ec24f8b4f1cb21fcc0fac5790b021f3404b417f851a004c0c992b700ee187c112817f00ee1274009861f044a1be475c81f4853f150c489428d802601dc30f8225131e07d6127823d04ed072e49d89431272004443e41b1a09e22520cbca8f06b22a7a0c9c077055e004c30f822501aa035c0c98b53047a226491e8e6d0cb60ac4135819703624074682881a836301dc112861f01ae226411e82af259e06e420a83f7082e005c40d8a831e86072c439419780ee089430f88991aae00840d9818703ea254c8f289b68327004c06b80d500ee0abc30f8225032641dc0d8901d1d4a17043c282b1053e06cc059825b0f46399402b807509de087c7cf87b9032e177c40c85091946344414684fe8363004c03b82250c3e064c83b80d5055e0a7c0dc8017003e3a8420a8417184648e40d88167060a0ac440d83190c890d4e48a828b13650c662ec8598860b089411e8e6c83630abc30f8225131e478c0d890b90e4a4cd4439429f80ee089430f801301aa08f48ce424d88e217ea0cdc5c90961064e06b80d514021d320bfc1d51cfa05fc13d418b8a4a244c938417f8116093a057c7b90cae065a009c19b02fe02bc2fa818b00ee187c11282af23ca403c009901d1d4a170418c8eb7056216040d986f31036254c1b2857903423aa4019839a802701dc0578193002506fe0b391a283270abc2fa861f044a0fe2009c19b015e17d40c591e500ee05fc80781930026059c41081bf2345064e0c9819b02fe3e342c6419380ee02bc2fa82af0c3e08941fc8192837f187c126815304ba21820c9c0af0bea062c8f2819b00ee05fc80781930b0e059c157861f044a20842a5830d037e098482541bf8bea063437c91bb043e17645ad86f70c89066e057819b02fe17d403b861f037e3a94158824d060a0a7c0b3801323450c662e0901d0eee160426f429f82fe02bc03b86df06a60a7a182c07703363a94158901d055e02bc30f83f71036066c0df817f08460a7c2c090fc853f170405786f30b023dc20dfc5790337066c18c81bf015e17d40c591e507d6004c1ef83750cb22c3c58c909109c906fe18c819b00ee05fc05785f50316187c11283f707f60abc8f281bf031e31247e9875d04fa0a7c54c8cdb0a0611ac925429f823e059c09284b717ad06fe05785f5031647941fb83fb023e0c640cd816702fe108c790829f0c360ebc0df8cdb0a0606542358c2b11c506fe5d08c2b037d0a7e0bf8319015e062c0cd83f700ee089421181670bea47942c6829f0b920c14238c18d08c50ebe4ec90808633066c0bf80af06320ebc59a87e91a8d0ebe03b82af033602bc2fa82250c3e0c644a9801302ce05fc0c5909f03721be475c824d23450c6605785f500ee187c11283af055e0c641fccfd304761d721d7c19b02fe02bc0c583f907f633742c387ad075e172425443afa51e17d429b807702ce0894122829f031a00ac58691bb08c50a7e03b882104c2468a0cdc17f015e17d403b861f044a1b7c8f190b9053e066c25993350b190c6673a854b0b0e39c214fc17f00ee1b7c057861f23c6467c11282af0316263c18c83eb07f6173c0d8842309860b940cd84bd031e3f4c8ce827d075e11c426685510a821c84394872b1d161bbc358829f0aea309c030883520061012266c9eb16ee23cc788806117c111c626685410e423a2c23886570d4a1aa45368aef1a6222da266c47124910ebe5f783af099a15442a087211d160a7c030857593e2278c6ee89de899b15cc66643af875e195c266862b0eb61c8c2a08acd00c222f225ec19b02fe108c1728077131e06c426185cf055e062c05783190dbe208413e867f0eaa16ac2ba8bdd097a276c23889d7139637dc4ee45759a220ebc25ec9eb13e227446fb89e2875f195c4e784cd2251066e03b861f015e17d44c7824d0336067411d83ae833702bc2c3853702fe01dc4c781b10986173c30f82af03160c6436f902d0cfe066c25e8bdd098b29a44e244bd8b9e2f7489d419b9a22066c4e289f113de27444f1906d13bd066e27f8b0d037205bc6498c6317de066c6068127186d0d4e51084bc86331b7c2fa8b5f0b5105fe18c9037063201dc0bf80af06a6288494984c50aea101c2e086668aeb28842fa818b07ee104c91f86d4898b05fc1a9929314420c640578077098a101c2c183ba898b01dc4c783530c3e02bc2fa824d0632174411283f70826124495c8097203a142c2ba854e86a715e418cc0af063212741fd841307ee0fe4250817f031601dc11285870b9a0d4c1bb861f055e13147e9827d233917360c580af0bea479218cc17f015e17d40c580770632127c1a885cd14424a4c20391e50fa60eea2e6c0af02fe0c645ce43af8bea08943ae92e503710c6603b861f044a0fec248858d033a0abc0dc83ae82ff0c64250858102fd0c660bf8077015e20843e8807709223a942e0825b1ee105fe05786c503160c6424e84a102fe0d4e20983f70bea01dc30f82250da60d4c1c1839505be)) (q (ReplayFast.packedGroup 6 0x89491a82af226a40840dc8075030e4adc84f90170b0e47944108a8304c2096c8128f330e72412a021c023002601dc30f822520320fd40c3856f0d91008e0118241004601cc95b89cd008601dc009861f044a02ac5128535000e00e4018918b202e05cc05a86d5015d02d60b392350c3e163418c89590c821912057c0130ea601dc91a82af226a008c30f8073008602ac512800701220f9c11292b7139a14d480b8773006200e40eb858d0bb21234057812b016a1542095cbdd13d502be32b80af161a2f7423e89a4815f072c4a1851f128d02ae0118073008601dc0099135055e48d430f8225015606bc3b98225047a09dc07480d9000e00e480f40ab80e6008c02180af00ee27340099135055e48d430f8225047a09dc07480d9000e00e40488587154e128c19680c101560fa2060c16715da431462640af802601dc91a8f9123561d4c91c82af256e075c30f8225047a3ecc7fc836504ee11842238ad107ce1764057802b97ba00aa057c0af0522195c5ee8900815f450427d900c80e701cc03b861f0086004c1fa858f0ff644d411290190f2609a41579235004608f405782172376087c76f9085051a106c1728167063204ac060906b19b60a2c4d982551631030614880c08257059c326812b1d6a3102095c6550cae26ac76887ab032a37aa057c013015e3c7c2c640af80ee187c112823d04e6004c134816707ea406489a923524720a3420d80af0eae005c29a40af81ae0abc30f8225012229f400f831512b202b204fc90d0cb22402039c077002609a402187fb0046035c06a822520322d4c0cd404380ee004c15792350046033c30f8225025633dc2dd8fb50ea619142618043256e062c1e991b71e5a47941ab851b00e647ac1d48f5f195e41ac09b8d9880e701cc7af813d0056065483540738cae19545e44043844a406429987a2805702bc4d9402382fe01dc009861f044a008c0c7804305c200ac5108073013e0f2c1f581711ebe06460c891eb0bd611dc3594191a12e34ec39486b30e02103484886590bd602ba0b8c3a902e105ce30f89fb206209ea04fc07700264a4c91a82af063a33dc2dd8a830ea101ce03b8fb3002500ae0098077246a010c170811d004605fc0c9807502c63f8c01587eb10761e44428931910bd00ae02b878900560492021c077055e008c737818f002648d40bf861f044a1184021929314420464039809f07960ff421c86450b5605c47af9097041a139c82a81d3036226ca0b8c65714e219543d5851f1601027e230801300ee187c18e85bb1bae3cb48f2864506ae146c261809f1ebe04f629d81378d66415439083ef0cd502be0d889e2813f195c32a8b00808705fc162801300ee0b8401180130ea616ec03b81931aae02ba011c013226a01dc157817f0c3e08940d78023026e3ecc021813d06421dcc0b3809f1ebe05c455391eb07b217ac8128edf20d6141494a41718b1a0f648128edf161a41aa04fc3a906f6059c2c6833507b240941ca8edf06922c348628c931b7e36dc6ea8dd103ba07bc1d0809e827b05fc03b8821002606bc01181371f66010c0b39235226a0abc30f8cf71f2a2a0c1e9809104ba085c051858d073a01a4172834916c6116c81d81d1027a3d7c8d191eb195e31e4835872b032a444a09ec1670752468a021c013063a0c848c1804323d60ea47af85eb027a16ac46886591b1904f60c882cb06d60654089c1d309cd010e0898042826f008c0098077035e44d4157923502fe187c1128137027a128c1ec81710ee6443a0b8c3d919ee0f4c04880a306a20e7209ec753091a0f742dd87dc826f11840bf8023002606bc18e807302263d7c84b820d20d615448298659136605c457e41138caa3b443d58657135636ec28f8195160101ce246858c8047004c03b882102fe187c29b82a31f66059c0118587154e01cc7ca825d234501ce03b80131f6606bc89a82af048a0c84039902507c2087c15840739dbe0ac2011c077002606bc18e91a902fe0abc5b082a31f6600ac0118043a12e059c75a8d5f1b7e374c3da819701a2074c44a402b8b0e2a9a011c01300ee06bc1518fb3246a0474410802304ba161c0b38a870a963c845aa40238b0e01dc00988210c3e089413d90312316149c32381af063a46a40bf82af16c2427c1518537246a047432b80230f7221a2011c0770026208430f822504f640c48c5851b0c8e16ac3248fb31cd603a41d182450056059c13e863500ea024c0108023022623b403986010c561d843998559026e010c2ed82b0826f37c42ec81c11c31010e09b804280e72b3c56f8abd15f2425458140438c0218ac3b087330ab2155c02181a7055a1b3403983a1074a38ea089cd5f1b7e374c6d18dcd1b6e07dc6e88173016204f408942a3802601dc0d79135055e48d40bf82a30b0e128c3a984db07ba16ec67d873920490a8e0bf82a3058b161c25142a380ee004c0d7831d235205fc1578b6108c248d408e882104fa187c3a98f3309b616ac151825d06ca0f9c3d3851502ae0dd48c5854b07d60b941828d8d212e0ebc36882c507be06c410c89330b6e22220d8c99d036227521efd19b13c50ebe37d873b08162db45c287b51c8d0d9626d816310890c1626d831d23520abc5b084610c3e0f9c28a8e890cae0dd4182875b250e18ac1b2860116262b3c9198dde86eb12342fa867d1a91) (ReplayFast.packedGroup 6 0x3ae47be87bb209504763148525022201cc02182250026423c70b8b29027a11fc80b849f08ce2c32088c6290026254205ec38d0bae1e2a039c64f0af2042405e8629002601cc37287be80e7010c08480bd147e035c06a86290026152c11285ef096201cc03f846d204504263148013051e0a444a540bd8af20c0c17d80bd16a60424021862506062d4c3148013044a1f047fa854314050426172862900260cbc08489f70c52004c172810907ee05e479081111706043c3158f650c52004c0974109a38205e4315875b0dc63fa432b8ebd07162b5205ec0bd052215e4314801300862d4c29292710606089480c8f8b103e04244a9811d047a10648e08ca2823b18a4410904504ca18a4009817907ee2e0c315811d021e04be5f6875b0d1618a400986570d963af458b8af3025e04b419280f519d504767bf862901c24cb43378f46821349c42928b5305f60474084413f8bae13c43c5411d823e047400d808b03aa2faa084c6290026010c1128525203249c41818f8b16a6207c32b8bed0d961fdc75e8b1714f22bcc08a832519f102f63148013125d010e314807100862d4c009810b24e20b9417f864f17da386c34e86cb050e181423c862b0eb61bec8fa4071a4b2042a008c01108fa17842554043808601c432b864f0026042c34d895117da386c75e87bf050e2b544da8195017a2b9417790010e421ca4395871d0dde1ac461381e906ae07442d38d5d0b564b9c58b40bd890e173c14a8d0a80e3193c00982870cae193c009810b12a2386c75e881f0af22b2c58b81a9052a344a021c071017a0424021801303222a74329813f210e2c3a021c109017a01c402182270bf2004c0c88a9d0ca61efc09f8b0f1d62420a09ed1b7235d042603890a7008617dc6c7854a817b004c03880430452262405e813d021104fe15a918f1a1a3c846f7413d802603c40b892390f1a3c844328196817b01c40098989017a04265d78b9b14ca23ec7a7828501a23fac23487030d0e042205ec0710086089c2fc8013017a363c0ed8421247247f409f407180e2010c11385f70be6004c085813d1c2e05cc61285811cc504f60858071008608dc11385f71c2e0a542f9829b1522398c612858c80e3010c11480f1044e17cc085829524e202f417a829f093e4772021c043027a01c209fc8fb16fa27cc7a78bd300c233a2038c0b50026455c14a82b50176463c6c98f4f001201c454e8d2e827b04fc05a80130216064c0bf813c832749c40c591e90afa189a09fc04301aa02d2021c043016a04fc0c9801301e2036401c8579056a0a548c791571d82387c6c9921105de24b20c9c13f008605fe14a86830b0241e209fc043002615e409f82b5052a463c8ab81911bd105c647d8b7d13e63d3c0bf819a827f193c02180b5032605c42bc85fd13320fdc009829502161a0c6b18f750b02399c73c8707027e3c2423084fb0c561774284875b22820384361894b12561f2c49a419b80c2339a0cbcaaf11f62ef47a7817f022a35f20c9c0b501e2047c0c980cf00260ad414a8197231e455c81f8be91bd2065424c41978d060a5491c8ebd17c9064e2bc8042832305fc329894909d626ca0bfcbcd222e27ca057d1e70f1607540479034808702d40098627015e05c4021817282eb194c4c44173856a0a5409e918f22ae326209ec13d051e0a441418222827b0a5415a813d1931010e0098627015e02d40b88173213e010c006803909060dca0b9c0130c4e02bc05a818b02e3035c4a987fd20ed04f652e82a9027a193c1778a34827b29744af84731fce0aa2057c0af0257004c3df40af815e02d4095813c81831ff4060413d819e004c313858d01b227341f180391cb20ef42fd84610a3604f45f48f3b06021e1c742413d827a193c143413d83561a6a095c013015e02d431380d7025617ec3fe81379d261632095c01305aa10540a0858c815f02d40098627025602bc085907308ea427c35d91a90376228c2c382668257035c25890270a95033610c8dfe818317ec2038c19186a385a05ac295048502be2928e748157175c5c94073830e12c404081b8808712c45ae40238ac202fa009c02300ee004c021865b1aa601cc03382250ac2160480c8aa703e901ce03b80130046010c752825b04d6019c96340438086004c03b80230c3e48d4033901d0b82138c055811d0bea148c7638033006e059c6188bfa808701cc02180770046004c11280af00ce40742c08097154e128c43c80b504fa05d45c985dd018102d603b8013203a170405585f500ce3a941128aa70946328c7708e6720d102be03980770046004c4108067203a3a942e0825d0b02128c055855f20d102ae8c5844b107d01ce03b801304d2008c11290190a5e0fd463a80430a5a187c11080730f46015c02e84c12376158c2c080970b920e6c11e8419015602bc4388a7520d502be02b8485052234443cb40ab82ce450486286731b9101ce03b801304d2008c11290190a5e0fd4021852d0c3e20840d78a45205a20b487986dd0cfa097450e864300e603343f48fde80e7059c468807320d630c475a860f187501ce0b38b94808715e4011c0770046010c0bd8ead2689010e03b804300463f6c009861f044a01cc15781b9030e4adc750901723ca20841f5826104b63ccc4308439037e47ac1d48f5f20d606540c8407380ee010c0118fdb0026))) (q (q (ReplayFast.packedGroup 6 0x1c8438282ed240e140407d83438c1a0c9421b42ed8afe3a8c4d38167034a2b1c1928c46834b0abc751857f034a0ef42eb83e107a2348c79a868483fb059c75186190c6611842bf85370a821ca4370834506820f0c1e38507034a2b3c1928ac6834b15fc75189a70c3218cc11283bd04860dcc20982c880831944425821f162e2bcc39087290a3a183419287050e3a1b8484583410686156c17683c9078a13f40fe81a500810f4e13e86190c6611842bf853707a625544bc851d1f361c84394871d0e020fcc4b282eb0822034444143f38afe25e411286191d4625b430683250ab6068c8ce80d507d34a4c12143d384fa186431984610afe0f4c32c893b126e25141758f9b0e521c0420880d110f90f4e2bf82250cb20f4a1efc3bd10c90f4e13e8ea30c3214dc49b8945127a14747cd860d064a1c8438e855b0ca2068c4a5919d252609f475189a70a6e025c49e8945064a3172136c6190a6e09f40c786330afe162c1128821077a122c4e692b707a60abc0dc827304ee110c1368f0f198d0f4e1e9905d032a0a2c4d543d3a0c2065432c865113690f3e8ea82c8877b089430c863309360ea61d480d5259a3a848ce43afa56e0ea61d491950eca46721d4c27504e649dc12743a5874a30ea0f0cbd503c2078c6b643a187420e8a1d2c0fb182d0e8e3cd8c528743071c0e18c6a84db10f4136422d845a470a1bbcc3506ed0d8e03e8363079e4c8a1cdc5f50bf21d721cbd0e505e90e368bb8f35063e1e921a8c2eb06a10e2e9218af086a30c943068e731d061bfc261873306a219121c4c03324f50e1e5be82ef173509ae1ea826b0bbd024627b8cdf01210e0e52d8bd087032dc41928b7886eb0fdc6774373a51a3b1a1b6c0d910410dae6b580bb23390d96761932286a316ac96d43219aba398c61242b996920ae481e808d26110b7e112801500fe11b452c42d9a2c23f642ef428788da15848d8422785d60ba4562420b87ce082c59e4141811602342ea40b985724a12007c00f020d01de32780b90c5201dc14340b98c5201dc08581410c9e195c4a88e1b0f7e089c2dc852b1aa6160482681b70171089e4da81950c5214dc58b821f0a3a06a439086a303921c7410b92e70b561d5210fcb17129636644da40b99aa6357429585b91bb20f748de85df03aa3a2410f811d0016006c113851505b202e4886414f9f1212440a742b187ae0bf42aa84911fee4d2c28c8eb71d9e0e5a0a7c36907ee3c7c17e83892402053c27a41418a6e18a400987bf028218a400982de828318a40098011031e3124510864f1c363af41438605056205042a0823b04821c9c15a8d2f1fea1d847c9862a8563386c302864f050e254432b86290d3a497c17784ab08f22b0c2c082b106ba0c82106c49104190c860d48d148023004402183158c520c5218ec1d10b510c668dd9264862b004c34d43058b761d4a180c4cb24d1042632781088023193c084801085eb0bbc20740118c52004c00882df8c9e39ea008c0430c52004c008814105be1f0c808872b0d6218a400989510c9e195c75e8e25136a0b860ca81e885bf18a400987bf12a2010c0a088130c9e195c75e89b5032a4004394872b0dde1ac41c581e906ae07446ae85a90bea14cc758858c8597018480140118c52004c3a480110d39050631487bf05ca0ba4338849102810b162958a8882833e1c0a087be8563160458b420b8116082c7f241d79eb63e0c0eb42ad8a3a1792151c2251c390a7e00e8ab6832f14bc0cb429b8bea0b7a147c95307050a3602c83868507188c1c0426b80fa2152133c62325e909567ff86b68457181c76e42238cb6354a106cf870281081e1f1925083ef03a49674041864a3a7421b83f3008107d61928d4283bb14942d48b2523cd075e312879924b61f6a0e5c08f1d4d06fe19281b18b8a31720d7c1b304f506ae2fa884c834f36e47bf8f8705a627da0cdc515087214620cbc22b25d1064e3118e610166076c0ec8e4b0442062404786792482113c6274191a03212820c5d3530a9505fe2be8aa682f31894846884282e711cc2c98171864a257a08ec5dd040e226a088c413090e456a060cf651db23e42039c9f90b25010e2bc858700e618a400980430c9e0302021c64f008502f672485de808718a4021811124e2152c2f785f50442149c0398013017a1efc6f383dd0daa4014004926e817b18a424f86290026047405e4111808649c42a585ef0bea0884039864f022104be037916b11a1044631480130cae2fb434e86cb1d7a2b5471282e701a2347c91c8d6e8087193c02140bd82ce23c432b8e251b7d010e0218073017a18a400980c1044a04443128757025e05c40b384a311e231320b8c30d07ba40142a18399202e4272097c62900260304172836d0f823d6c32b8bed0d3a1fdc3e18ad50ece29e2088c62900260304084849f225e05e4315875b0df6044408e816711e2195c6e88b1715860c94579411d87ba450c7988f291d123ea2088c6290d96195c34e8ad521322bca05ec64f0a4a010c0888073044a18a400980c1025e047405e8b3b202e047c32b8bed0d3a1fdc53c811501a22fda097c52503164adc3128b29027a127c58640c1890a11f459b40bd8a4a127c06080bd00362ca409e8b0c8183413493e85d91fb62c3205ec49f0a4a02f48de830d0a62208492c8225080e03049128265161a) (ReplayFast.packedGroup 6 0x86e112827d04360e5a1e7cc3111850f2e1b1812a879323ec45682a711850ef66928ac086c70e5c1b1827d0c320ae411283ae86c718641cb822504fa090c2a280fb0eba3ab41b142b9857216241de8619044a090c0ce819f0002151c31943c780263b021d4cc3111790e5e011827d034a07f6511897f05162c3a0d2c2250c3207f41d4822503490e364798aa5176615cc78881151b550dce2d68e3886cb46548b0868483ef17d429381f6831f063c56441f78c4a21640fb802081734b9405c422d8c4a08b2020c61f0a8601021b1ccb70bf50d161eb84910aaa0ac499d836309ed0cce75c8e4909ed0c064b7898912c225d418089868643481474d81b8863f149484f8c070a9600747064319a21a0d9215fcfa106660cbc16d84b8857318642674267857e16520e6ce4b0b3a18fc8be417b82f62ca20dac009003a03a420082b9163d065e61d81c31879063e0e184c8830331940e38c94826f30c444240e795d6152a020c30f08260bec3a540238046042402080131f5503063f5801310ee203423682a706321f1a011c13701ce188c1a282250082004c084853704fa065c87583530046063c0608175030200cc01d81b507fa13448d58f6504ce117a0dac11306e620dc1e282ef035a1ca45f687f70dde07320c0c623044a3bc476383a31ad5030613e852b23160e8c111831e80470424020827d044a0d140738137032e0d4c87580131042033c0da8023006200e40608175106e0dcc0ca811303020fbc3fb40c1844a188c92384d1202e46ac92d88cd0181008e13e80e7044a0d1409b819710424adc38a80d9004603a47df41b584fa0d140738137032e208495b8109008208941a98623002614ac5398913006205d40ca81131bce0f141778c5a832f089474b4181832e044a09bc0410212004c09b80e70c460d14112853704fa0d4c0c0817506e6065408981b52526467482f8ef10066379c1e281ad0e520e2c5f682ed8e023faa0dac1090082004c0ba811306a606541b9827d0c46089441080cf064227340da8023001200c401c82ed1fc217ec1f58de7032d0bb608983731e7620dc0cbc3970789008e13e88210c46008a0c0c04102120d4c09b80e70c460894009853704fa22bc0c0818f2526288496c919d20be3bc4019883702ea0dcc1e28d3b17da1fdc39089e70e5a351453b4181844a20840cb87850f4504de073862305d9039e13e834501ce18941128537026e0e340c08a2107960e8c18f8ead10850e8e2fa822501d645b47e04181821201040098625030205d21c6c109008209f41a280e706a6121c7fa81370c4a08940098241203229f4457818704e645dc7a0820b9d7e2f7209bc225068a039c312838d04fa14dc0208013026e0604949820b00160f2413b827301d645dc7a08b2f0ea9082e77887fd04ee09cc10583c6830304240208353032a0894009853704fa208495b83c9030209ca1c6cff501aa0fd48648808826f0104009810902e9044e1458ae281cf0d1407381130a6e0424020801304fa09040ba813703fa273495b85f107920e8c00480390062379c1c643c9a2c206e41018754826f004c29b81368227042402080e7068a0894009853704fa09040ba811303fa4adc2f78b29074600241e385dd07410e8e084804106a60654009827d06da02ec13881819e820e8a089c5370082004c1a280e7044a09f406a80d70ffa044c35083c682270424020824106a614dc7ed85a50b1a17647cf8d9501422f72073c345044a010400981090a6e09f4121818f06a64a4c51080e7022606040fe85f1071a0f741e382d982f60b621e3c3c9079e022c429438d86a60dcc6a587290dde0f1460892150d3a1fdc5f682ef0399044e4c48983130e24cc2d6811281cf010413e8225048614dc949834500260f1c0fe85ef071a002c0bd80e70b7e175c1e7c3c9229a40f428a43c984f209c40a281530a290e36510929303422ca4019803b1bce1a848de8e6f0b4a2fac2de838d04f209c40a28b40878f089413e82430a6e01040098181878e06040bd923b0be235542c643c7834200ec106858c82eb05d44a443c585162b4a1b9c28b16310dae06a8828868b010409543218c460daa176c581064101060208015000e005c29b827d055e06841b642af8c32133c6788ea3002e0894041808100fe005430c82df233a13bc7748cc68083186429b827d00823fec31984930afe07f2136c0971585095e32c893a844f24ec17589368083162c02041fd844a0ebc0d2c243252603ee8ce8ead1fa609d404580ee808309b430c827d0c6615fc1e9804101f60a2c2308ab915b62c0c1758f9b1dde22ea07dc3d304fa0a2c29b8ea301f6186431984610afe2ae45818ae916123e6c19287210e521c14370908906822bd417283de808309b41e9827d0082196429b81a5012e33ca0d2c2250c3218cc2bf849b02ce11840d282af246a1fc40fe815d116a0bac4468507217907f629b82270a8207f439442278a6e0b941138a8320260f3a0fec7010dc211841a283c3078e095c8098c3b1d5231120d2c7190ca219ec1758eef043d010613e85371d4603ec32c804119e503ee2bf8225055e03ec1de882081f74a4c7e9923c808309b41e9816704fa3a8c30c863308c215fc29b804103fa0ba407d88bf159e05740d240fb84fa09b41e9857f0c3218cc2308ea3008207f417485371f36)) (q (ReplayFast.packedGroup 6 0xf5e149802685570aac12943d398c6318419d8c5c835f17e42f881ae879f487c278851087971494594922507ee427a1dec04322350ebe2c385ec8753161c3d643a3a14a12ea1cdcb3516610e5e309801286c72d945b585ad16d10d4e31287ce867f008c34191568633116c22e83fd09e50c2e4758ab102ba2c0a183c3a122810a9630992c3054a1a52180c293104102be0e680ae85bf2edc52781a912e90ace2488f8c854b05445c0420b8c4a187c27b41fd828e052434a4063a34607f42ff806283fb2fd45fc41db8cc62c320ccc74322c905a62858f57097503f632c894a814f4ae440e8c2e804f0a542bf802700fe0204159801501e201d402b8059052a058c11e8631234603f4618877b0efa0a943c1402784760a543188026812330d44314027804e059c0fe823d012210741fd80f1234502460fe823d084602447bf84f1004e066414a825102d20c2c72d841d0be217d41fd85d701e2168c053819720b209320b4d20f215a082c07880a70c2607ea048c02702ce07f40cc829504a208f4211862f01220c2c20e83fb08c603c44d6903b1372029c8d14091884644bc7bf8167241e3c24078811f234606ec211816715f601947908c3080cb1204905402783fa066414a82510926390c01383d507ba0b3c03282e51e1206ec11e841d1f0a18bc2ee85f5233e385c0ed8091161a34444848911067e243a048c2cf014e05a43318090814f0ad4180846f08e5024623782de80cb08f42114027852a07f42498e431e5e06645c9933b1e621464172807b00fa0284053862f037a08f47c282b30122177c4dc8d4f0b5626dc0328bef161a009c6888887060e43e4485406588de019416fcbdd1211082e37b916683fb08f40cc82510416059c24d810903fa0a4407881b483fb126c0b3829503fa18bc48c81b484170a54318823d03320a54128822f0632450c1ee8ccb26363ca468481490416177c39c82df0c5e16ec3f9835e86333cbc18881fd17264a6448c816903690b561808cb0833308f416a8251012e0a540cc8311052203c431882df02ce06d216fd14307ba332c98d8f2925c234241cc933b0bbe0c641b485d48333094411e82d5012e0ad42c982950c623dfc20e83fb01e2047c16f8f9906a61d7c43f830103310d4e7bf8097056a164c7cc83dd0bba3c240dd8b0d0603300c07c8c2085bf13b426342d5852a18c4128823d08460b7c14a862f05a90b7e04b82b50b26059c85887d51be2373441981951126268216ac423012e0af416a81bd24123ca40da42d5812e0b54289921303690b567948e891f9a2c3215ec9370ca62572148c00918bd089e113894284a3161414a4027961a009a116c07b1e4d07f615a81fc84172e4c31792a483fb3c6444b895f055211cc19280d108f635e20f8c33b192106d68d191491192056c3d04065961a2bec3d88bff01f23072013cc771926318c5f78cb103e2078c013806512020a9447f416982d22d5a0cbd2f123f61a120c0c251194501160228c9c82ff3e847e28644826f46d468e82971a9904362f8839a81d7105416a8354819b46ec02d87af101a21dc3f587c701d60a9c06640eb9dce21c205cc5dd031d008e075807500fe008c8dd81370302004c236822504fa188c16f810d0a463e9405c916d032e0e8c0b5817f0579065e40682910f3d060609b857b004504de11280eb0046020c040807f00ea005413e902104f211b4082c5850025008e075802310020a2c3d440eb81d615e4075802306c503ae09b858704fa04dc0828197008616141a980130302189411281b504ee09cc0758edb22ee1bac10541b584fa041409b81970b0a004c0da818100860d4c7ed81f7256e03640dc803104062f720fbc1810c4a08941fa901901ae3a840fb4197830200dc0ce81f7143d06061128243033a067c0fb8b50826f0414312802304fa04dc0fe8ea30c660604082827d0c4a089413b843d045a065c5108b4a832f09f40828625044a09dc2308023060207f47fd883302ce496c0cb839683030414312827d004604dc0fe8ea30c66435c2308023060209f408281fd1ff608944198167256e0d940dc9161232a080c421844324b6314447a8397187606040e3863b19110e5e4a188851262413c4b94137820a1894112802304fa090c0fe8ffb0c66059c1cb82771eca10f47638033026d0e5e011822504fa090c08281fd1ff6059c7788ead0066210c7b28137826e0a2c1d44105820a15e4011810506c715fc0fe430192ce0a2c56e42ff9306261c29083008227193c32b8109022504160828241072e161c082827d072e0bfc1b183af15d647a42a543af84fa48e40218aeb0a96106489781f5075e0a2c1de846f15e10ebe14583bd162a293457841f592b6260c4b78611144e07d2073c30301cd0bfe1cb810506c62d4c13e8013044a0ebc57585f10a960bfc186849f06da1c3405d83cb07ba332c8a18f3126760c647be92011f510f2e13e83c582ce041a10dc0130d39044e5728b1715e623145618fd1094e2b52084cce106623f1405e41058796089413e83970486067c0ce8363043634dc1e985870212089413e8243169e3124009835302ea044c1e2828b020a0ef446183cf05ce01847a58d40879f004c112827d02ea090c5a78c49029609bc1e78aed1e524c6c77943d39996450c7858d3884370e5c1b1821b17390f3e1e7828b02e9) (ReplayFast.packedGroup 6 0x15e40218437015e1cfc19892590166047c40f8168818701cc2308585023a161c2bc80af0a4a1cfc1989259018616ec2df85d70a2a127c19f80c90086152c21b8f6f15a20bec2098111097612e4222859f03120f2c14a885920f6091a0c4cca517ba307c21789de822314942a58043067e16ec2bc81dd1fb604446528307141104fe2658988822314942a582fb008616ec2bc9259052a216405981cc81930cfc2a4823b09f5030e0398585023a161c05785250e7e1e2c2ef80c3027e0dc42a5801f04823a3c24f40c38a4a04742c3873f23ce1e2c6c381f51e0215e47ed8585015e0cc492c9189019215240be82e316b608ec1cd84bb0c4e030c13840c980e602bc2929189180e03840a591e70a960fdc2c2811d0af2010c21b85870e7e1e2c6c381f51e02177c287886f1fb60cc40c4825501920444138818d02d10626292854b0832010c21b91e71fb6118492c8189022202cc13841f5967219742a5847f05a6038418940738a4a047439f925903ea0c0c0398cdf0f8a2c8c8f34073823a15e418185110bae479c7ed878b1e0207d42c28587015e149439f8331063e04fc1b8919f0a96106c78c823b089601ca18fc3312312402c1898342860707d42c2811d0b0e15e405785250e7e0cc428681491a9e2e4c27b833f0a920b3411e8f7f063d07d608e85790a32175c8f38fdb0f1621bc28985850b0e02bc292873f06620414181836f09ae0d0c2a4831300863dfc0fa824f03b50d0e29292590a9608ec1cd81810046189a181c5d723ce149409f84f70a96022c73740738c4e01cc0cc8459186904f6021854b086e238c46e82e503c23a0a08ec11d001604f208ec5d923ce161c2c280130af2495418180af0a4a49647e180430a9610dc1698a170626047475c91b71e82118420c8111003602cc13c43038bb21e2a15dc4d10a2905ee28a819b191e1462057c587015e15e4292817b24b2287c2c28305137e152415c82b5067e0a540c0859319310ae615a833f1e2e32642c9895f09f6175c0e440af857214942a58225202e40640ee909f015d0ae62c28043060a463c15a833f052a3262153c99d13e60a9c4d942af886e25bc192895a84c70f742a48579073a00cc802425f873245bc991424d8c42185c2c641c7845212a484d40f98046282c145891e81cf008c50d828b125503362488f89068901b60e38013019a15e407c81c7086e01b40738013044a08f451f8303061e02cc231824782ea06368978f21023e3ca468481d5244a06c45ee859a823f44bc08f818d118623ec44a88ad04320a9c6468f411955063608f912f1e42311c0c681b1236e04f476b815b13662b4c53b806103a62f8208fcf21023d0636131880e823f07840ec838322320c941c0907513bd02ce181912f1e420c3c6f0801b0a5202cc20983df0bf6097c1318265031a047c28785dd02d24a540d881d903c3238c19288d283b30764192815b158107660ad8af082d325bc4ad89490c2222241928d06823f3c8408f8169242a14549108c3110d9047e08f81d926363424782817503c22f7c9a8824716fa296c03085c51a1d091e8cc865315f9078665983c9181e30e40938bf083b31454886820101ea4a543088bda81eb03d46018c31079103d607a8c3107923082059cf211efe10740598f99173e13b466940b385ca0f0c2ee813f016634444e889df13e22f7c70740e78046208457580e70a962b4465140f9838e09042a480f88317004c066d259019903e6009819d033e000474780cd88da0332036c0f9033e067423081c70b0e01b420e91cb08c503e623081c7002608942c3806d03161eb47bf8243147e10741878f21079e3e642f885f507f617742eb813f016603e48e5824c81f3098407c8bdd183627c20e3c2930af60abc15c418b88c216142c380130f5a01b420e8f7f0846173c1fd8f990a92177409f80b303c21312059c0b303b2398404580ef0d6901b6120858508c2161c3d6806d0026008c2bc818b1e5e08f40fa911b0af226bc534834f0bba3f6c5ee41c384fa11dc0e18199057632c20e1c1c715ce070c6848c4c8387071c15d8cb10516055c5738c770386091c4fa8c631f86321414b8c371eca003a13fca6504fe2c7215dc27d08ee0ad20e3c27d08ee071c10783430575071e13e833f0866071c0db847708f2066470588fd0502240223cc33f04fa11e20e3c33f04fa071c219c6150865071e13e8c93038e318c23cc61506b911de7298012868705440a3810681b7036c4e941c990b6329a06dcadb0d66259410c80db147207242c2857f170e2e248d281951f023da20e4c27f12c9036e7b389650432186423b8b8b004616142bf8293044a3e745c38b890b1611840ca8d99165a1c8439587190e0a1a9c2dd81c9198e068c261827701b6110c1a18b7e88ef1acc54989650b0a15fc5c3871f17110e8e32f921307450d261a4912e842713543f682130c9111d68bb827a88e3463c6e1446b9732034447c4445818619b21a6c3b106990d3e2c685dd0a920c1a071c34f088a10ec071434d869a1cc2234c613198e3c9432344679f02366222dc4a90085112e0118180886f004c77f44118b0a025a055c3350a9602ac29380b6881f05047d48162881b18a400986ca880f2e145b982e716990fe630f810a83c307846b043f3988e312c19d8c4c87d72bec63b43e1961a07d21efc5870941)))) (q (q (q (ReplayFast.packedGroup 6 0x17742bc8587015633842c280b5008610dc157811103b24a5205ac19f008e005403980ab016a0904210823b021902d6023801500e614542ee80ab0af216142c380711846152c25880d50001011e00a80730a2614542ee83c30af2161c0558585000600ac1728549008601c421b82af016a0d3c94a82950082076402340b5861e005403985150af2161c05585850a921774038851308260bec2a180af016610642a485f3048502ce2fd8859043902be14a82591b0102ae2438512813b23e4473835911a901fe02b8c310f2101be3e1886706b21fda023d351016500562c280130056000c0378047002a130c19985870af20bfc7d08437071601fc0a981410bbe1424215809d023a0fc457e409d8432447203fc3c10e8a177a037c047005615e403f8333013a01bc2ef409d805618a4021810b004614240bd407f8c52004a037c1410781011e015857909b6161400a806f008e3cac19f85850416329a023c06f0bbe136c001802b0af213642ea8211232601cc2c2812f0b0e01fc021931302ea0c1c94a83bd008e110c11e80f4808f161c58680ab1cd206c41e98afb0676011a03fc4db09b200ac03f857900de177c2c2858709ba15142a485d50422464c0cd810b231e446c0ba8337016e10fc2288cb104622d0a037c02b0b0a1424037833f038d01be2c280150bae0cfc653809d00fe000c2c2804309b60f8c2bc81690bae0f9c2ee806f09ba1c94284822f047a0624104820f0169027603f85790b0a0f8c0b480150bae177428484dd0bea17bc543833f194e0624130821c80ff00ac03f858509b646ec2bc80c30bbe14240bc818a80ff020c03f810509ed00562c2809d010601fc00a801309ed01c6040801703720064041832b008621ac42487af037e209200ac09d010201fc00a80170056161426d8579037202bc0218235047611b413c8070815f21ac43b85ad10e1027600180af0b0a077410a8159039a0cfc04e41cd8af226b410181f706410276057800302b2136426e81cd0b0a161c65f821503ba15e421b802b214201cc27c809d087e114c8c88f39150e007422882490a963aac11c8c3111a902762d58c6d0aa638a46e28e27073e027420241598b0a004c123409d80aa027465f8d3306fe2dec41788d50b6205643b64247866602ba10ac0af039a16140018073002608f465f886d262630c2105c0730416121c28c420b89ba004c2bc800300e607d414a82250c4a1464221885304f507d6101832083bb177405741cd808600ac3148e4902163ae42a2819b8026287c27b40b391aa23e447190dd11cd02be2d585df0a1216140158013015e022c0aa8153067e071c05941798086042c01181c6815f16ac2ef858500260f5401584f7015e010c0858545143d02be2d585df0e4a161400983d509ee000c2c385790a1200ac0398363067e066c057820f038e16142bc8179047a20b484f81bb04c2018a0bcc013030232642a1918f044a05e20e3c58502f5066e2bc858502f605a2057c02b000616ac2ef85850026161c2bc8d87086e0cfc1b18509015e06262c285df0e4a004c1ea84f70a1200ac03982510416062412e818d847a018a0c4c21506a6113411040af80de31b42a981811a660d3c3084003820a1614057858700e6450c67d857907ba00ac0c6916f00d6097c75f800d0772000c0c48378831b161c6f3830900e6450c1ee8cfb00560d7c0c4c2bb093d02be015826280e7161419f8073015e143c2c2802b02f715242a285790b0e004c11d8235075e06046708f491756042c15a918f193101ce2c280131a12177c2bc8072815f161405741699e920d1c0b4416d8a42099c2ab416985ba152a08fc6070c1a2eba08ecb1915fa2c7456985210b5a33fa064c8631aa2149c2a540af9a1202ba061c08101061752057c0af0bbe14342878d871e52058c0a381450c9602ce1ee80430b0e15e40598295044a030c84f81b902ea2c3413d8625169d030e59f806c8167010c0598225239a09c4421854b037201b484740b3a31e3c72057c579002601ce207802ba4b2149403983dd0b0e46f405780b30e7e15e42ef8d4f0b0a0cfc0618309061a0be47c592e10a920e641b4859f0056332c78280430546453405a823d02da0b3458f859301fd02d605a918b089a2f7415382d4805701cc1ee80b30bbe02bc06192e10732167c1b485490612161423080430055030e05780730a4a152c3a78de6816702bc039852507ba46f474440af8166149403983dd237a3b7c03983dd0a32379c184858707b601cc17c852507ba496405740b380e633ec1ee8525237a496439f80c30166137478640b380e60f740598525100a16142c39196818701cc29280b3100a161c2c283dd0a960e4467d91bd0a3216a424f819b0882488a059c07307ba353c67d852524b2152473b8de7245600cc0358367221a02be0e3817a80e701cc0cf80730b0a002c08e85870af202bc292873f0662010c2a58b29006a0c3c5a7849f07c101ce2c2858700e602b600985ec80e701cc0618509015a04742c38579015e149439f83310b0a0322056c585023a01cc06185091a9e177c28585790a4a4964021854b0166207c0568b2f09ae07747ed830702e902ce2c2811d0a4a152c03980c30a12353c28584610b0e02bc92c849f15a20a5417d841310b202ca088c88903c206c2059c5250a96161408e8587052a) (ReplayFast.packedGroup 6 0xae01584d5203900ae26a88c70056135467d802b23c20e5c3f683b50cc200ac26a864904260534146402b8056004a012c025005a2f9a015c02b0cce16ec01586df092e340414c88030cce187c00190091b660eec0508de70c623c6c148919d00160d92015c4d50026184c0fe81fa80533abc7c88374802b005434f80c7003a02dc22a401588ba47bc2b2835a80071614009857900e21614023808101ea00a4001809d002a01b40fa4015802a01cc28a84d3168201c42bc802b1f52177c1089020813b000c0158579002a04bc0388585008e020407a80230b0e2fb4039809d019212e425f80dd0a123d9420e81b4813b08ec1208c4117ca04a4600408180e2005402391d70af2000c039802b05763d6c0648545143e0d72038c015008e475c2bc85870b0a000c039802b00e20aec7ad84d110ae354406485130a8a287c15c40718b0a00a42bc84370b0e01c40408ba914b502062c28003005200ac00a85870af210dc5f682bf010204bc0ba8867014e02743e140a793e62f4c58e80611a4208648dc8d2a813b148408f85ad015e155c3da872f0df642641c5407180e2020601485850b0e446a038c0290b0a15e421b8071064a0e2a038c02b00521614038800316fa262400a85870af210dc5f682bf025e27cc0308d17035201b45324071805616143e185790052161421b811f0a4216b42ab87350dc21cbc39d8015008e475c001802b185a0d5c90a80dd034e006c004800108c20b941a040478af200a42c284370b0e0054039802b0be217e41fe80a7008e01c404081e111f223ec08885ad0bb23322040c01507fa161403985f508060fdc0018071180e152c01a8039186212d428a90b30a2501c612080150b0a161c1fe83f7093e01cc00a80290b0a144c25a807f1669011e039801507ee15e4001802b03ea011c7d485df07aa01c428984d72042020459a8003005615e42fa801508060fdc03980710a2604bc25a84c30b0a00a421b83fd023e161c603854b00722d3c092813c80e30054001857907ee07d402385df0b0a0ff48594041a0ce271a014c003008615142c38029008200ac00a810b077601c47ff8043189215e450f811280e3000c015801502160eec0218c490b0e00a42bc804109a2044a020c043002a09045b740298a92010a00ac105000600a42bc8073005604bc00a804100b23cdc6184041805601040218545021608940ce819f16a2000c01580410b0e010c0828579005215240978112802b01c4020801500e600ac1fc884480e31d24020c0290af216142c38015000601cc0158437008201c447c88d511a62374473809d05ce30b439e87410dfa1bbc05940718056161c2c280410c6a000c2bc8029086e01c405a87c301862e144b487711481030e061840705ce0d644ad860b1451030e06182df0456194c20240c381a2030a05ac0710b0a01042bc80290b0e000c01580b481870d648e48fb9185902d601180b516d22e6458c82e708d611ec06140b5886e194c2028ac115fa2b8c616873d0dfa11ec3fa4071808216140019120808301042bc85850b0e000c05a8b2716fa01c41c040b5816a00a42c28587020a2e6c47d898905ce2c74086827f01f5043601180fba26e0344061c15b19a101c600a807300e102d62c2858700262daa059d0bf01320f0c230851680e301c43a940af8c0e16b40b64041808201cc00a80af0bba1452057c0af0b0e15e400a80730bbe0f5467081690a2608d407140af802a01cc038c5d70a29011e2bc8ef5213e4582020c01500e6144c2c38585067e00a424f80410c4a0a5464e4041802a00a42c28587093e011c2148579000601cc015845f06ee17d41ff8401015e175c3a982cf00e2032c5f180410086116c085823b08da210a057c01500e61452038ca0301b2067c2a54047808e161419f842c808f00a42c28587093e11242bc8015000601cc0158515108a397c2eb812f02422f8c02080430a8a08d48b64041886e23e447d809d06e500a62bc85850b0e00540018073005602ac28a851319c20f0c2ee804700520cfc64e8295047a04741728549008601c40d88975130e25844b78041027e4372014c579002a01cc28a85870156338402385130bba175c0158e5f0b0a000c7ed80c303f202bc20a8419254e03d4011823d1a66389c0228dc51c5a38147098e21074e04e401440af8b0a01cc00a8579018614542c380ab008e144c2ee8003005602bc05980430a920d7407d842081673784670810d00e228fc2a1830f0826348c059826f01e902be2c28073002a15e406185150b0e02ac67080470a26000c01580b5021a28fc2a18413015d043621b81a30a923f4c60284210116046c5f188f911f6027411540b58476010a023c047016a043408ec23b147d043611e80b580e600542bc80b5008e02ac086804306ba03ec120842081f717c42fc83fb01f504362c28073002a15e405a80c30a2a011c28985870156000c21b81e1067e04346918a3f0296301434c410d882a03d457582410a9503d6313821c818714542eb88450c96187c97840b5808e005403985130a2a17742eb802b1cbe02ac2bc85850b0e02d414a80c301ea10dc157810d082a0474325833f0cba31b40f281a914c504762bc85850a8a189c11c85fa821b01cc00a80ab0b0a0a5421090a51a4503d605a802b0215030e0218307055d02d600a80730a2a)) (q (ReplayFast.packedGroup 6 0x17e413e8ffb01f215fc95280b900e6008c092802d04820562016c13f0006008c0168b5905d60b9c1ee8a2e82b309f46848d22817309f41d08243122602e20aac13f04fa3fec0a984930c5a15fc011827d06ba06ec10e800b030a3064817824282a7008c09f827d1ff6050423781c2827f04fc073c01301cd04fe328813e8283008c1458a0c827f008c1458a10827b004c329812e8273008c1458285141d04d60ae815b15e904ce4728659117104be3f2857f13ca16145da8977177206546cc872b0d4e04bc5288023039e086457f412f850a10c2092c43d2149048e008881481570ec4071856880ab2e4423d8aba80a7000c75a4051a1a606b2027c1df18fd01360268657009a004c3278810809b013c009812f00aa013c3ce87b7000615fc3ff804d024643446cc404f809e004c092404f809e194c00987b2809f013c0298219015601440f340ab82b602aa028c0ab0d5e1a44028804f025902ae3c080130ca61e5202ac80b0266202c09a880b0f1e014402780550e2e1a4c0ad812c80ab014402a8f73095a12bc41c84c307e2211c24380ab1b3e337c0b14135909e00ac32988748267196442e412f90961fe2092c6530f91048e027805305c10486348812c823f214c16c8272823706947fd8023023504760b38c4117ca316464381e30165046e0b3830b1881044e09981391b61043600987c08213118441687ac820b3fd43df4103988a313419e8c4a81eb0f4c1f581c1161a07c40d840e5856a11c2065d16d108503162a48fba813f0bbc71b82f4813b16342dc8b1a80cb138482487d8802b06a4086401380260054149858b004e02740b38065218a041404b8631018a0424626409d8c62136c971875280cb004c00a829301ca004c00a82930afe065c04f86310c26019458680cb0b16009c89a8105012e0a2405080f51e7202741968233083e042207ac631161a20cc0d88339047a059c61880b3032a0f4c3af8c5a8197004c00a8167052615fc0cb809f01950196009801502ce0a4c2bf8197013e0194065d2950026005414980e480cb004c00a82930afe065c318809f00ca040c0728b0c80cb004c00a8167052615fc0cb81050b16025c318809f00ca085c065915903b5032e0658d65038235a2065c48124162ff2032c013002a0a4c2bf8197020a162c04b8631019603946b980651acd032e11e80148167224c091888c813f08ec00a409d802600541498027226a184c7a6857f0659005600985850afe394c30980150166032c0cb809d0026005472980e5013e106407a409f802a027c06d8121060e095a059c0130b16161400a8e53091e122c08d4015802a0f0c0098e530166184c08e84fb00460a9463e87d709f6008c72982a502250476009857f1ca6162c309817f09d2111c196848f0916047204fc0131ca615fc2c586130812027c0bf84e9088e0cb4247811d939a4b1a04fc40900261614729858b0c26027c08f811d1ff6027648d809d0fae348a090c0130b16161440b411f844a4acc7dd8300823b004c2c584090b0a027c08dc2910026394c6c5804701eb0a9496340e58bb21a141028468813f0394009857f002a0f0c05984fb0046065c20485850c26027c7fd891b04960a2c0098613124a249c07a892081cb004c2bf8015078602cc27d8023032e10242c2809f09f6008c3098ffb1236092c5098a1501ea283204fc0130afe00541e180b309f6008c0cb8e530b16059c24d82c9218a325c2ec86850ed23eba016cc8b038a31ba00ac0150026175c6638e530d0a05542c2857f0b16184c7668085258600b404dcf8f1a45021611280c90872110c967402d8026394c00a85d7198e1a140aa8ecd0a12162c2bf8fa30bba065c961802d010a047404d90c5188229bc60a409ba4620a146208c87183e327463681c9026a07cc04d80e5075a0c9c0268664805b00540098e530bae331c961857f032e184c34281551d9a14242c58fa30bba16140598d23005a0474175811b20fe0ecc96c8307218a027a08ec77f1935046e07c81c9147900b65098a53124a05841458c40802b004c059858b1ca600b42bf80151f4613ec01192c30226142c63e411382ce31f200ac02d002615fc729858b01661dbc00a8023044a13ec009861301c605fa00ac0130afe1a54016858b0166184c0fd81fd02a2005483f8112802b328400986130166162c2bf802d0d2a07ec0fe8151002a1dbc729849b1362038c11b8c28802b004c00a8113934e31f2016c0130b0a162c309811b0d2a044c0fd81fd02a200b429e8cfb0621044e0118ca0805b004c08d857f0b163b142c28e530c26044c148849b1b1610a4016411b9942008c00985851ca6162c96181130522362c61441138026394c20c8c288223393c726410d843206542334109890211ec06d40fb8be20fd41eb863281eb11941a840dd8b160f5a062c1670b160334038857f07ae032c084809f1a4603c406283e8813f027c0b391fd01ae0904083841918fa31042ee927b074a2f6c0f18c3e819b3a8c11e8fec819715fc064c293034900563098f330ea63fec24784db0b16005428840c78bde06aa061cc7b1fc902d601192ba8167162c20840af814a0e3a053c5cb24f1028698980ca813b125c3b14081866a31ca039c03b156901c615e841112b62c144ae80970006335a036cf1f0199011e1498619044a4acc016cfbb0485) (ReplayFast.packedGroup 6 0x340c084fb104218642bf85dd019202143a390711ff60db4018811c8033003c011800d030213ec2a58523018e460462085850086014a007c00f0af20072007c01d0c46003c0068225002600640108821007202ec95984170bf60a1c2cb4021801e0074311822500260a4c010855d006a020c046803f1c92177c1e8920f062204140774035801e007414982250c4600842ae852b002600d402e8cc31aa200fc2ef8f651a123d1a01dc895111222b447986bd11f100d6006800f003a006414982250c4609843ab80210a5617d401d831706224b5401a83dd0bba08842518aa7015d00ee006800f003a0064010852b0a3617d4311829305ca004c01d823d083a3d9425f8221020a12841ee8011071a14e43948bed223e219c0378c088077003c00e80210aba17d41498013047a04140a580130bbe397411e841d094212fc75c8c548043089400e8623001a003c1308757003217ec8df85770bae176401092d50fc2104c0778eeb0a2203d40a290c507e50086149800d001e098400e86230aee17642dc85c3044a17ec3ab801919860de41fb90171c96127c5a780ae803308ec01d8623044a1d5c0628283252619e400c8020803b003c1128023003a00e405d80470a9216142a1800300863acc0b38eb501b208f46e490190751007600e80478b1a0a4c0238ea30349007600782250a92010c2c285430006090c0b38eb504ca17ec00e84a3154e313200eceb50212104c626400f844a003c149801d0b1a150c0018167047a412c0c88062807f14bc16b87a325650076311800f052600341128013003a34247a08e4923763ae492082f10af21764612865b0ac217ec01f83f30a32023e0868eb4807f1d5c20982910622233c24f811905363f3a00ec03f003a188c0078293001a004c047825b22ee3c8c0528c2503262f7444a89151366056c94a40a5802645dc791846d00221efc67d86971da5023e01f801d044a003c14980132482196c2b382230bbe354403d801107ba04aa03dcbdd054e27c465a8cad0b22320201fc225002600fc3af9177014649042b385de803b08ec00740198076005c0d0400f844a004c00786231ad609d40d9846d00321d5c12180390f4602fc0108523052100660d98623044a417c06283e52525003e112801904ea210c30c8c9f0486003c2c680030789006611280130032163464f800322ee090c7918eb3020d006606382250c3209dc8ca8ead0016090c7ce8419017d003e20c849e801b0064007800d05a205dc1128013003a023c03d80a508da45dc5958021006a00e47a283011e46096c73e8f41016e03da052c00d05a2004c1128177001e0064047807b0149023e1688177044a004c047401d85a205dc1128013003a023e93a808f0396457c13d401d85a205dc1128013003a01ee04781cb0652235a00ed25722b9006600682d102ee089400e91790032113c8c5401d801a00742af912e803b111c006800f01d2495c2fa82d102ee08940098083011e01f41db83b10652399459581b91f3a0adc99188cb1c922a9c0088b0d02e9003e00682d10016005c00d800f0a5e12c47c1832d1e923c2403e9322801f006c1688177044a003c00c844f0bf5006693a808d01dd003e00d801700160b440bb8225001e2a3418b84a906da0a4c4cf849e801f005c1688225001e006498d8167065a3a5c195401985a2423c0bb822500264b842fd8f2924ba45340d7400f831a041a006c07b003a0b7400682250032007c5a882db0b2e0cc404680ef00fa3d3430c858d0006152c25087ad02d6003a03dc07b002602ac0e58225016f038c195407b816e02ac12e807b028e063203dc07b0156004c42940ab82ee0894055832b065e02342b5855f198902ae0bb82250172111c21d827b01560cb40479272817301ec05b8293014a020c194858d053e000c98d81030952010c75a40a5814a0cb203dcf151e9201ec05240ab844a111c4cf8571248102961128e67089e15ac920407b815601ec009846d016e3c8c0528f491e2a05dc11280b906d6157c05f40a5816e01ec05280e7047a00f207bc1db0e1502ae11280aa81e725440ba40e7816e01ec1128f23047e02ac05cc25d00c502be5868d110fdd0296057814d014a002408c40a59e2a02bc7a48225014a320a057cebf044a0a4c00983b11e923c5412e80b9059e02bc7b58f030726038c4db8d2d209502e62b28f4880f73c54112807b014b10041a6407b80ea3d2478a8225002601ec0108597089e45dc0d7407b816e08ec05480a500f201ec03a8f491e2a02dc1498225007a0dac2bc8a8307ce00442518eb5154e3be46e740b7816e02e42b58f4881733d2478a82251ad6113c1a640b782ee089405c80b7017a0cb205cce670abe15ac7d689fb1ad6054422780ee805b0a1401640b580061efa016c33f0b1602d4016833e8137124c07d841a805b055401683a1066a04fc13e8ffb02a6008c7248eb90afe000c2ee80f30662063c684809a805b0cd409f827d1ff602e40aa8153092603e4316802300e615fc073813923ae0afc1d18003005a28849498b4b02b1039e09f833502a6124c073827d1ff60504039857f01f2118431a8023056a182426580f706ae000c9158125195205c474140f7827e09f47fd814101ce132c1f686091e7a1dd4388870901ee10d2092c2e7145902e619a813f02a6124c31681550bea))) (q (q (ReplayFast.packedGroup 6 0x372a004c0090026053a004cf1f00020bf44328f8909223bec1b0800d01c2004c8a78008801b3d64009800982160cfc14a801c80030f640008de505fa39dc15888651e3e004c014400180023bec0068379001202f2006c0df1bca002482085de801300040048de50b02004c8b58ebe8013000417e8423084217c42fa85f9051d0006000800905fa0e541b38f1f092a40542fa80eb008e1692004ca6100120bf42108ecf1fee008c047823d1881002600082fd072a0d9c78f85f50b4a01c4159812a8003002417e8421072a167c8ec8a6106ce01b478f800d000201a410085de801b17c4005818300d601e403d400985fa0e542d0859f23b229841b3806d009a3c7c204837b066a00c4767807f0d7e40547fb82c50bf6019c7ed861f00d63abc820809300c64aa491887a302de05f48bb808f02764a540078c45188e0b1c017800d0096045c36c8da51b4200246ce402f805e30ea03fca6100620bf41ca91d906ce01b478f85f108c6060c018806b1d5e01ee031801308e901c602380ea80db17e4411885880cf0bf478f834b0541018e12780ef07f6108202ec03500ee0c5202dc013016901660cc8e4480af0cbc1a48ee480ab0b94174820d0029009e0038026809f0bac00a404d809a162c027404d809a04f457e404f8026013c3fb4053805a06548d9404f80a6004c097804f00ae015400a813d1172005c175847b23ea1bfc39391071351015e02b8007005a24fc140892280af015c31880fb0c6208f420e40578afe001c00a805300263a8c02b809b09263cbc16683dd0bba3c2487e82b503763264183819880af059c099813518810156009812f0ca624fa029c04d002616140019056809f194c57b404d80264a2a023c3bf1e2501163298016808704ac02089b30b0e2c3c569880d0922044400d800b1186004c4a4819500c2083417280430ffa160421b851d1f36330439583570d6223a42d4404395a62c640d3840517b10106009806c807f005477c8d88802b00fc02180150081010e00a80ad007e10445b34015815a161455d8071005a025c003804304da28ac00a89c680872aec038802d000e194c50380431f361c8435c82ab14cd010e0388195134101063298abc807f15fc056403d85ca1f9a01dc3dd1aae00ac18288a10e7220ac4a74039802626240ca8bcc806f000c83240358006161409540338cb2005a012c0fd12f90086329896a803b3ad407240178026005c38c40198b16001a00bc003134a2b7400b8adf002624ec572802d1b321c8435c8019000e282c1558a6a803300642c58ae2803318a410d40178afe086a008c6550022193c32b80131611004601180110026195c32780168023007440980191f8e18941fa8ff50dca001c06a8f1f05e62d2c00840198cae0074011864f0c56180400c8b16803b000c32b802300ce3fe41828269012e3aec31585e30c022c4c5858ce315bd005e00b8af28033160400340178c0649fa007c10d1265003602686d6801301340ff4007800e0a4c0064007801a18641128013000e3ae42bf8633001220847a0827504e6093c04480ca8013177475c82250026047a003c023001216140038abb0c3201c41128013001e072c8bb8019032a007410c857f02362b0c5338d990e421cb47768abf137e005c756865b041e40844108ecb1d5e342a00bc023002e09da00ec023190d006600480130081005e0a88b2f0391003e2c2861900120894011827504e6196c0078ef11dea00cc01b8f650c66005c44786992302177a00bcf6500e2005c00c82190bbe22c48c08698803336b46fe82971c21005e53388a9043236b469381271ae1003e30c822504e6196c13a80230012161455d8071104219a47b281951b4e378c6ed8de904320a5c53340078026016400b805b000e015c23687e30f7a46ec0d08136801b0024009911b081a002600c823d003208ec00485ef0c4600d2004c00f001200641498025059e004c010801d0a1e003401a85f50842127c0eb80a11e8d00d600c8293001e152c2c6400d801200641498025059e004400682250026175c2ee8c250326024401a85f50aee096c03d4035801e002400c8293004a0b3c01e8011004200742878509001a089421084b9093e1d1c2b6807f1665009600e83dd001300641498021003a003c00682250026000c2c68623184a00941ce8395006a177c7a08d09079a028c13d851500d6002477140358aba158c863828f07fa127a012cac90026004401282170bbe159c26481c102e900965a2803b1a123ae465f8c311ec6153a010c019001e0a4c00e8021004a32f411e84230476316c00880810006302c0ca8054804b003c0068b9307ba0072010c019047a003c0068b93003a00641498423004208ec00c402180060f74091401d80320a4c0954019803209040078023001a060427d80450032004c600838917ca00947838c41003a3d946198021016623c401a81ed045a0dec2da857f0b0a416c08d85b30bae0c8c717403597ca13ec7378c13009e321a010cc33030213ec02285090226326c64e8ca5075600840f68e6f182631fc0f78c86804301340588095025219d482d868105ce034a00ec02309f606047838d228033003c006802309f6007401083dd003a00640078023001a060411288210022030464d881501ae035420a85970b1900860b3808f1881007600c800f0046) (ReplayFast.packedGroup 6 0x1cac35881e903a601da007c0090006008c036802f00aa0654007803f01220ab4021800700d5008e00180010023004c01b8011000e009c01c82b51931004601680f2801f004c044801317da00ac00980830012000c00780550255003e008802902ae01140098009000600dc0958085012a194c31b86391b2a008c00783571aba024c7de87210e5a3fc403b402980c200ac0098009000600dc0428095007600a40118357009a043c096868d0d1e1ba4356853f1f7a07a428d831d012501160158044802300ac0088045802600c4033805d00c2000c01b804b00c60024095809500aa00ec01480450126147c7de8cc103d61ca41ab82c30d2238c402640458012000c0958055002602540308063007e024428e81eb043203ca01fc061007d00ee004800302560154009809500c202ac049803b012200fe6ae8d5306ae07443788c26802300ac0098009000600dc057812b010a2fb404a808300aa018400880ab012600ec0488d5d06ae20f47bb8c268077004c0048003006e147404d81eb1b2a47dc10b814904d60262008c0610c12000c0958055005200440118357009a043c01d80931aba024428e809b0a7e36543948157024100ee7de87210e561dac35880ac8047000c0958055200e309a008c00300c204ac02a865309860044011810f06ae309c66086e70bd21b0414e80768057004c044802b002603cc0048013012a024c69d872b0d4e00ec02980628077024c0048013012a000c0008d3b0e421b0435c8653000e01d4035402b8026000c00080370256021405883dd000600dc2dc8d5d0a56029c8de8ed3012e3ae4744802a8073001c03f402b81321452007c009001e0242011c0290045003e04d8aa28007004c007803f011200ac07980850ca604ac34e82190006002401c871b0d8e024c0098031000600e4004803b0122011c6cc403f814600bc034800f032a01dc0288093008a017c09583dd073a0e641728357007e3ef2028c017001e01dc034802f032a004c020803b012236640158085008f0bb4394403b9aba0d5c04b81151ee61c442c086e900750116034802f032a005c03b81d303d21aac3748d991f7a02442c0804e801f029402d8009001e0114023806d00d201040158013010a0fb40ca806105de01dc0288093011a024428e913f25b901460e98050811b35742c083570dda023a023c653001f029400980670062004c02e80610db6018c10c8659008e000c0048039011a0b2c0f586ab0bce147401580850dfa102c0488581001d01d612290af00ee01a403a92831fde024497f80928163026c048402b8056028e051812a8077013c2a04037819a00ec06680b100260a5415a803700fe01ba058c0b10b0a016c058c00709123e74004800709123e74015406580ca2402047c017011e007420540af80260222056c63d0b2207a2055c51f01120254041815f17d9029600980f2806f161401b40a38006002200ac47b0029027e19c8014813b11bc00a409b864a005204cc4a509ed013625f804c812f0da4026408189a2013203dc3fd009901d6016825280e300b439b406f805a326202ac01300a901963298916807f0c6c4e1403d85d2005201dc02b001100de01b802e80570194095803d002a14dc01f802b060a1d4c134803b009a024c2d580811bee01ec03890df08c21f7a01fc065012e00fc0498fbd0e521bbc03a8099010601bc0448c2717d9026601f809300ea013404c809700ca04ac01e8015228616bc04d869d08f6437a04dcecf1fe9026604b80650256118424390df0d3901d604b8065007e024c7de87210e5a04ac8d58f5b09a20d5c89685ab00ea33ec76981431ef901d6095803d08ae1a747ad835709a2025c03280931f7a1ca43778083070a0f0c2888461013e43b201fc097025600f429b80751ef63d6c1b78841067e001c03f82b5052a00fa04bc12b007a005417282eb14ad01d603a869d02563fd437283f5007a14dc04b8d5705ee1e8c1268fd50139025e09584870dca00f429b83cf1496210203ac04d00ca04ac01e8537000e150439087291d161c0404c84610b1a01342dc8d5d0a56354c1ab81b71e7a20fc2618ccb1ca10196009809680771d4c2e3861d226a0f74032803a807b04ac7fc80750d3a026c2468207009a00f404fc0d117d900f634e83ef013e1604665809109863e6c39087291d161c0479e803d2391027e34e809f010501d67fc80f300021b946ca8ff50112020c0ab80cf17da3e7c030807502622a443468e970dd2366404840a18b021474048409b82563fe404bc089012b0654079409380261f0a004c009078d00fe004803e808700240214039801200e201bc009006d01be004806e8123002421b408f80120b02046c009070d0226004911e810b00241c540838012219a040c0091df101fe004918e80f700244184077801229da038c00916d901b60048ad280d7002450c4069801226ca033c00913e5018e0048b1c80bb00245be404b80122eba023c009178d010600488c28063002447d402f80122522014c3f70099002631480130f7e000c00980090d35008e25c804c802303840264009801201dc008875b0e46195c2c0864f0026087a00ec2e70029003e2328014801b2e4c1aa80148013001c02e40018b16161c0008041001e010400480011e3e004c2768b9f0019003e03b8ed0801b0cfc14a8eb502ce)) (q (ReplayFast.packedGroup 5 0x388c01a8ea9010e00e4015400b803200142d680090006006c01a854d18c6008c62e8e3f037606f4018809b013e002c0c3800d0116316c78d80c3006e291a013c0111155008e629855318b900163298009003600d40038037002e008c12280290c6a009c3a18227002a001401d887d01a235da013c037002e09142a68635035200fc01c8015197a009c63b403f806e00b400b403d802a006c6584027900e06ea011c027004500ee01d80228063096401140038006008a00fc0190051006e0188022801b006403e801f001e0cb400680790036004c7438023000e000c0768318801b01f400f800d001e0cb2006c0a9001a00f401a8806807b00dc00340338022236a013c033004d00ee11992b280730aa40278a5c800718bc00140338c2e000a018c631000500063298000805f004444040258022236200ec0111139001e0138022800300040124005856a06647194001800600d44c080050002258c0118007001200f41eb8029006e06644b58311002a38ca002c0030002258c2478497092625c44b5801d000a1bfc393802f0b0a2602017c003258a00ba000c0030b1600044b58003000e066401183d7091e00a411e80308003000c011803700020f5a018c0151aee0344445402f8afe2612016c0151961008601b80568023000c008842501ba008a00cc0190005004600b8013004200cc06d8013002e1bd400180110526004c00b802d0ca6000c00b8a430afe2e5c4ab8a96805b000c247861700f6020497d40238006006401780130046194401680fc805f008c0168011128200440098ffc804700a40118c988053004c15a40238006006400185850006004c011857f12bd008e0018009002629740cc802d002227f401180371fba0aa40278c9b112e3e3c0b3815d01a22fe2011c54d0012004c0cc802d002227f4011833119c23e840b280488023000c2c580030052001c0088ffb002611cc0cc802d013a328c24982a9006a29740278073193500ae6548cab013e32c2014c00700260ad40018ffb002200a4003c0031f3a125c0034029848233d41be810119310046001858b000615fc001800700260ad47fd80110926390c79780ff0047001c009819902e600b464e40118006001c7fd801300220aa40cc8173005a32748978c9b009e161452e40118006001c00982b51ff60044121822901e233d2008c003000e004c15a8ffb23fa01bc02c8f29256e004c15a8d091d9e075433b8064801f15fc00140098b16000e02d800f0ca6000c009803100460174007800901e632e404440038006028400440038022000a007c0690012008c036800300820184095802f032a015400780931f7a) (q (ReplayFast.packedGroup 3 0x8c01a801d0016001401480110006001a012c01b1979001600280248057001401c401d800a0072014c005005d009e0028878804700141544017800a005a010c005006500460028026801b400421380528017001400888de800f14740384005806e00240034003801216ac2a680050032000c01a801b0042007400d800b0052013c00a8cbd248a3352001c0190036001431a80090006001c0148199006e32c400a891e800700d4004801900360014001800b9426001c014803713fe00b451d40038012000c00c801b000a06540038029006e2644016898b1319000e0058009003215341ae8003003618d40038029006e) (ReplayFast.packedGroup 2 0x12000400b800b006a004c00c802b002a009444b802701a2006c6064001801e00040108013003200044af800a8003000c0098001006a004c00c8007009e0014005c01f0079001e00f80130032297401e4005801a2652001c0130032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29682 : (runProg 6 (evenMask 217) (s29682,get4 s29682 0) p29682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h90 h94 h96 h116 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s29682 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4448 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),(R Z5426 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R (R Z6738 u4 4) u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4911 u78 78) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u12 Z1400 12),(R Z5524 u93 93),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2260 12),(R (R Z6820 u4 4) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3412⟩,⟨⟨(R u12 Z558 12),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1751,(R Z5632 u96 96),Z1751,Z1751⟩,⟨(R u64 Z2464 64),Z6934,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3713⟩,⟨⟨(R u65 Z847 65),(R Z5182 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7179,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z4071 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,Z5447,Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6755 u4 4) u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3058 121),Z7741,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4962 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5570 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),(R (R Z6843 u4 4) u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3505⟩,⟨⟨(R Z651 u93 93),(R Z5093 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1768,Z5657,Z1768,Z1768⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5235 u86 86) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1984 7),Z5796,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z7302,Z2764,Z2764⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5471,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2221,(R (R Z6783 u4 4) u68 68),Z2221,Z2221⟩,Z3256⟩,⟨⟨(R u65 Z422 65),(R (R Z4987 u78 78) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1623,(R Z5596 u96 96),Z1623,Z1623⟩,⟨(R Z2347 u125 125),(R (R Z6863 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R (R Z5120 u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5678,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7012,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z971,(R Z5252 u86 86),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5843,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2856 120),Z7440,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4218 u86 86)⟩⟩,⟨⟨⟨Z267,Z4670,Z267,Z267⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨Z2242,(R (R Z6801 u4 4) u68 68),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R u12 Z499 12),(R Z5022 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1704 65),(R Z5613 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2437,Z6897,Z2437,Z2437⟩,Z3658⟩,⟨⟨(R u12 Z777 12),(R Z5146 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1899,Z5697,Z1899,Z1899⟩,⟨(R u116 Z2643 116),Z7083,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3862⟩,⟨⟨Z1082,(R Z5286 u86 86),Z1082,Z1082⟩,⟨(R u120 Z2072 120),(R (R Z6719 u4 4) u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2939 57),Z7508,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4462 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1167 71),(R Z5432 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z6742 u4 4) u68 68),Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z7649,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4919 u78 78) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u12 Z1404 12),(R Z5528 u93 93),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2270,(R (R Z6830 u4 4) u68 68),Z2270,Z2270⟩,Z3451⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R (R Z5064 u84 84) u86 86),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨Z1755,(R Z5637 u96 96),Z1755,Z1755⟩,⟨Z2485,Z6942,Z2485,Z2485⟩,Z3719⟩,⟨⟨(R u65 Z854 65),(R Z5192 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5769,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2706 116),Z7202,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5452,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,(R (R Z6759 u4 4) u68 68),Z2196,Z2196⟩,⟨Z3071,Z7749,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4967 u78 78) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,(R Z5579 u93 93),Z1560,Z1560⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6848 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3528⟩,⟨⟨Z663,(R Z5100 u84 84),Z663,Z663⟩,⟨Z1808,Z5663,Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨Z926,(R (R Z5239 u86 86) u96 96),Z926,Z926⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7333,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨Z2225,(R (R Z6787 u4 4) u68 68),Z2225,Z2225⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4993 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1668 1),(R Z5600 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2407,(R (R Z6868 u4 4) u68 68),Z2407,Z2407⟩,Z3595⟩,⟨⟨(R u71 Z740 71),(R (R Z5125 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 Z1847 116),Z5682,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2602 116),Z7055,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3830⟩,⟨⟨(R Z992 u52 52),(R Z5258 u86 86),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2048,Z5855,Z2048,Z2048⟩,⟨Z2862,Z7449,Z2862,Z2862⟩,(R Z4251 u86 86)⟩⟩,⟨⟨⟨Z286,Z4703,Z286,Z286⟩,⟨Z1379,(R (R Z5510 u93 93) u96 96),Z1379,Z1379⟩,⟨(R u12 Z2246 12),(R (R Z6806 u4 4) u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3339⟩,⟨⟨Z535,(R Z5036 u78 78),Z535,Z535⟩,⟨Z1724,(R Z5618 u96 96),Z1724,Z1724⟩,⟨Z2444,Z6905,Z2444,Z2444⟩,Z3672⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5155 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1905,Z5703,Z1905,Z1905⟩,⟨(R u116 Z2647 116),Z7103,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3875⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5299 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2078,(R (R Z6724 u4 4) u68 68),Z2078,Z2078⟩,⟨(R u57 Z2946 57),Z7522,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4467 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1174 71),(R Z5436 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6747 u4 4) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7688,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4926 u78 78) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u12 Z1414 12),(R Z5541 u93 93),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2279,(R (R Z6834 u4 4) u68 68),Z2279,Z2279⟩,Z3456⟩,⟨⟨Z602,(R (R Z5068 u84 84) u86 86),Z602,Z602⟩,⟨Z1759,(R Z5642 u96 96),Z1759,Z1759⟩,⟨(R (R Z2501 u110 110) u128 128),Z6955,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3737⟩,⟨⟨Z865,(R Z5212 u86 86),Z865,Z865⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨Z2735,Z7247,Z2735,Z2735⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1316 90),Z5460,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2209,(R (R Z6764 u4 4) u68 68),Z2209,Z2209⟩,⟨(R u116 Z3117 116),Z7754,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4979 u78 78) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1598,(R Z5587 u96 96),Z1598,Z1598⟩,⟨(R Z2321 u61 61),(R (R Z6852 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3534⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5109 u84 84) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1816,Z5667,Z1816,Z1816⟩,⟨(R u121 Z2550 121),Z6993,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨Z943,(R (R Z5243 u86 86) u96 96),Z943,Z943⟩,⟨(R u71 Z2010 71),Z5821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,Z7359,Z2838,Z2838⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,Z5487,Z1361,Z1361⟩,⟨Z2232,(R (R Z6792 u4 4) u68 68),Z2232,Z2232⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u12 Z453 12),(R Z4997 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1689 65),(R Z5604 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,(R (R Z6875 u4 4) u68 68),Z2428,Z2428⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R Z5129 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1858 116),Z5687,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2629,Z7061,Z2629,Z2629⟩,Z3839⟩,⟨⟨Z1023,(R Z5266 u86 86),Z1023,Z1023⟩,⟨(R u120 Z2059 120),Z5868,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2868,Z7470,Z2868,Z2868⟩,Z4334⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z4716,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1388,(R (R Z5515 u93 93) u96 96),Z1388,Z1388⟩,⟨(R u12 Z2252 12),(R (R Z6811 u4 4) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3375⟩,⟨⟨(R Z543 u76 76),(R Z5041 u78 78),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1734,(R Z5623 u96 96),Z1734,Z1734⟩,⟨Z2450,Z6919,Z2450,Z2450⟩,Z3679⟩,⟨⟨(R u1 Z814 1),(R Z5164 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z5723,Z1919,Z1919⟩,⟨Z2655,Z7118,Z2655,Z2655⟩,Z3939⟩,⟨⟨(R u7 Z1135 7),(R Z5308 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R Z6728 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z7535,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R Z5441 u96 96),Z1193,Z1193⟩,⟨Z2177,(R (R Z6751 u4 4) u68 68),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z7701,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4953 u78 78) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,(R Z5552 u93 93),Z1464,Z1464⟩,⟨Z2289,(R (R Z6839 u4 4) u68 68),Z2289,Z2289⟩,Z3495⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5088 u84 84) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1763,(R Z5648 u96 96),Z1763,Z1763⟩,⟨(R (R Z2506 u110 110) u128 128),Z6965,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3750⟩,⟨⟨(R Z888 u26 26),(R (R Z5223 u86 86) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5784,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7295,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4583,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1322 90),Z5466,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2216,(R (R Z6776 u4 4) u68 68),Z2216,Z2216⟩,⟨(R u64 Z3220 64),Z7822,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4983 u78 78) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5591 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6857 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u7 Z714 7),(R (R Z5116 u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5672,Z1820,Z1820⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6997,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R Z966 u84 84),(R Z5248 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z5831,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2852 120),Z7411,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4655,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,Z5495,Z1369,Z1369⟩,⟨Z2238,(R (R Z6796 u4 4) u68 68),Z2238,Z2238⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5015 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),(R Z5609 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z6889,Z2432,Z2432⟩,Z3635⟩,⟨⟨Z761,(R Z5133 u84 84),Z761,Z761⟩,⟨Z1879,Z5692,Z1879,Z1879⟩,⟨(R Z2635 u52 52),Z7072,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3858⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5278 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u120 Z2068 120),(R (R Z6715 u4 4) u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7492,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4356⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,(R (R Z5520 u93 93) u96 96),Z1392,Z1392⟩,⟨Z2256,(R (R Z6815 u4 4) u68 68),Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u12 Z550 12),(R Z5052 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1744,(R Z5627 u96 96),Z1744,Z1744⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R u1 Z827 1),(R Z5173 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7154,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4054 u78 78) u86 86)⟩,⟨⟨(R u7 Z1145 7),(R Z5421 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z6733 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7591,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1161 71),(R Z5427 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R (R Z6739 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z7639,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4914 u78 78) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1401,(R Z5525 u93 93),Z1401,Z1401⟩,⟨(R u12 Z2261 12),(R (R Z6822 u4 4) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3425⟩,⟨⟨(R u12 Z559 12),(R (R Z5061 u84 84) u86 86),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1752,(R Z5633 u96 96),Z1752,Z1752⟩,⟨Z2472,Z6936,Z2472,Z2472⟩,Z3715⟩,⟨⟨(R u65 Z849 65),(R Z5185 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5760,Z1937,Z1937⟩,⟨(R u116 Z2700 116),Z7188,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨Z35,Z4506,Z35,Z35⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6756 u4 4) u68 68),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z7742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4964 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5571 u93 93),Z1553,Z1553⟩,⟨(R Z2294 u76 76),(R (R Z6844 u4 4) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3509⟩,⟨⟨Z653,(R Z5094 u84 84),Z653,Z653⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨Z917,(R (R Z5236 u86 86) u96 96),Z917,Z917⟩,⟨(R u7 Z1987 7),Z5798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7303,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4603,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5472,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2222,(R (R Z6784 u4 4) u68 68),Z2222,Z2222⟩,Z3257⟩,⟨⟨(R u65 Z424 65),(R (R Z4989 u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u64 Z1626 64),(R Z5597 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2401,(R (R Z6864 u4 4) u68 68),Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u71 Z733 71),(R (R Z5121 u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5679,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2589 116),Z7018,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3823⟩,⟨⟨Z972,(R Z5253 u86 86),Z972,Z972⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u120 Z2857 120),Z7444,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4230 u86 86)⟩⟩,⟨⟨⟨Z268,Z4686,Z268,Z268⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨Z2243,(R (R Z6802 u4 4) u68 68),Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u12 Z500 12),(R Z5027 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1706,(R Z5615 u96 96),Z1706,Z1706⟩,⟨Z2439,Z6901,Z2439,Z2439⟩,Z3661⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z5147 u84 84),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1900,Z5698,Z1900,Z1900⟩,⟨(R u116 Z2644 116),Z7084,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3863⟩,⟨⟨Z1088,(R Z5290 u86 86),Z1088,Z1088⟩,⟨(R u120 Z2073 120),(R (R Z6720 u4 4) u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2940 57),Z7512,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4463 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1169 71),(R Z5433 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6743 u4 4) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7656,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4920 u78 78) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u12 Z1411 12),(R Z5530 u93 93),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2271,(R (R Z6831 u4 4) u68 68),Z2271,Z2271⟩,Z3452⟩,⟨⟨(R u12 (R Z571 u4 4) 12),(R (R Z5065 u84 84) u86 86),(R u12 (R Z571 u4 4) 12),(R u12 (R Z571 u4 4) 12)⟩,⟨Z1756,(R Z5638 u96 96),Z1756,Z1756⟩,⟨Z2487,Z6949,Z2487,Z2487⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R Z5208 u86 86) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5770,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7204,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),Z5453,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z6760 u4 4) u68 68),Z2198,Z2198⟩,⟨(R (R Z3095 u52 52) u58 58),Z7750,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4969 u78 78) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1566,(R Z5580 u93 93),Z1566,Z1566⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6849 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5101 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1813,Z5664,Z1813,Z1813⟩,⟨(R u121 Z2544 121),Z6985,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩,⟨⟨Z935,(R (R Z5240 u86 86) u96 96),Z935,Z935⟩,⟨(R u7 Z1995 7),Z5810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4618,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1349,Z5480,Z1349,Z1349⟩,⟨Z2226,(R (R Z6788 u4 4) u68 68),Z2226,Z2226⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4994 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5601 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,(R (R Z6869 u4 4) u68 68),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R u71 Z742 71),(R (R Z5126 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1849,Z5683,Z1849,Z1849⟩,⟨(R (R Z2611 u118 118) u122 122),Z7056,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3833⟩,⟨⟨(R (R Z994 u4 4) u52 52),(R Z5259 u86 86),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨(R Z2053 u56 56),Z5858,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2863,Z7450,Z2863,Z2863⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z4704,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1384,(R (R Z5511 u93 93) u96 96),Z1384,Z1384⟩,⟨(R u12 Z2249 12),(R (R Z6807 u4 4) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3341⟩,⟨⟨Z538,(R Z5037 u78 78),Z538,Z538⟩,⟨Z1726,(R Z5619 u96 96),Z1726,Z1726⟩,⟨Z2446,Z6910,Z2446,Z2446⟩,Z3674⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5156 u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1909,Z5707,Z1909,Z1909⟩,⟨(R u116 Z2649 116),Z7106,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3880⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5301 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,(R (R Z6725 u4 4) u68 68),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7525,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4468 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),(R Z5437 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R (R Z6748 u4 4) u68 68),Z2164,Z2164⟩,⟨(R u121 Z3045 121),Z7690,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R (R Z4930 u78 78) u86 86),Z334,Z334⟩,⟨(R u90 Z1424 90),(R Z5544 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2280,(R (R Z6835 u4 4) u68 68),Z2280,Z2280⟩,Z3458⟩,⟨⟨Z605,(R (R Z5069 u84 84) u86 86),Z605,Z605⟩,⟨Z1760,(R Z5643 u96 96),Z1760,Z1760⟩,⟨(R (R Z2503 u110 110) u128 128),Z6961,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3738⟩,⟨⟨Z876,(R Z5220 u86 86),Z876,Z876⟩,⟨Z1963,Z5778,Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z7248,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1317 90),Z5462,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2210,(R (R Z6769 u4 4) u68 68),Z2210,Z2210⟩,⟨(R (R Z3120 u122 122) u128 128),Z7772,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4980 u78 78) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5588 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2332,(R (R Z6853 u4 4) u68 68),Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z5668,Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z6994,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨Z958,(R (R Z5245 u86 86) u96 96),Z958,Z958⟩,⟨(R u71 Z2012 71),Z5826,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2842,Z7366,Z2842,Z2842⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4646,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1363,Z5488,Z1363,Z1363⟩,⟨Z2233,(R (R Z6793 u4 4) u68 68),Z2233,Z2233⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z465 u26 26),(R Z5000 u78 78),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1692 65),(R Z5606 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,(R (R Z6878 u4 4) u68 68),Z2429,Z2429⟩,Z3619⟩,⟨⟨(R u71 Z749 71),(R Z5130 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1861 116),Z5688,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2632,Z7064,Z2632,Z2632⟩,Z3840⟩,⟨⟨Z1032,(R Z5270 u86 86),Z1032,Z1032⟩,⟨(R u120 Z2062 120),Z5871,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2869,Z7475,Z2869,Z2869⟩,Z4342⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4730,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R (R Z5516 u93 93) u96 96),Z1389,Z1389⟩,⟨Z2253,(R (R Z6812 u4 4) u68 68),Z2253,Z2253⟩,Z3378⟩,⟨⟨(R Z544 u76 76),(R Z5045 u78 78),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1740,(R Z5624 u96 96),Z1740,Z1740⟩,⟨Z2451,Z6920,Z2451,Z2451⟩,Z3689⟩,⟨⟨(R u1 Z817 1),(R Z5166 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,Z5730,Z1920,Z1920⟩,⟨Z2657,Z7124,Z2657,Z2657⟩,Z3947⟩,⟨⟨(R u7 Z1139 7),(R Z5312 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R (R Z6730 u4 4) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),Z7572,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,(R Z5442 u96 96),Z1194,Z1194⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6752 u4 4) u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3055 121),Z7717,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4954 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5557 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2290 u76 76),(R (R Z6840 u4 4) u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3498⟩,⟨⟨(R Z647 u78 78),(R (R Z5089 u84 84) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1764,(R Z5649 u96 96),Z1764,Z1764⟩,⟨Z2507,Z6972,Z2507,Z2507⟩,Z3756⟩,⟨⟨(R Z889 u26 26),(R (R Z5224 u86 86) u93 93),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5788,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2757,Z7297,Z2757,Z2757⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5467,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2217,(R (R Z6779 u4 4) u68 68),Z2217,Z2217⟩,⟨Z3231,Z7833,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4984 u78 78) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u96 96),(R Z5592 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6858 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R (R Z5117 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z5673,Z1823,Z1823⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7005,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R Z967 u84 84),(R Z5249 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2853 120),Z7413,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4206 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨Z2239,(R (R Z6798 u4 4) u68 68),Z2239,Z2239⟩,Z3317⟩,⟨⟨Z493,(R Z5016 u78 78),Z493,Z493⟩,⟨(R u65 Z1700 65),(R Z5610 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,Z6891,Z2433,Z2433⟩,Z3645⟩,⟨⟨(R u12 Z770 12),(R Z5136 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R Z2637 u52 52),Z7073,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3859⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5279 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2069,(R (R Z6716 u4 4) u68 68),Z2069,Z2069⟩,⟨(R u120 Z2914 120),Z7502,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4906 u78 78) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z5521 u93 93),Z1393,Z1393⟩,⟨(R u12 Z2257 12),(R (R Z6817 u4 4) u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3386⟩,⟨⟨(R u12 Z552 12),(R Z5056 u78 78),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1746,(R Z5628 u96 96),Z1746,Z1746⟩,⟨Z2459,Z6928,Z2459,Z2459⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R Z5176 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u116 Z2694 116),Z7173,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4064 u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z5422 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z6734 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7593,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4444 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4451 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1163 71),(R Z5429 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R Z6740 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7645,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4915 u78 78) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u12 Z1402 12),(R Z5526 u93 93),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2262 12),(R (R Z6825 u4 4) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3437⟩,⟨⟨(R u12 Z562 12),(R (R Z5062 u84 84) u86 86),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1753,(R Z5634 u96 96),Z1753,Z1753⟩,⟨(R u64 Z2473 64),Z6937,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),(R Z5186 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7192,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5449,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R (R Z6757 u4 4) u68 68),Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z7743,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4965 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z5575 u93 93),Z1554,Z1554⟩,⟨Z2295,(R (R Z6845 u4 4) u68 68),Z2295,Z2295⟩,Z3512⟩,⟨⟨Z654,(R Z5096 u84 84),Z654,Z654⟩,⟨Z1773,Z5659,Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z6978,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨Z921,(R (R Z5237 u86 86) u96 96),Z921,Z921⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7306,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4614,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2223,(R (R Z6785 u4 4) u68 68),Z2223,Z2223⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4990 u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1627 u30 30),(R Z5598 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2402,(R (R Z6865 u4 4) u68 68),Z2402,Z2402⟩,Z3593⟩,⟨⟨(R u71 Z736 71),(R (R Z5122 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5680,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 Z2590 116),Z7037,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3824⟩,⟨⟨Z975,(R Z5256 u86 86),Z975,Z975⟩,⟨Z2035,Z5848,Z2035,Z2035⟩,⟨(R u120 Z2859 120),Z7446,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4235 u86 86)⟩⟩,⟨⟨⟨Z269,Z4695,Z269,Z269⟩,⟨Z1377,Z5508,Z1377,Z1377⟩,⟨Z2244,(R (R Z6803 u4 4) u68 68),Z2244,Z2244⟩,Z3328⟩,⟨⟨(R u12 Z503 12),(R Z5029 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1712,(R Z5616 u96 96),Z1712,Z1712⟩,⟨Z2441,Z6902,Z2441,Z2441⟩,Z3663⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5150 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1902,Z5700,Z1902,Z1902⟩,⟨(R u116 Z2645 116),Z7091,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3866⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5291 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2075 120),(R (R Z6721 u4 4) u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2941 57),Z7513,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4464 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1171 71),(R Z5434 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6744 u4 4) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1412,(R Z5531 u93 93),Z1412,Z1412⟩,⟨Z2273,(R (R Z6832 u4 4) u68 68),Z2273,Z2273⟩,Z3454⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R (R Z5066 u84 84) u86 86),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨Z1757,(R Z5639 u96 96),Z1757,Z1757⟩,⟨Z2489,Z6950,Z2489,Z2489⟩,Z3733⟩,⟨⟨Z859,(R (R Z5209 u86 86) u96 96),Z859,Z859⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7205,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4535,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),Z5454,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R (R Z6761 u4 4) u68 68),Z2204,Z2204⟩,⟨(R u116 Z3105 116),Z7751,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4977 u78 78) u93 93),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1578,(R Z5582 u93 93),Z1578,Z1578⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6850 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1814,Z5665,Z1814,Z1814⟩,⟨(R u121 Z2547 121),Z6988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨Z938,(R (R Z5241 u86 86) u96 96),Z938,Z938⟩,⟨(R u7 Z1996 7),Z5812,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z7343,Z2836,Z2836⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z194,Z4631,Z194,Z194⟩,⟨Z1355,Z5484,Z1355,Z1355⟩,⟨Z2228,(R (R Z6789 u4 4) u68 68),Z2228,Z2228⟩,(R Z3263 u125 125)⟩,⟨⟨Z436,(R Z4995 u78 78),Z436,Z436⟩,⟨(R u1 Z1674 1),(R Z5602 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2423,(R (R Z6870 u4 4) u68 68),Z2423,Z2423⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R Z5127 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1850 116),Z5685,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2613,Z7058,Z2613,Z2613⟩,Z3835⟩,⟨⟨(R (R Z995 u4 4) u52 52),(R Z5260 u86 86),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R Z2054 u56 56),Z5862,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2865,Z7457,Z2865,Z2865⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4706,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1386,(R (R Z5512 u93 93) u96 96),Z1386,Z1386⟩,⟨Z2250,(R (R Z6808 u4 4) u68 68),Z2250,Z2250⟩,Z3372⟩,⟨⟨(R Z540 u76 76),(R Z5038 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1728,(R Z5620 u96 96),Z1728,Z1728⟩,⟨Z2448,Z6917,Z2448,Z2448⟩,Z3675⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5158 u84 84),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1911,Z5715,Z1911,Z1911⟩,⟨Z2651,Z7107,Z2651,Z2651⟩,Z3881⟩,⟨⟨Z1129,(R Z5303 u86 86),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z6726 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7530,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4474,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1177,(R Z5438 u96 96),Z1177,Z1177⟩,⟨Z2166,(R (R Z6749 u4 4) u68 68),Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z7691,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4935 u78 78) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5549 u93 93),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2282,(R (R Z6836 u4 4) u68 68),Z2282,Z2282⟩,Z3488⟩,⟨⟨Z609,(R (R Z5071 u84 84) u86 86),Z609,Z609⟩,⟨Z1761,(R Z5645 u96 96),Z1761,Z1761⟩,⟨(R (R Z2504 u110 110) u128 128),Z6963,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3739⟩,⟨⟨Z877,(R Z5221 u86 86),Z877,Z877⟩,⟨(R (R Z1971 u110 110) u118 118),Z5781,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7293,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4571,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5463,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2212,(R (R Z6772 u4 4) u68 68),Z2212,Z2212⟩,⟨Z3211,Z7804,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4981 u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5589 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2334,(R (R Z6855 u4 4) u68 68),Z2334,Z2334⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R (R Z5114 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2556,Z6995,Z2556,Z2556⟩,Z3791⟩,⟨⟨Z961,(R (R Z5246 u86 86) u96 96),Z961,Z961⟩,⟨(R u71 Z2013 71),Z5827,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2848 u56 56),Z7401,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4202 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1364,Z5492,Z1364,Z1364⟩,⟨Z2236,(R (R Z6794 u4 4) u68 68),Z2236,Z2236⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u90 Z476 90),(R Z5010 u78 78),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1694 65),(R Z5607 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,(R (R Z6880 u4 4) u68 68),Z2430,Z2430⟩,Z3620⟩,⟨⟨(R u71 Z751 71),(R Z5131 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1866 u68 68),Z5689,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2633,Z7068,Z2633,Z2633⟩,Z3841⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5275 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u120 Z2064 120),(R (R Z6713 u4 4) u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2877,Z7479,Z2877,Z2877⟩,Z4350⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4731,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,(R (R Z5517 u93 93) u96 96),Z1390,Z1390⟩,⟨Z2254,(R (R Z6813 u4 4) u68 68),Z2254,Z2254⟩,Z3382⟩,⟨⟨(R u12 Z547 12),(R Z5046 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1741,(R Z5625 u96 96),Z1741,Z1741⟩,⟨Z2452,Z6922,Z2452,Z2452⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R Z5170 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,Z5736,Z1921,Z1921⟩,⟨Z2659,Z7133,Z2659,Z2659⟩,Z3955⟩,⟨⟨(R u7 Z1141 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z7582,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1205 u56 56),Z5443,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6753 u4 4) u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3056 121),Z7729,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4956 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5558 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2291 u76 76),(R (R Z6841 u4 4) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3500⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5090 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1765,(R Z5652 u96 96),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6973,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R u90 Z899 90),(R (R Z5233 u86 86) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5789,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2758,Z7298,Z2758,Z2758⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4586,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5468,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2219,(R (R Z6780 u4 4) u68 68),Z2219,Z2219⟩,(R Z3237 u61 61)⟩,⟨⟨(R u65 Z418 65),(R (R Z4985 u78 78) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1611,(R Z5593 u96 96),Z1611,Z1611⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6859 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3575⟩,⟨⟨(R u7 Z719 7),(R (R Z5118 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,Z5674,Z1829,Z1829⟩,⟨(R (R Z2584 u52 52) u58 58),Z7009,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3805⟩,⟨⟨(R Z968 u84 84),(R Z5250 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),Z5837,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2854 120),Z7419,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4208 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4667,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z5498,Z1373,Z1373⟩,⟨Z2240,(R (R Z6799 u4 4) u68 68),Z2240,Z2240⟩,Z3319⟩,⟨⟨(R u12 Z496 12),(R Z5019 u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1701 65),(R Z5611 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z6892,Z2434,Z2434⟩,Z3651⟩,⟨⟨(R u12 Z771 12),(R Z5137 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R u116 Z2640 116),Z7075,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3860⟩,⟨⟨Z1077,(R Z5281 u86 86),Z1077,Z1077⟩,⟨(R u120 Z2070 120),(R (R Z6717 u4 4) u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7503,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z4908 u78 78) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1394,(R Z5522 u93 93),Z1394,Z1394⟩,⟨(R u12 Z2258 12),(R (R Z6818 u4 4) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3388⟩,⟨⟨(R u12 Z553 12),(R (R Z5058 u84 84) u86 86),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1749,(R Z5630 u96 96),Z1749,Z1749⟩,⟨(R u64 Z2462 64),Z6929,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3710⟩,⟨⟨(R u65 Z843 65),(R Z5177 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5752,Z1925,Z1925⟩,⟨(R u116 Z2695 116),Z7174,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u7 Z1148 7),(R Z5424 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7633,Z3018,Z3018⟩,(R Z4446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4456 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1165 71),(R Z5431 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,(R (R Z6741 u4 4) u68 68),Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z7646,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4917 u78 78) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1403,(R Z5527 u93 93),Z1403,Z1403⟩,⟨Z2269,(R (R Z6829 u4 4) u68 68),Z2269,Z2269⟩,Z3439⟩,⟨⟨(R u12 Z565 12),(R (R Z5063 u84 84) u86 86),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1754,(R Z5636 u96 96),Z1754,Z1754⟩,⟨(R u64 Z2474 64),Z6939,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3718⟩,⟨⟨(R u65 Z853 65),(R Z5188 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1946 u46 46),Z5768,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7193,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5450,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2194,(R (R Z6758 u4 4) u68 68),Z2194,Z2194⟩,⟨Z3069,Z7748,Z3069,Z3069⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1557,(R Z5576 u93 93),Z1557,Z1557⟩,⟨Z2310,(R (R Z6847 u4 4) u68 68),Z2310,Z2310⟩,Z3515⟩,⟨⟨Z657,(R Z5097 u84 84),Z657,Z657⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6982,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨Z924,(R (R Z5238 u86 86) u96 96),Z924,Z924⟩,⟨(R u7 Z1992 7),Z5805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7310,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1346,Z5477,Z1346,Z1346⟩,⟨Z2224,(R (R Z6786 u4 4) u68 68),Z2224,Z2224⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4992 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R Z5599 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,(R (R Z6866 u4 4) u68 68),Z2404,Z2404⟩,Z3594⟩,⟨⟨(R u71 Z739 71),(R (R Z5123 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1845,Z5681,Z1845,Z1845⟩,⟨Z2596,Z7054,Z2596,Z2596⟩,Z3825⟩,⟨⟨Z981,(R Z5257 u86 86),Z981,Z981⟩,⟨Z2041,Z5852,Z2041,Z2041⟩,⟨(R u120 Z2860 120),Z7447,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨Z270,Z4702,Z270,Z270⟩,⟨Z1378,(R (R Z5509 u93 93) u96 96),Z1378,Z1378⟩,⟨Z2245,(R (R Z6805 u4 4) u68 68),Z2245,Z2245⟩,Z3337⟩,⟨⟨Z519,(R Z5034 u78 78),Z519,Z519⟩,⟨Z1723,(R Z5617 u96 96),Z1723,Z1723⟩,⟨Z2443,Z6903,Z2443,Z2443⟩,Z3671⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5151 u84 84),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1903,Z5701,Z1903,Z1903⟩,⟨(R u116 Z2646 116),Z7096,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3868⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5296 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u120 Z2076 120),(R (R Z6723 u4 4) u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2945 57),Z7518,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4466 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R Z5435 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6745 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7674,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4925 u78 78) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u12 Z1413 12),(R Z5540 u93 93),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2274,(R (R Z6833 u4 4) u68 68),Z2274,Z2274⟩,Z3455⟩,⟨⟨Z599,(R (R Z5067 u84 84) u86 86),Z599,Z599⟩,⟨Z1758,(R Z5641 u96 96),Z1758,Z1758⟩,⟨Z2498,Z6952,Z2498,Z2498⟩,Z3735⟩,⟨⟨Z864,(R Z5210 u86 86),Z864,Z864⟩,⟨Z1954,Z5773,Z1954,Z1954⟩,⟨Z2719,Z7206,Z2719,Z2719⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5458,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2207,(R (R Z6763 u4 4) u68 68),Z2207,Z2207⟩,⟨(R u116 Z3106 116),Z7753,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4978 u78 78) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1597,(R Z5586 u93 93),Z1597,Z1597⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6851 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3533⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5103 u84 84) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z6992,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨Z940,(R (R Z5242 u86 86) u96 96),Z940,Z940⟩,⟨(R u71 Z2007 71),Z5816,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2837,Z7358,Z2837,Z2837⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2230,(R (R Z6790 u4 4) u68 68),Z2230,Z2230⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z440,(R Z4996 u78 78),Z440,Z440⟩,⟨(R u1 Z1675 1),(R Z5603 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2426,(R (R Z6874 u4 4) u68 68),Z2426,Z2426⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5128 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1852 116),Z5686,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2626,Z7059,Z2626,Z2626⟩,Z3837⟩,⟨⟨(R (R Z996 u4 4) u52 52),(R Z5262 u86 86),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z2058,Z5864,Z2058,Z2058⟩,⟨Z2866,Z7464,Z2866,Z2866⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z4707,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1387,(R (R Z5514 u93 93) u96 96),Z1387,Z1387⟩,⟨(R u12 Z2251 12),(R (R Z6810 u4 4) u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3373⟩,⟨⟨(R Z541 u76 76),(R Z5040 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1729,(R Z5621 u96 96),Z1729,Z1729⟩,⟨Z2449,Z6918,Z2449,Z2449⟩,Z3677⟩,⟨⟨Z811,(R Z5163 u84 84),Z811,Z811⟩,⟨Z1914,Z5718,Z1914,Z1914⟩,⟨Z2652,Z7110,Z2652,Z2652⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5305 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z6727 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7531,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R Z5439 u96 96),Z1182,Z1182⟩,⟨Z2171,(R (R Z6750 u4 4) u68 68),Z2171,Z2171⟩,⟨(R u121 Z3047 121),Z7696,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4952 u78 78) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R Z5550 u93 93),Z1461,Z1461⟩,⟨Z2285,(R (R Z6838 u4 4) u68 68),Z2285,Z2285⟩,Z3489⟩,⟨⟨Z618,(R (R Z5072 u84 84) u86 86),Z618,Z618⟩,⟨Z1762,(R Z5646 u96 96),Z1762,Z1762⟩,⟨(R Z2505 u128 128),Z6964,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3741⟩,⟨⟨Z887,(R (R (R Z5222 u86 86) u93 93) u96 96),Z887,Z887⟩,⟨(R Z1973 u118 118),Z5782,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7294,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5464,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2214,(R (R Z6775 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u64 Z3218 64),Z7808,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4982 u78 78) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5590 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2336,(R (R Z6856 u4 4) u68 68),Z2336,Z2336⟩,Z3551⟩,⟨⟨(R u7 Z713 7),(R (R Z5115 u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨Z2560,Z6996,Z2560,Z2560⟩,Z3792⟩,⟨⟨(R Z964 u84 84),(R Z5247 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z5830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u56 56),Z7407,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4203 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1365,Z5493,Z1365,Z1365⟩,⟨Z2237,(R (R Z6795 u4 4) u68 68),Z2237,Z2237⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u90 Z486 90),(R Z5012 u78 78),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1695 65),(R Z5608 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,Z6887,Z2431,Z2431⟩,Z3632⟩,⟨⟨Z758,(R Z5132 u84 84),Z758,Z758⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R Z2634 u52 52),Z7070,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3854⟩,⟨⟨(R Z1072 u86 86),(R Z5277 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2067,(R (R Z6714 u4 4) u68 68),Z2067,Z2067⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7491,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4354⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4732,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,(R (R Z5519 u93 93) u96 96),Z1391,Z1391⟩,⟨(R u12 Z2255 12),(R (R Z6814 u4 4) u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3384⟩,⟨⟨(R u12 Z549 12),(R Z5049 u78 78),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1743,(R Z5626 u96 96),Z1743,Z1743⟩,⟨Z2453,Z6923,Z2453,Z2453⟩,Z3696⟩,⟨⟨(R u1 Z825 1),(R Z5171 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1922,Z5741,Z1922,Z1922⟩,⟨Z2665,Z7141,Z2665,Z2665⟩,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5419 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7588,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4442 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4494,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5446,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2186 u122 122),(R (R Z6754 u4 4) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3057 121),Z7733,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4959 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),(R (R Z6842 u4 4) u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3501⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5092 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1767,Z5656,Z1767,Z1767⟩,⟨(R u57 Z2512 57),Z6974,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u90 Z910 90),(R (R Z5234 u86 86) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1981 7),Z5794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z7300,Z2761,Z2761⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨Z88,Z4594,Z88,Z88⟩,⟨(R u90 Z1328 90),Z5469,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,(R (R Z6782 u4 4) u68 68),Z2220,Z2220⟩,Z3254⟩,⟨⟨(R u65 Z421 65),(R (R Z4986 u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1612,(R Z5594 u96 96),Z1612,Z1612⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6860 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),(R (R Z5119 u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u52 52),Z5676,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7010,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z969,(R Z5251 u86 86),Z969,Z969⟩,⟨(R u71 Z2022 71),Z5841,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2855 120),Z7430,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4214 u86 86)⟩⟩,⟨⟨⟨Z247,Z4668,Z247,Z247⟩,⟨Z1374,Z5499,Z1374,Z1374⟩,⟨Z2241,(R (R Z6800 u4 4) u68 68),Z2241,Z2241⟩,Z3321⟩,⟨⟨(R u12 Z497 12),(R Z5020 u78 78),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1703 65),(R Z5612 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,Z3656⟩,⟨⟨Z774,(R Z5144 u84 84),Z774,Z774⟩,⟨Z1898,Z5696,Z1898,Z1898⟩,⟨(R u116 Z2642 116),Z7078,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩,⟨⟨Z1079,(R Z5283 u86 86),Z1079,Z1079⟩,⟨Z2071,(R (R Z6718 u4 4) u68 68),Z2071,Z2071⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7506,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4366⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4909 u78 78) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1399,(R Z5523 u93 93),Z1399,Z1399⟩,⟨Z2259,(R (R Z6819 u4 4) u68 68),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1750,(R Z5631 u96 96),Z1750,Z1750⟩,⟨Z2463,Z6932,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R u65 Z845 65),(R Z5181 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z5754,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7178,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4070 u78 78) u96 96)⟩,⟨⟨(R u7 Z1149 7),(R Z5425 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z7634,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4447 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29682 ok29682)
