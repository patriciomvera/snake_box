import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258876825652) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 91262015504392) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 882796790993436704) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 1035953265466703936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 693631310173995020) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8191291225207982391364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)) (node (node (lf 10182981059645083369476) (lf 134706147213320) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125908377182403) (lf 8191291194421656813580) (lf 125908377182403) (lf 125908377182403)) (lf 135805324288199) (lf 3457381)) (node (node (lf 2886000675) (lf 1103489673596534846) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 84664543035414) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 8053587975))) (node (node (node (lf 1335431) (lf 117653516058678) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 909817289648668680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832804037) (lf 999906875724562464) (lf 14832804037) (lf 14832804037)) (lf 3195149)) (node (node (lf 385035) (lf 1053968763756265544) (lf 385035) (lf 385035)) (node (lf 105015911211163) (lf 747674506507763724) (lf 105015911211163) (lf 105015911211163)) (lf 6510338129) (lf 3309887)) (node (node (lf 120407060603027) (lf 134703328296980) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687883331) (lf 891797393312530452) (lf 56630687883331) (lf 56630687883331)) (lf 62129454243941) (lf 3342703)) (node (node (lf 10773348923200854310916) (lf 1103512766159634536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886822541) (lf 936838887815544854) (lf 130305886822541) (lf 130305886822541)) (lf 2023669) (lf 117656804851798))) (node (node (node (lf 2483200005) (lf 102262634971194) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 936842186350477320) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951430) (lf 8560226089090658467876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277079)) (node (node (lf 1433759) (lf 1035944470581657684) (lf 1433759) (lf 1433759)) (node (lf 96111964126363120197550110) (lf 747674506507845644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369789603) (lf 3260747)) (node (node (lf 103914386186381) (lf 134705744511008) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 999889283538255892) (lf 57729259986953) (lf 57729259986953)) (lf 1630363545429098570) (lf 3539321)) (node (node (lf 15503515811) (lf 84664140333064) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 909835981346619414) (lf 14027448523) (lf 14027448523)) (lf 8121147447) (lf 774704905868115996))) (node (node (node (lf 9740205138888510980100) (lf 112158239719488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686289) (lf 936856480001851400) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867210) (lf 8560226092389193351210) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309861)) (node (node (lf 14026940557) (lf 128650914431082) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 8191102043237306908684) (lf 13624713411) (lf 13624713411)) (lf 9003074085041039229092) (lf 3408215)) (node (node (lf 6375858207) (lf 1103496269055787046) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1044939574134423572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906676941) (lf 1008892087498440732)) (node (node (lf 90067113590792198824411146) (lf 91262015422472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843385361) (lf 7305793443383040573466) (lf 62127843385361) (lf 62127843385361)) (lf 16577847487) (lf 94566053494828)))) (node (node (node (node (lf 155659) (lf 7516717108) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 107756703186952) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 855777391849848864) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 112711552868493) (lf 126451891093568) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 765688905285664780) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 8560289158177139441734) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506485)) (node (node (lf 10256777044239291965446) (lf 1103473177566429196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1026937276964839618) (lf 8781695091172493295628) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 127008828350631) (lf 3424615)) (node (node (lf 12013838499) (lf 1103496271069052996) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920055308) (lf 999883785980035094) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129856716849) (lf 112159246352456))) (node (node (node (lf 1335443) (lf 7516717110) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 855775192826560520) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 999907975236206624) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 128650914381896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846779546229620890) (lf 891789696731103244) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101305041) (lf 3195205)) (node (node (lf 120409073868947) (lf 134701180551190) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217821735768159698950) (lf 90162369658900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243913) (lf 3359091)) (node (node (lf 11611185285) (lf 76967961526280) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898083468) (lf 792726996127137814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023651) (lf 1053965467167572064))) (node (node (node (lf 13221601413) (lf 963872582892437562) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 891809487940616200) (lf 16040452267) (lf 16040452267)) (node (lf 1843413) (lf 8191237165519779430438) (lf 1843413) (lf 1843413)) (lf 3195163)) (node (node (lf 1187857) (lf 981902374564741206) (lf 1187857) (lf 1187857)) (node (lf 105015844126878) (lf 936825693675978764) (lf 105015844126878) (lf 105015844126878)) (lf 1876069) (lf 3440973)) (node (node (lf 990895282651873420) (lf 1103486373316771876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874249) (lf 936839987327189012) (lf 57729796874249) (lf 57729796874249)) (lf 131407546245323) (lf 3383707)) (node (node (lf 1368229) (lf 96760244633608) (lf 1368229) (lf 1368229)) (node (lf 13893198023) (lf 936859778536783894) (lf 13893198023) (lf 13893198023)) (lf 2023655) (lf 85769960554524))) (node (node (node (lf 221195) (lf 116556286296128) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 936857579513495560) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 7674737344151785357360) (lf 15101305051) (lf 15101305051)) (lf 3260711)) (node (node (lf 1543675923) (lf 16441933832) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 7231916387398939181068) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3440987)) (node (node (lf 122058542669978) (lf 1103478677137915946) (lf 122058542669978) (lf 122058542669978)) (node (lf 120410282221763) (lf 1044942872669356052) (lf 120410282221763) (lf 120410282221763)) (lf 1957999) (lf 963864887317676076)) (node (node (lf 129204361732267) (lf 108856348950536) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298454544) (lf 8560181047596826542106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16510730430) (lf 94565516705836)))) (node (node (node (node (lf 548883) (lf 116556286296116) (lf 548883) (lf 548883)) (node (lf 103915460059277) (lf 122052099178504) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 891809487940616224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 112158239719496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414164371814563866) (lf 891789696731086860) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321431) (lf 8781695136252470034526) (lf 15101321431) (lf 15101321431)) (lf 3522871)) (node (node (lf 50031738740763) (lf 1103490769752735756) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 96760244650004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805189808295) (lf 3391851)) (node (node (lf 15235080355) (lf 1103496271203270726) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 107756703186966) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488242360368) (lf 954875280248963148))) (node (node (node (lf 1089541) (lf 112158239719478) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 936839987327189000) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 1071984262045827104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 1433745) (lf 1026932873280389196) (lf 1433745) (lf 1433745)) (node (lf 12684992669) (lf 1044912086343401484) (lf 12684992669) (lf 12684992669)) (lf 7181475939) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 1103489671180615706) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 114354578259988) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66527500738633) (lf 3506547)) (node (node (lf 1026915284114751620) (lf 792710503452475400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 891809487940616214) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 125353386246244))) (node (node (node (lf 73735) (lf 126450682888256) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 1071953475719790600) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 8560181054193896308774) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 5435957261) (lf 119854821408858) (lf 5435957261) (lf 5435957261)) (node (lf 1597507) (lf 6125057699778824273932) (lf 1597507) (lf 1597507)) (lf 1603338648727339044) (lf 3342673)) (node (node (lf 2214846487) (lf 1103496268921569316) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 936842186350477332) (lf 1663051) (lf 1663051)) (lf 1071986469458690250) (lf 117656804573195)) (node (node (lf 1908903) (lf 111055640625160) (lf 1908903) (lf 1908903)) (node (lf 16040714439) (lf 882790193923620890) (lf 16040714439) (lf 16040714439)) (lf 2007277) (lf 8043735265026314502172))) (node (node (node (lf 1269899) (lf 117655797940288) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 936859778536783880) (lf 12550824099) (lf 12550824099)) (node (lf 15101305045) (lf 7305793463174249873470) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 14161240211) (lf 134701985955848) (lf 14161240211) (lf 14161240211)) (node (lf 42336097181763) (lf 8191147079233580695564) (lf 42336097181763) (lf 42336097181763)) (lf 61029808365607) (lf 3211615)) (node (node (lf 87046201075363972919820304) (lf 1103509463463952426) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129207314768067) (lf 1044943972181000212) (lf 129207314768067) (lf 129207314768067)) (lf 13503521126143666995246) (lf 116557292929076)) (node (node (lf 6862972516324592599178) (lf 127550328324104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322190992) (lf 792723697592205344) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991329) (lf 954857687056285740)))) (node (node (node (node (lf 1204357) (lf 125352379449396) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 765702099425329160) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 936853181466918944) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 7527046286980775231620) (lf 1035953265466703944) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105016045559963) (lf 1044912086343385100) (lf 105016045559963) (lf 105016045559963)) (lf 14967070927) (lf 3473723)) (node (node (lf 85232590957989897410068490) (lf 16441851924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56629748359235) (lf 127550328324116) (lf 56629748359235) (lf 56629748359235)) (lf 9076843046387410583718) (lf 3162479)) (node (node (lf 1351717) (lf 1103509465611436106) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 127550328406038) (lf 114912724033677) (lf 114912724033677)) (lf 811091) (lf 1026937272333533268))) (node (node (node (lf 4630585349) (lf 125352379449398) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 792726996127137800) (lf 7449468967) (lf 7449468967)) (node (lf 16577716439) (lf 7674701308757696561188) (lf 16577716439) (lf 16577716439)) (lf 3293461)) (node (node (lf 1695883) (lf 981901274516242516) (lf 1695883) (lf 1695883)) (node (lf 35738356244527) (lf 7305604284502109274124) (lf 35738356244527) (lf 35738356244527)) (lf 7181459523) (lf 3457353)) (node (node (lf 18143888236557) (lf 134701314785312) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 765702099425329172) (lf 57729259987013) (lf 57729259987013)) (lf 15638257893) (lf 3408249)) (node (node (lf 10846928735012479320070) (lf 936825693675814920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 891820483057057814) (lf 7449731147) (lf 7449731147)) (lf 2007253) (lf 126451891093515))) (node (node (node (lf 1368199) (lf 963882476215304256) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681342992) (lf 936853181466918920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558295504352788506) (lf 8560289140584953397286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089)) (node (node (lf 3288604689) (lf 1053967664647323748) (lf 3288604689) (lf 3288604689)) (node (lf 5570617411) (lf 7231871351402665394188) (lf 5570617411) (lf 5570617411)) (lf 128108474425541) (lf 3473749)) (node (node (lf 4228112411) (lf 1103478676869480486) (lf 4228112411) (lf 4228112411)) (node (lf 58829174300739) (lf 936845484885409812) (lf 58829174300739) (lf 58829174300739)) (lf 1071985919098699946) (lf 9060679691)) (node (node (lf 1908913) (lf 130849265844232) (lf 1908913) (lf 1908913)) (node (lf 62127843434569) (lf 7305658335394219212826) (lf 62127843434569) (lf 62127843434569)) (lf 1941693) (lf 963856090218020892))) (node (node (node (lf 42334217707533) (lf 119854284357696) (lf 42334217707533) (lf 42334217707533)) (node (lf 169328347856916) (lf 1071971067906097160) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832738461) (lf 8560226103384309628990) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 46731190509573) (lf 134703730999304) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042054213) (lf 8560172032700990390284) (lf 55531042054213) (lf 55531042054213)) (lf 128108608643271) (lf 3342687)) (node (node (lf 2617548835) (lf 1103496269726875696) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 999913472794427412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943847) (lf 9060614198)) (node (node (lf 8633913991695749628042) (lf 891797393312530440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 936838887815544864) (lf 1728595) (lf 1728595)) (lf 794689) (lf 1026915281094344748))))) (node (node (node (node (node (lf 155653) (lf 116553870213172) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 93461307195400) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 891803990382395424) (lf 5839151171) (lf 5839151171)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 125351842578496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 76967961591820) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913153249393756520478) (lf 8560226106682844512324) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3391797)) (node (node (lf 47832447049751) (lf 134699569807372) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377247941) (lf 8560226075896518934540) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863) (lf 3506533)) (node (node (lf 6644097059) (lf 1103509464806129726) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 882790193923571734) (lf 44535388872717) (lf 44535388872717)) (lf 1076488969238724782) (lf 9060679744))) (node (node (node (lf 1597575) (lf 125351036977206) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 936838887815544840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364932) (lf 1044942872669356064) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244301)) (node (node (lf 385055) (lf 126451354222664) (lf 385055) (lf 385055)) (node (lf 855787295844221098) (lf 765688905285681164) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332689952801) (lf 3350935)) (node (node (lf 120409073885339) (lf 134703462531092) (lf 120409073885339) (lf 120409073885339)) (node (lf 98530627489893313900199942) (lf 936833390257324052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755045) (lf 3408241)) (node (node (lf 11611185315) (lf 76967156219912) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898132676) (lf 882796790993436694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007267) (lf 1008926172358901850))) (node (node (node (lf 4630683653) (lf 954865381221662778) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1044928579017981960) (lf 16040468655) (lf 16040468655)) (node (lf 15101255893) (lf 7674638259462424887334) (lf 15101255893) (lf 15101255893)) (lf 3293463)) (node (node (lf 1695903) (lf 1053958869091172436) (lf 1695903) (lf 1695903)) (node (lf 11732417495893935505438) (lf 792710503452639244) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15772475619) (lf 3342667)) (node (node (lf 103364630364300) (lf 1103473179177041956) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729796874309) (lf 792724797103849492) (lf 57729796874309) (lf 57729796874309)) (lf 1630363545429098538) (lf 3187075)) (node (node (lf 15503581351) (lf 2147647496) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 936857579513495574) (lf 14027448519) (lf 14027448519)) (lf 7986798679) (lf 85769960456220))) (node (node (node (lf 1188989884648439812) (lf 1026937269984591936) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318457409680) (lf 999906875724562440) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867162) (lf 7305766433879904206896) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 14027202705) (lf 134699569741832) (lf 14027202705) (lf 14027202705)) (node (lf 15235326147) (lf 8560036924712169029644) (lf 15235326147) (lf 15235326147)) (lf 9003056068993060733092) (lf 3490135)) (node (node (lf 12819095707) (lf 1103503965637296166) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 891820483057057812) (lf 113813212455107) (lf 113813212455107)) (lf 15906676909) (lf 85770967580700)) (node (node (lf 90068884478223274941366282) (lf 93461307113480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 7674728324857902694426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577716415) (lf 837764096744439852)))) (node (node (node (node (lf 286731) (lf 8053588020) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 108856349032456) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 891806189405683744) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 95118293049477) (lf 128650377510976) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638576050203) (lf 792710503452540940) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 8781650087062056714310) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 84023517546408279781031942) (lf 1103475376589717516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 954875284410613892) (lf 2147663892) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941383) (lf 3228009)) (node (node (lf 15235063971) (lf 1103503967650562116) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 91262015504406) (lf 114912724082885) (lf 114912724082885)) (lf 7584161873) (lf 125353386082376))) (node (node (node (lf 1597587) (lf 8053588022) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 882796790993436680) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 1044943972181000224) (lf 65427317907527) (lf 65427317907527)) (lf 3244303)) (node (node (lf 1187979) (lf 8053981256) (lf 1187979) (lf 1187979)) (node (lf 855786745484361882) (lf 909804095509020684) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709958095056) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 134701985955862) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127007486173379) (lf 91262015504404) (lf 127007486173379) (lf 127007486173379)) (lf 66527500755017) (lf 3391859)) (node (node (lf 15369347237) (lf 738667307118723080) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 891806189405683734) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 123154362925152))) (node (node (node (lf 13221798021) (lf 102262635364410) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 909823886718533640) (lf 12819226791) (lf 12819226791)) (node (lf 15034138836) (lf 8560172046994641551398) (lf 15034138836) (lf 15034138836)) (lf 3244315)) (node (node (lf 1140957193) (lf 1026938370838528086) (lf 1140957193) (lf 1140957193)) (node (lf 35738356162593) (lf 999876089398689804) (lf 35738356162593) (lf 35738356162593)) (lf 57731139264581) (lf 3457357)) (node (node (lf 120958896808076) (lf 1103489671851704356) (lf 120958896808076) (lf 120958896808076)) (node (lf 12101532530700077023300) (lf 1044926379994693652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 131407411962059) (lf 9060220939)) (node (node (lf 15637733541) (lf 104457765552136) (lf 15637733541) (lf 15637733541)) (node (lf 14966972619) (lf 1044949469739221014) (lf 14966972619) (lf 14966972619)) (lf 2023639) (lf 85769960620060))) (node (node (node (lf 352267) (lf 981902372551442496) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 999907975236206600) (lf 3557187619) (lf 3557187619)) (node (lf 14832853205) (lf 8560181059691454447664) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 1812111379) (lf 134701180551176) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 7305703363693911605260) (lf 14161633475) (lf 14161633475)) (lf 61029942616135) (lf 3473755)) (node (node (lf 35736342749213) (lf 1103489672254357546) (lf 35736342749213) (lf 35736342749213)) (node (lf 129206375243971) (lf 909835981346619412) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929895) (lf 1008900883591462956)) (node (node (lf 129204227498147) (lf 111055640641544) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085573325) (lf 8560226083593100328986) (lf 123709085573325) (lf 123709085573325)) (lf 16510599358) (lf 94566053576748)))) (node (node (node (node (lf 548899) (lf 981902372551442484) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 127550328406024) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 936845484885409824) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 7526974222789667537028) (lf 116555749425224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414162721943142426) (lf 909804095509004300) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321423) (lf 3359035)) (node (node (lf 50031738707987) (lf 1103496267310956556) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276964839556) (lf 107756703105044) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266394310) (lf 3441003)) (node (node (lf 12013887651) (lf 1103503967784779846) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 108856349032470) (lf 121509793849541) (lf 121509793849541)) (lf 974947) (lf 1008918475777507404))) (node (node (node (lf 872488965) (lf 116556286296118) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 999890383049900040) (lf 4228243499) (lf 4228243499)) (node (lf 14967038163) (lf 7231889378995314442276) (lf 14967038163) (lf 14967038163)) (lf 3178773)) (node (node (lf 1695889) (lf 112158240014412) (lf 1695889) (lf 1695889)) (node (lf 103916332482716) (lf 6051225687487578062860) (lf 103916332482716) (lf 103916332482716)) (lf 6778806307) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 1103490770692259866) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035945575865442438) (lf 122052099178516) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66528037642313) (lf 3539315)) (node (node (lf 1368103) (lf 882782497342062600) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 936845484885409814) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 126452897808486))) (node (node (node (lf 188423) (lf 7516782656) (lf 188423) (lf 188423)) (node (lf 62125695688749) (lf 882809985133166600) (lf 62125695688749) (lf 62125695688749)) (node (lf 1558297154224275530) (lf 7674755353052736733222) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785)) (node (node (lf 2214731785) (lf 123153356292192) (lf 2214731785) (lf 2214731785)) (node (lf 4765294659) (lf 7010501415318493364236) (lf 4765294659) (lf 4765294659)) (lf 13134550210374361710628) (lf 3375445)) (node (node (lf 4228128799) (lf 1103503965503078436) (lf 4228128799) (lf 4228128799)) (node (lf 50033081294923) (lf 882802288551657492) (lf 50033081294923) (lf 50033081294923)) (lf 1071986469458690218) (lf 123154362793995)) (node (node (lf 1450149) (lf 114354578161672) (lf 1450149) (lf 1450149)) (node (lf 16040845519) (lf 891797393312579610) (lf 16040845519) (lf 16040845519)) (lf 2007261) (lf 954848890426392604))) (node (node (node (lf 1400971) (lf 1026940568519524416) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 1044946171204288520) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 8560172060188781084734) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 115460667555987) (lf 134702925594632) (lf 115460667555987) (lf 115460667555987)) (node (lf 46734143692867) (lf 7305766414088694906892) (lf 46734143692867) (lf 46734143692867)) (lf 61029808136231) (lf 3244383)) (node (node (lf 10625756967207516225552) (lf 1103486374122078256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8043708269824413548682) (lf 936859778536783892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110620845065368920025317422) (lf 117656804573236)) (node (node (lf 8633859947400709554314) (lf 84664543035400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912791199888) (lf 855774093314916384) (lf 114912791199888) (lf 114912791199888)) (lf 991297) (lf 963864886311043116)))) (node (node (node (node (lf 1335429) (lf 8053981236) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 792723697592205320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531270608053633044) (lf 1044939574134423584) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293449)) (node (node (lf 253969) (lf 1053967664244621384) (lf 253969) (lf 253969)) (node (lf 103916399583387) (lf 1071933684510261260) (lf 103916399583387) (lf 103916399583387)) (lf 14967070879) (lf 3506491)) (node (node (lf 102815008792731) (lf 134701314785300) (lf 102815008792731) (lf 102815008792731)) (node (lf 47834058006599) (lf 738675003700232212) (lf 47834058006599) (lf 47834058006599)) (lf 9076870068535266164902) (lf 3244399)) (node (node (lf 29140078338083) (lf 1103509466014089296) (lf 29140078338083) (lf 29140078338083)) (node (lf 121510062301325) (lf 765702099425329174) (lf 121510062301325) (lf 121510062301325)) (lf 811059) (lf 1035944471588290644))) (node (node (node (lf 1409392645) (lf 126451891093558) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 882798990016725000) (lf 7449600047) (lf 7449600047)) (node (lf 16577650887) (lf 7674728330355460833316) (lf 16577650887) (lf 16577650887)) (lf 3162391)) (node (node (lf 1302663) (lf 981901275053113428) (lf 1302663) (lf 1302663)) (node (lf 35738356244511) (lf 7453178237092054122508) (lf 35738356244511) (lf 35738356244511)) (lf 15504023779) (lf 3162443)) (node (node (lf 15944730714125) (lf 134701985955872) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 792723697592205332) (lf 40136939708425) (lf 40136939708425)) (lf 15638249700) (lf 3449251)) (node (node (lf 10847144907794593103878) (lf 999876089398525960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 936856480001851414) (lf 6375989319) (lf 6375989319)) (lf 2023543) (lf 9060679792))) (node (node (node (lf 1630343) (lf 1026932871938015296) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 1044939574134423560) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510733373595) (lf 8781650069469870669862) (lf 121510733373595) (lf 121510733373595)) (lf 3326241)) (node (node (lf 5436088337) (lf 1053967665184194660) (lf 5436088337) (lf 5436088337)) (node (lf 6644359235) (lf 7305658327697637818380) (lf 6644359235) (lf 6644359235)) (lf 130307766132933) (lf 3490133)) (node (node (lf 6375596059) (lf 1103486373450989606) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1044931877552914452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726117) (lf 918820094950866972)) (node (node (lf 127555161342116) (lf 84664140349448) (lf 127555161342116) (lf 127555161342116)) (node (lf 53331750395977) (lf 7674593216869081333786) (lf 53331750395977) (lf 53331750395977)) (lf 1810621) (lf 1026906485001322524))) (node (node (node (lf 42334217674757) (lf 119854821228608) (lf 42334217674757) (lf 42334217674757)) (node (lf 1387137825643986964) (lf 1044957166320730120) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7453376426261984362564) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 46732801187861) (lf 134704133701640) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 7453376395475658784780) (lf 55531042086981) (lf 55531042086981)) (lf 135805726957799) (lf 3514795)) (node (node (lf 2885984291) (lf 1103503966308384816) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1044949469739221012) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 9060679734)) (node (node (lf 1417261) (lf 909811792090447880) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1044925280483049504) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 1035922480349102124))))) (node (node (node (node (node (lf 286725) (lf 119852807749684) (lf 286725) (lf 286725)) (node (lf 1351106279510458404) (lf 96760244731912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151123) (lf 936839987327189024) (lf 5839151123) (lf 5839151123)) (lf 3293443)) (node (node (lf 95118293082253) (lf 125352379449408) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 738667307118788620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 8560289157077627813956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 10256632915856606773254) (lf 134699569905676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311429) (lf 8781587004781436207116) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526599) (lf 3539301)) (node (node (lf 11208532131) (lf 1103490773510832196) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104516) (lf 891797393312530454) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129856913489) (lf 8053587979))) (node (node (node (lf 1204363) (lf 126450682822710) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 765703198936973320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 909835981346619424) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 647199) (lf 126451891093576) (lf 647199) (lf 647199)) (node (lf 855787295844221082) (lf 792710503452557324) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101321437) (lf 3547567)) (node (node (lf 120407194820755) (lf 134704133701652) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 999883785980035092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273498697) (lf 3457393)) (node (node (lf 15369281699) (lf 76967290437640) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132620) (lf 891803990382395414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007251) (lf 1026943869403299936))) (node (node (node (lf 4630814725) (lf 102262635036730) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 855780690384781320) (lf 11745452199) (lf 11745452199)) (node (lf 1761493) (lf 7305793449980110340134) (lf 1761493) (lf 1761493)) (lf 3326231)) (node (node (lf 1695919) (lf 116556286525524) (lf 1695919) (lf 1695919)) (node (lf 12819325103) (lf 882782497342226444) (lf 12819325103) (lf 12819325103)) (lf 15772442819) (lf 3375437)) (node (node (lf 120956816408716) (lf 1103475378200330276) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535120437257) (lf 882796790993436692) (lf 44535120437257) (lf 44535120437257)) (lf 1630363545428901930) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 90162369560584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 999907975236206614) (lf 14966989007) (lf 14966989007)) (lf 7986798647) (lf 85769960472604))) (node (node (node (lf 1188989885118226438) (lf 1053958868151468096) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1466419) (lf 1044942872669356040) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 7674728336952530599984) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 114361021636748) (lf 16441835528) (lf 114361021636748) (lf 114361021636748)) (node (lf 13624729795) (lf 7305676342096147333132) (lf 13624729795) (lf 13624729795)) (lf 9003074083391570215076) (lf 3359067)) (node (node (lf 14966579355) (lf 1103509463195516966) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 936856480001851412) (lf 120410416455883) (lf 120410416455883)) (lf 15906480301) (lf 85770967646236)) (node (node (lf 90068884532267569981440010) (lf 96760244649992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 7453376403172240179226) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16040845503) (lf 954857684640202796)))) (node (node (node (node (lf 548875) (lf 8053653556) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 111055640723464) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 1044928579017981984) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 112710479093893) (lf 128650914381888) (lf 112710479093893) (lf 112710479093893)) (node (lf 1414164371814629418) (lf 855760899175251980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 8781695123058330501190) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 1269787) (lf 1103478675124649996) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 90162369576980) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805726941351) (lf 3309929)) (node (node (lf 11476983971) (lf 1103509465208782916) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 96760244731926) (lf 121510062301387) (lf 121510062301387)) (lf 62129454063665) (lf 9060614216))) (node (node (node (lf 1597603) (lf 116553870278710) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 891803990382395400) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 936859778536783904) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 1187975) (lf 954875279242330188) (lf 1187975) (lf 1187975)) (node (lf 12685107373) (lf 936825693675896844) (lf 12685107373) (lf 12685107373)) (lf 1859683) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 134703328296982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 963883583311200390) (lf 107756703186964) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528037642341) (lf 3424627)) (node (node (lf 15369281669) (lf 747674506507681800) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 936842186350477334) (lf 5436465227) (lf 5436465227)) (lf 2023603) (lf 123154362990688))) (node (node (node (lf 107763146522757) (lf 116553870278720) (lf 107763146522757) (lf 107763146522757)) (node (lf 16040452263) (lf 936845484885409800) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 7674737338654227218470) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 2214731789) (lf 1035945570093285462) (lf 2214731789) (lf 2214731789)) (node (lf 4362592289) (lf 1044912086343483404) (lf 4362592289) (lf 4362592289)) (lf 57731139018789) (lf 3178833)) (node (node (lf 1302559) (lf 1103490771363348516) (lf 1302559) (lf 1302559)) (node (lf 12101532530700077023240) (lf 792726996127137812) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 131407411765419) (lf 112159246352395)) (node (node (lf 1450151) (lf 107756703088648) (lf 1450151) (lf 1450151)) (node (lf 16040714443) (lf 738675003700281370) (lf 16040714443) (lf 16040714443)) (lf 16577781975) (lf 918820093944234012))) (node (node (node (lf 614411) (lf 1035945568885194816) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 1044943972181000200) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 7674755358550294872112) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 1812127763) (lf 134701314785288) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 7453277316283856453644) (lf 15235375299) (lf 15235375299)) (lf 61029942616103) (lf 3490139)) (node (node (lf 10625612834976808796176) (lf 1103490771766001706) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129207314784459) (lf 936857579513495572) (lf 129207314784459) (lf 129207314784459)) (lf 62129856929871) (lf 1026915282100977708)) (node (node (lf 129205167038635) (lf 114354578178056) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 747687700647411744) (lf 123709085556881) (lf 123709085556881)) (lf 15973728446) (lf 94566053642284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117655797940276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 130849265942536) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 1044931877552914464) (lf 186922681647172) (lf 186922681647172)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 116556286296136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105016045559987) (lf 936825693675880460) (lf 105016045559987) (lf 105016045559987)) (lf 15101321375) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 1103503963892465676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 108856348950548) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3457387)) (node (node (lf 15235113123) (lf 1103509465343000646) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 114354578259990) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 1026932874287022156))) (node (node (node (lf 1409359877) (lf 117655797940278) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 1044926379994693640) (lf 7449468971) (lf 7449468971)) (node (lf 14430134471) (lf 7010555471708161441828) (lf 14430134471) (lf 14430134471)) (lf 3195157)) (node (node (lf 1302667) (lf 963886876006727764) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 6125012663782550487052) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 3342663)) (node (node (lf 1286173) (lf 1103509462390210586) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 127550328406036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282160193960349040712) (lf 3252619)) (node (node (lf 30239724199971) (lf 891789696731021320) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 1044931877552914454) (lf 5302214727) (lf 5302214727)) (lf 1108019663920054450) (lf 126451354222603))) (node (node (node (lf 319495) (lf 8053653568) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 891817184522125320) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 8191291208715307974694) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553)) (node (node (lf 3288473609) (lf 1035953266137808996) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 7305649320498383061004) (lf 5033730115) (lf 5033730115)) (lf 1603336999258325028) (lf 3391829)) (node (node (lf 6375612447) (lf 1103509463061299236) (lf 6375612447) (lf 6375612447)) (node (lf 50032947060803) (lf 891809487940616212) (lf 50032947060803) (lf 50032947060803)) (lf 1071986469458493610) (lf 126452897726475)) (node (node (lf 15637815461) (lf 122052099080200) (lf 15637815461) (lf 15637815461)) (node (lf 8781650092566125297862) (lf 1044919782924877850) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007229) (lf 954848890963263516))) (node (node (node (lf 1663115) (lf 1035947767908483136) (lf 1663115) (lf 1663115)) (node (lf 102266595197074) (lf 999913472794427400) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101304989) (lf 7674737351848366751806) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 46732801122323) (lf 134703328296968) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412161093) (lf 7674701295563557027852) (lf 46734412161093) (lf 46734412161093)) (lf 108203214782563847118798918) (lf 3277151)) (node (node (lf 10625756967207516209168) (lf 1103489672657010736) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8634004080183119200394) (lf 999910174259494932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13503521126143666798638) (lf 126452897726516)) (node (node (lf 8633913991695816810634) (lf 747682203089190920) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123159329751184) (lf 882795691481792544) (lf 123159329751184) (lf 123159329751184)) (lf 925793) (lf 981879284283686956)))) (node (node (node (node (lf 1597573) (lf 102262634922038) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 855774093314916360) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 186922681532436) (lf 891820483057057824) (lf 186922681532436) (lf 186922681532436)) (lf 3326217)) (node (node (lf 385041) (lf 125351842578504) (lf 385041) (lf 385041)) (node (lf 105015911276715) (lf 76967961608204) (lf 105015911276715) (lf 105015911276715)) (lf 8265145767599913156766) (lf 3522875)) (node (node (lf 120407194837147) (lf 134701985955860) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630151028807) (lf 747682203089190932) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 29140078338053) (lf 1103512764549021776) (lf 29140078338053) (lf 29140078338053)) (node (lf 130306155323533) (lf 792723697592205334) (lf 130306155323533) (lf 130306155323533)) (lf 679987) (lf 1008923973335646294))) (node (node (node (lf 2483134469) (lf 8053981238) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 891806189405683720) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 7674737337554715590692) (lf 122609976631495) (lf 122609976631495)) (lf 3211543)) (node (node (lf 1433735) (lf 1026937271326900308) (lf 1433735) (lf 1433735)) (node (lf 35738356211743) (lf 8781343810401557757964) (lf 35738356211743) (lf 35738356211743)) (lf 15772459235) (lf 3195211)) (node (node (lf 18143888187405) (lf 134703328296992) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 891802890870751252) (lf 57729796874311) (lf 57729796874311)) (lf 1925227) (lf 3473785)) (node (node (lf 10847144912193109417990) (lf 1044912086343319560) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 999906875724562454) (lf 7449731143) (lf 7449731143)) (lf 8121147495) (lf 8053981195))) (node (node (node (lf 1188959098322862084) (lf 1035940071326974016) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11216124835161333678096) (lf 891820483057057800) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245001371) (lf 7305703380186586021930) (lf 122610245001371) (lf 122610245001371)) (lf 3178789)) (node (node (lf 5436219409) (lf 125352379547748) (lf 5436219409) (lf 5436219409)) (node (lf 97322144410151951708749891) (lf 7453232280287582666764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 128108474179749) (lf 3539285)) (node (node (lf 4228112407) (lf 1103489671985922086) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 891817184522125332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726093) (lf 954848891969896476)) (node (node (lf 1400875) (lf 2147663880) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 7305676349792728727578) (lf 62127843418185) (lf 62127843418185)) (lf 134156258083004) (lf 85769960947740))) (node (node (node (lf 42334217805837) (lf 123152819290176) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347742228) (lf 1071984262045827080) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909938767) (lf 8560181070686570725444) (lf 52232909938767) (lf 52232909938767)) (lf 3244337)) (node (node (lf 10182836931262867980292) (lf 134705073340424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681115941660810297348) (lf 7674737324360576057356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407277777095) (lf 3375461)) (node (node (lf 3422855203) (lf 1103509463866605616) (lf 3422855203) (lf 3422855203)) (node (lf 44535388921925) (lf 1071971067906097172) (lf 44535388921925) (lf 44535388921925)) (lf 16040943791) (lf 7516717067)) (node (node (lf 26941055131685) (lf 936833390257324040) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 765703198936973344) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 1053936878858616876))))) (node (node (node (node (node (lf 548869) (lf 128649974513716) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 104457765650440) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1044926379994693664) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 112710479126669) (lf 126451354222656) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578646) (lf 747674506507747340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 8781695121958818873412) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473717)) (node (node (lf 10256777031044682629126) (lf 1103472078054785036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182341) (lf 8560289126291302236172) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526567) (lf 3408231)) (node (node (lf 11476967587) (lf 1103492972534120516) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 936833390257324054) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856913457) (lf 9329115200))) (node (node (node (lf 1335435) (lf 128649974513718) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 792724797103849480) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 936857579513495584) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 647215) (lf 128650377510984) (lf 647215) (lf 647215)) (node (lf 855787295844155546) (lf 882782497342144524) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101321425) (lf 3457347)) (node (node (lf 120409073901723) (lf 134705744510996) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217821735768226848774) (lf 1044919782924828692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66528037642343) (lf 3482023)) (node (node (lf 125905692565667) (lf 693631310173929480) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 936839987327189014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219) (lf 1035951068658057312))) (node (node (node (lf 11074117765) (lf 954865383637680186) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 882802288551657480) (lf 12819226795) (lf 12819226795)) (node (lf 1843415) (lf 7674728331454972461094) (lf 1843415) (lf 1843415)) (lf 3162395)) (node (node (lf 7600842271574581133446) (lf 981902374027870294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819325087) (lf 891789696731185164) (lf 12819325087) (lf 12819325087)) (lf 15772442787) (lf 3391821)) (node (node (lf 120958896808090) (lf 1103478676735262756) (lf 120958896808090) (lf 120958896808090)) (node (lf 57729259970569) (lf 891803990382395412) (lf 57729259970569) (lf 57729259970569)) (lf 1630361895557480490) (lf 3416479)) (node (node (lf 11879637157) (lf 91262015406088) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 1044943972181000214) (lf 16040730831) (lf 16040730831)) (lf 7986667575) (lf 85769423683612))) (node (node (node (lf 106507) (lf 116555749425216) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 909835981346619400) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 8191237171017337569328) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 1204243) (lf 16441851912) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 7010555458514021908492) (lf 14161600707) (lf 14161600707)) (lf 9003074085041038983332) (lf 3391835)) (node (node (lf 14966841503) (lf 1103512761730449446) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 999906875724562452) (lf 129206509478091) (lf 129206509478091)) (lf 1067481769849749676) (lf 954857688062918700)) (node (node (lf 102816082665643) (lf 107756703105032) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298487312) (lf 7674737332057157451802) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16510730462) (lf 1053936877918748716)))) (node (node (node (node (lf 286739) (lf 116555749425204) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 114354578259976) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 882802288551657504) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 112711552966797) (lf 8053981248) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814629402) (lf 882782497342128140) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 8560226109981379395658) (lf 15101321435) (lf 15101321435)) (lf 3506487)) (node (node (lf 50031738724379) (lf 1103489670241091596) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276495052932) (lf 91262015422484) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407143297191) (lf 3359083)) (node (node (lf 12013854883) (lf 1103512763743715396) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323595) (lf 104457765650454) (lf 130306155323595) (lf 130306155323595)) (lf 7583965233) (lf 9060679752))) (node (node (node (lf 7158066364012550996100) (lf 8053653558) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 909818389160312840) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 1044949469739221024) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 1302673) (lf 963882478497087564) (lf 1302673) (lf 1302673)) (node (lf 12685107357) (lf 999876089398607884) (lf 12685107357) (lf 12685107357)) (lf 6913040483) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 134705744510998) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035941177349128326) (lf 108856349032468) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454227529) (lf 3473779)) (node (node (lf 125905692565637) (lf 765688905285599240) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 882802288551657494) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 125353386180708))) (node (node (node (lf 1105927) (lf 117653516124224) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 1044931877552914440) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 8191246172719034187814) (lf 52232909905995) (lf 52232909905995)) (lf 3326235)) (node (node (lf 3288473613) (lf 117655798153302) (lf 3288473613) (lf 3288473613)) (node (lf 4362477601) (lf 1071933684510359564) (lf 4362477601) (lf 4362477601)) (lf 1603338648727339076) (lf 3244369)) (node (node (lf 2214846491) (lf 1103492970386636836) (lf 2214846491) (lf 2214846491)) (node (lf 12101532530700077006856) (lf 891806189405683732) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 129207851638955) (lf 116557292929035)) (node (node (lf 15637815463) (lf 108856348934152) (lf 15637815463) (lf 15637815463)) (node (lf 14966972615) (lf 747682203089240090) (lf 14966972615) (lf 14966972615)) (lf 206716307161192) (lf 7896161312436369653788))) (node (node (node (lf 1155211) (lf 117655261069376) (lf 1155211) (lf 1155211)) (node (lf 3691405347) (lf 1071965570347876360) (lf 3691405347) (lf 3691405347)) (node (lf 14832853149) (lf 8560226095687728234544) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 12013756563) (lf 134701583253512) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 7674638245168773726220) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 3162463)) (node (node (lf 10625756950164884652048) (lf 1103496269324222506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314800843) (lf 999907975236206612) (lf 129207314800843) (lf 129207314800843)) (lf 13503521126143666995278) (lf 94567060668460)) (node (node (lf 129205167022243) (lf 122052099096584) (lf 129205167022243) (lf 129205167022243)) (node (lf 123159329751244) (lf 765702099425329184) (lf 123159329751244) (lf 123159329751244)) (lf 991345) (lf 954857686519414828)))) (node (node (node (node (lf 1106053) (lf 119854284357684) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 747687700647411720) (lf 103915728511117) (lf 103915728511117)) (node (lf 186922681647124) (lf 891817184522125344) (lf 186922681647124) (lf 186922681647124)) (lf 3227913)) (node (node (lf 7527046286980976582794) (lf 117655261069384) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105016045559979) (lf 999876089398591500) (lf 105016045559979) (lf 105016045559979)) (lf 14967070935) (lf 3440955)) (node (node (lf 85232590831888008332066826) (lf 1103509461450686476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 47833655337027) (lf 114354578178068) (lf 47833655337027) (lf 47833655337027)) (lf 8781695141208057757862) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 1103512763877933126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 122052099178518) (lf 130306155323589) (lf 130306155323589)) (lf 974899) (lf 963886877550231636))) (node (node (node (lf 2483101701) (lf 119854821228598) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 1071947978161569800) (lf 4228243495) (lf 4228243495)) (node (lf 14967038151) (lf 7674638258362913259556) (lf 14967038151) (lf 14967038151)) (lf 3227925)) (node (node (lf 1433739) (lf 963886876543598676) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 7231817308207136849932) (lf 35738356244535) (lf 35738356244535)) (lf 6913024067) (lf 3408201)) (node (node (lf 18143888236565) (lf 134701180551200) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 747687700647411732) (lf 44535120453701) (lf 44535120453701)) (lf 13282196226605860044872) (lf 3375481)) (node (node (lf 56628540203047) (lf 909804095508938760) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 999903577189629974) (lf 6375989323) (lf 6375989323)) (lf 2007269) (lf 126452897874022))) (node (node (node (lf 581639) (lf 954875276826345536) (lf 581639) (lf 581639)) (node (lf 62125695672337) (lf 909831583300042760) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224209946) (lf 8560226090190170095654) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321)) (node (node (lf 5435957257) (lf 1035953266674679908) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 7674584201973245181964) (lf 5033746499) (lf 5033746499)) (lf 1603338648727093284) (lf 3424597)) (node (node (lf 2080595991) (lf 1103512761596231716) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 909823886718533652) (lf 58829979623499) (lf 58829979623499)) (lf 1062978719843958954) (lf 9060614155)) (node (node (lf 1908901) (lf 127550328307720) (lf 1908901) (lf 1908901)) (node (lf 1712209) (lf 7305649328194964455450) (lf 1712209) (lf 1712209)) (lf 1941725) (lf 8043744272225569259548))) (node (node (node (lf 1155085) (lf 1053962166686400576) (lf 1155085) (lf 1155085)) (node (lf 169328347856932) (lf 1044949469739221000) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832804045) (lf 8560181067388035842110) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 29139004465157) (lf 134703462531080) (lf 29139004465157) (lf 29139004465157)) (node (lf 55530505183301) (lf 7305793435686459179020) (lf 55530505183301) (lf 55530505183301)) (lf 131407277777123) (lf 3318163)) (node (node (lf 1335331) (lf 1103490772168654896) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 1044946171204288532) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 13503521126143398363182) (lf 126452897726518)) (node (node (lf 8633913990596238000266) (lf 882790193923571720) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123159329734800) (lf 891802890870751264) (lf 123159329734800) (lf 123159329734800)) (lf 925761) (lf 981879284820557868)))) (node (node (node (node (lf 1204359) (lf 112155286831158) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 891802890870751240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916741) (lf 936856480001851424) (lf 14295916741) (lf 14295916741)) (lf 3178765)) (node (node (lf 647185) (lf 125352379449416) (lf 647185) (lf 647185)) (node (lf 105015911276699) (lf 738667307118805004) (lf 105015911276699) (lf 105015911276699)) (lf 1843297) (lf 3162431)) (node (node (lf 102814874558611) (lf 134702925594644) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687899719) (lf 882790193923571732) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3309935)) (node (node (lf 55528894341157) (lf 1103509466953613406) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 891802890870751254) (lf 121509793800333) (lf 121509793800333)) (lf 1666396739890462770) (lf 1035945571099918422))) (node (node (node (lf 4630618117) (lf 102262098100282) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 909820588183601160) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068487) (lf 8560181053094384680996) (lf 135804653068487) (lf 135804653068487)) (lf 3227927)) (node (node (lf 1695879) (lf 1035944470044786772) (lf 1695879) (lf 1695879)) (node (lf 34638576148527) (lf 738667307118886924) (lf 34638576148527) (lf 34638576148527)) (lf 15369789635) (lf 3244363)) (node (node (lf 1279039888305635348) (lf 134703462531104) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 936838887815544852) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459) (lf 3506553)) (node (node (lf 88859811120685952352403462) (lf 1476558856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1044942872669356054) (lf 7449862223) (lf 7449862223)) (lf 8121147479) (lf 9329115248))) (node (node (node (lf 9740205138888510980100) (lf 112157702848576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 909834881834975240) (lf 11879702701) (lf 11879702701)) (node (lf 120410684874907) (lf 7674737340853250474026) (lf 120410684874907) (lf 120410684874907)) (lf 3195173)) (node (node (lf 11879456909) (lf 126451891175526) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 7674593209172499939340) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229124) (lf 3359063)) (node (node (lf 6375596055) (lf 1103490771497566246) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 936853181466918932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906726061) (lf 963856091224653852)) (node (node (lf 58827831877675) (lf 90162369576968) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 7305703371390492999706) (lf 62128917192777) (lf 62128917192777)) (lf 16577847519) (lf 94566053478444))) (node (node (node (lf 80999653353768227677749252) (lf 123153356161088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239992635415) (lf 76967290503180) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938719) (lf 7674755369545411149892) (lf 52232909938719) (lf 52232909938719)) (lf 3309873)) (node (node (lf 10182981046450943836164) (lf 134705744510984) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840311491) (lf 8560181039900245147660) (lf 125907840311491) (lf 125907840311491)) (lf 131407277777063) (lf 3391845)) (node (node (lf 6644080675) (lf 1103512762401538096) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921869) (lf 1044957166320730132) (lf 44535388921869) (lf 44535388921869)) (lf 16040911055) (lf 9329049664)) (node (node (lf 26941055131661) (lf 90162369658888) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 792724797103849504) (lf 5704933443) (lf 5704933443)) (lf 3195139) (lf 94566053969964))))))
set_option maxRecDepth 524288 in
private def p24492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5630480148c03180400a45ff8bfe00522fdc5fb00290176069805100b933d602a8cf49a8f053c6cf4cd780e6335a66cc07319b10836039820c9953016c654437380ea0dca04cc06f01310256037809489c316dc2704c9b80b2326a1bac07506e9071602c81c483f301cc0fc41f180e607c20f9c07303e507d603981f4994701cc65141f780e607da197c05b065d024e0378092812301bc048409780de025a26fc5b709bd139e2db84e689c716dc27144e58b6e1392211c5b9084504b6038812c825701c4095413180e204c2198c05b06610cce02d8332865b016c1964cc385ca330a64bc059192d01766a3805c9b3f01a407581370229342e262802e8cef1c9c33b414581aa342a0a1c1450bb6050a6cec5650439350e11680d9059609620acc15900aa0a046a1462789ba0c32054c0a90762128c31387430ca61b340b9825507cd0cd602d83348d431bdc3504d05846e0a0406a815d1a091b0e35186c29b37187c323c7430c8d33e667c81be8cd70f1c1d24605802a1814335410581d204126ccc02b0621365e2fb8172837701540dd40a981ba0ec4054462d8c5a02a26cac0e30786031a6c9c0e3078a031a331c663010536460288d0e9b1f01ac6994d8d850234526c5c6ab0c2536260ec85148d5b19243564d8780063616028805c9b070dec1f9470789ea1cac3834d818c263552250c4a107d1357e16b8d5e9a2f345c0544cf5846233d26bfc0e31ac535f635686bd8e8a1af26b1c073047a031a1bbc07506ed018602880a90c4e1d0c3098061000a356268cc0511ac51abe0548d19020d18ae05486270c561d0c39a86130d5e358e6b1832286f301d41bc4d7b80b208fc0634d79868a0f8a6bbc0511ac535d61408d049ae70a046994d718066020a6b7c6170ce535b606a83b50c0535a61d6805105ae35a26b5c0511ad30cfc1924d6781aa0eec27786029acb1b341f24d63800e017a318c6310151358602881069abf14fc1b04d5d8c2e1b3a301c34100a2180a6adc6270151356667c81ba8e571d1c395859e9aa701446a94d578c2e19f2032cd0d00c9355602880649aa700dc02e4d5181a608ac6824d4f8bf205ba69dc0511a753536165825c9a47128c1f44d0580a2348c37b866b0372003c0028d049a47014430d86431a45345e68b81bc9a9718fc32546c1802a02a436085fe8ceb1bdc33a46b58d461ad26a4cced1a79198e33180a88c5318a40544d479a6a05b26a2c6170c45350e076810483c301ac0f046958e8e1a52698c06f01be085469846078c0e1b42302c6f70c091c96054872500bd183e30786da8dcf1d1c373462f8c5e02a236ac7470da9350613482789a7f09a41474d3d84d209da69dc3470072018269cc3c7018d1a4e13486928cdf1d0c3374d37830213cc0df46678e6a199a69ac6570c2f1cd430b4d0b80aa342a699c05301523464085469384ee33a4147467b8e921a4a338c6710cf6096a310c7450c4133c6678825a99ff167c67f86fc9a63011c0484d2f8e8a19c268bcd170ccd34a602a8d289a27053c09c80a90102198e31387430c3d182e067820304b5181e054860b0c6117f6331866b0bfa181c30986b31a2534b631580a88c0702a4313862b0bfa180c30986af1a27344c0304d2b8e6a1aba694c1810375349e16b842d0651349601980cb1a1d348e02e80030209348603f82591a3f188433dc7450cf5347603a83c1018d346e68c80a89a2b3454054463f8e6a18fa68cc63f1a2f1cd43154d158c5a3314082467f8c0e19fa689c007064918ee3a1863a9a23014c01b80d31a1f0174686c0a90e4b1c943094d019a02198a685c03500b934263a186628c931d1432446ab8e861aaa360c7450c511936326871d0d81341e329816e825f01c409746418c821c743344d05820a0174681c63b1a031d0c30946358e8a18d267fc7490e5133de0398cf6998301d46604cfd80a6041267dc6070cd51c463a3871099f319ac05486070c5d33de12381f499eb06040dc4cf384b233c605486790e4b1d0c313460d8c1a1c92348c47b095504ce03881328c2318443484ce999d21a4a677c18f032216d2307c60f0e7d04fe087813e99db1ce4341c7470d0533ae2e1831f08611a363a4868c99d31d243404ce787fa105a396c72d0b3d1b5e39d86d68d371bb437d869a8dcb1d243724ce5821e0a4a671c4750291338622a859f0dd21cec3964cdf88621b4c36fc7490dbd337613c8cdb8d12183c36d84168d0b1cec342408788f2021c0a44cd9848e07c266bc24503e50fde2ae846d06da0e8a1f7c3ef01660fda66ac3fb0829334e00c802b0615334615282a900e6061c12381f2841b061c10681f099630b946584ccf80ea0f241728378999b096c33187430cf1332e15682a88d3f1d0c34f4cc980b60cbc2e6832c998f1ac4662c71d0c81062e19784f90a0216d205cc0b9017e00ba0c4c189031616d2661c05b07920cb2660c3cb06f132fe3ff82ad109532f61e980c6997711cc1d246ef8e861bba65cc473075132de2b285dc996b0f141fa4cb38b9214ea658c07507920dca655c07505c232aa657c3c3195b016c16f832e99570e2c1e0837299530f0c1964ca788f20ac42ee4ca588f21772651c18d03e1328639c86ff8e8e1bfa64fc4730bb932761ab84589937143c64b4c9984da0adc1464c97831a09140e24c958802114a649c31f0695) (q (ReplayFast.packedGroup 6 0x1ca474fc6db08293a562348e949d3b1c043434e9b84ce09e274ccb2902722a1261ac35306aa1b02573c20103fa2b9a569cad303fe30d274bc4b109a13a5603a8071091e1192749c35708a53a4625881df1d1f0d5c2a34e8d8d161b72745c47b0bd53a2623d845489ef13dc2da4e878e02133a6fbc3b51bed338e69386568b3301bc0388ce28b27164c2cc84308327064c0ca85b49d0b01ac114862e9d0738a415880929afb0ed416b83291afa0d82740c05502f217ea73fc3b905ae13cc1944e7d81da1aba716c37506f211b47164e7b80da0edc37d4e79846e05846964e77819e03644d44e7582c60a840954e738a7a07ca738c3d1066539be1e183f29cdb08f41038e6b830e07c2451c5310a5a228a44ec5270a56148c44e4795896213523c5ce51018e01c415447898f161e2417c87948f170bec17a878a9cd30dfc1be8a8e9ccf17dc4704e658bee2342731cde5064539861d7833f1bca0c9a72fc1fd03c139762c48e5b8a7e19c272cc50f0389395e0ab80ed0229395612082c89ca714fc2ba4e5180e6091c0634e4f8aba154a24bc0ef053e125c0994e4d81d203b45404e4b8bfe1852357c0530d5d35be6b781e09c9307fc723c18103c1391627285610ac60262721c22902f607f40f14e41877a13ac1924e3f8b12097271ec4371c770f3c199431387920c4a68dc1511a36042271cc1630542091c1644e378542336271ac443061538ce23c808f029538c61f984aa9c5f12bc2684e2d8812118a715c2ef08290c4e172832e86130c2400e83129c53038404a4e2780920e54712c2e10615388e345827689170db42454e218daa1bfc26785990829387e20384229c3b0c0c2724ce999d2350270dc1ed19951a5e36b86969c3312f42a84e1788da0db42304e1588de384e09184629c23130401744bf898212fc0174e0f880e11823dcc5ab08c11ed63dc87b49c1b07b42a94e0b84d20a4a3dcc5ef0f71382625885469c0f0ff422c4e0580aa1acc6958cfb1c0734b400581ba9c0301b41dc86fa9bff17642ed83a29bfb11b42334dfb85be0cb26fcc049012532e61bb837905c232e26fbc2d70682379a663c053085a1cbc663810a9beb18ec30f4df3827a01fa160c22d05960b026f8c03901aa0d1c02f4def898615426f6c22d059618bc35082c09bd711d40a54de980720cec6f3c3251bcb362c02f4de388d211cc0968019012536f62b283a69a6f01fc6de816e8d270b2c0a9805c87ff05741408cfc820334dc118818100a201ac01a814501d2184c30a85fb1a1219bc31a8cf51a5207942e2827f050212dc349828f02021a5c1ff871889171024234848b08c136ee2ad8dba9bc304ac09780f108c119c60fe817b0ce1181630281ba9a1700dc02f44c7898e342a285c5050a1616d26efc2e905ce16d26eecd01037537261408dc89bb70f0c1974dd983b229ca6ebc3fd08a537560bc8d531a0206e26e9c3d1065d12462e584910bd5374612182629b9f15742ab4d078c76341a6e6c4bd09bd372e10b82629b9303a467e864319f633d26d7c0cb1b5d371e0b382c89b8b09040b38d92997b059c65e4dc38986155a6e0c0351b0936fe0b780811b7b188432a42dd85ba1a9a65ec24f197936ee25e85569b7318dc3114db78b1215d269acd3502dd36d616f84371b670f3c1964d4f9a9e18626d8c26905190e0e1c180809a9f19646a74daf806636126a7cd4f02d9333611584ed0b0e33340dd4d658df6359234ec69d0b3d36b625383f49a97041c6a581169b4336841644dab8aae12f426381b09b5307ec04a4da78c2e017a6d2c3d11959368e30486809b43093c2f34d9f849e087e1e880c68437087c2ec821a8ce308a433881e29b2b13741874d7985120b226b8cd270c4535b60708399012935ae26e8d6785be0c3a6b0c55f0441357e12d85f704b1356e6818d849ab307ec0484d51874217726a6c5cb0922179a69bc0d5045200dc0fe817b03c619ce3398d278c2e3612690c0cf007a080c6904d2387fa0bd420a40a981ba02a2690c0671a41198e03386629a2f01546ac4d1380aa345a688c0cd1a25062e02d818a8e9301b46b647478456359a2fec0570bf91d160a88d108e87035c6bc473b8762348a39ac22d1a991cce0368d5e8e63015c69b472f876e349a082c15102091cb602d8d948e4f05446b0472182a2354238fc3af1ad51c760338d7080c70144031405f80a2017a08ac069022906e602a81b88107019c04141e380d6078a08bc069022d04660348118864b015c192407f80ce01fa1aec06d06b90c8e02b83228653015c194432780ae0c9a0dfc055037d06f602a81bc8217014c085410780a6041a084c05302110d6e036835a86bf01b41af408180ce02020f2c06b03c90d8603683608e331cec39647098e761c22363c7470d8d180639a86008e171cd438546378e6a18da37dc7431ab517ee3a185fa8d771d0c38c46a58e861aea34ec6a50d391a2e352868a8ddb1bec37646e38df61b8a36dc6fb0db5194637d865085bb1c9c16e47158e4e1c52365c7270d951ae639386b88e031c9c38046098e921822387c7490e1d1a8e35187208df31a8c37c46d18d461b4237bc6f70e3d1c3637b870c8cc31bdc33046f58e3a1bd232cc71d0cb117fe3a285fe8d531d14354465f8e8a197a2cfc7330b3d1ca6398859e8d4f1cbc2cf46098e52167a16ec6a705b9) (ReplayFast.packedGroup 6 0x1ea6156812a863b08ac0bc82030cc6020c18e86230cce06ea3d2c059045608a451247998af217a23c8c023002e16e42db830e8f131e243c882f70f31164e05f80ad071e0fca28dc023002e0c3c2b0830a89b7307419f8c1e869f0764633426585de147c2dc805b00b21ce439e86ff0d723c3c1a7851d0b6a15e413287ab0f521cac1ee84b10f260c0c3d244d385621daa16cc7ad0bde1eaa076c51b00b60b645918b6d09a603b4202c79307b30f743d540ed8a360b6402d89cf16462db41a484d30f5a1d4c1a280d71dca01645a3804f01da1114181879d080a1e92076c05b139e0d245b880d71dca2c5402c8b470046005c2258bd3061e136407683d90f55134e16c805b139e2c8c5b6834916e2035c772892316de2c5402c8b470a3602b40118017094a2cbc0a8844917a6136c1878b3d0bba132401b81791aa6185430c865f0cb206840b781fb026a0acc0488a9102720804590829b169d10162df85cf0e721cdc37f86df0b2610c42698403080a00dc0bc8e4b1aa52cc67728023002e2c96224830a96470b6402d8b6f13ab02fc0568dac85b302fc05682d9067e0d044ea8b7b1b5a2dfa4eac2d9067e275476e8b79067e36e40ec8b5f16b1275616c833b18520cfc28d80ad00b2008c00b89d5094e2c5c5a48b65094a2cc4069815108922f4c26d830f167e1774264803702f2354c30a86190cbe19640d0816f03f604d404882b3152a04e41008b2305362d424eacc2916f22d9c2548b3301a633e41bd8397071627545ba8b25076a0b5c77d844d08c20d6c20f86bf17a6185c6a98b4099f302fc05683f293ab034c1bd8399152e272e09c84968833340c39342d9883202fc056844705b23bbc78642d98a36275420c84470f5a1d4c2128059138e26fc027851f1dba274c1d789c302a2036c68d82d9139617944ec479f80b2271c11582db83b2272216cc4f3047234b4695832900220b6c16c8d33050609fc2e786090e6d10664e18059138e27544df805b0046005c67c84a70892274c7728eef067a0cdc18784d90f3e276427984191e23172428e479f894e274c77284491dde008c00b830f01b60cdc19e83af137e1e7c18f853908311e7e02c89c7137e013c3a88d1b0bca272a20cc7b70f361e7c214842f0832183c2e74cf9937e054402c89c713aa239428d80bf0176016c02787530f3a12743d6844b063e10a4217831b080e11ac3d384230b923b744e98eef067a036c2e787390dfe3c3c2da851d04ca179439589cb030608dc1408cf89e1f0bbc25684d9099e1e9228dc0bf015a127c1ef851b1e1b0fd44e94f0b86722982784c4bb09c13c1e10186629e0b1af43324b7d846e35d228dc3df017e02b45be851b06823c0e1fa8b7a8a370f7c05f80ad00b63c0a28bc51b0b52145a5bec3df017e02b402d8b7d1e070fd45b64b7d87be3b745be8db983ae2cfa5becd9516f22d7e02c8b49045603540bc8b17166205446a98d750c262d7c68485e5037613cc5be4d9583b22d62614c023002e16e42db830f12412f4e01180171b292ae60068328892f00cc6b88080887304f46dc443388662f4c09d8ac6886704f409b8ab882130e540a140ed8b6e1324212805b086603b40fd810900b6184c30a863b0cbe041c001800f01d2068459e40ed80b603b430981099aa6370459e40ed80b6013c010863b020e042400480e901da0a0437d8b2116ba08c471b8b4e886702ec02d815d02ae054460b8bd3185210e421984970b693bce1b685509a370a0411b8d1a87bf0f7c7794f0182f23b2a77fc2d706b53bf60ab8e7c9df702ec00f812d194a04ca15cc3fd082a1b4c372867b08aa04dc6a3816d05720a3277ccef71386268c09c89c09def3bdc4d4813b13e53bde09e8137134d3bd60cf84d69de717c43dd4db9810236e407f4ef18d5e11143a84eef80b6275c19e89ce9bcf004c0028de69ddb016c4f8833d13d13bae02d8a13067a282a771c2af1dc53ba625784ce9dcf0fec6754ee580b63b9419f834516c53b9602d89cf066e273226dc023002e136c1874e2f8ac617720dbcd530c2606dc37d4de985a637a2711cda304ed32467118e2e9917355c12d4c5b837e19040854c4f9916316462784eb18b5322e6488c8909da322a648c4ef09e63242719c2b11c653b8e2378123028d1a3e371868e9dc33a346a04edf80b6016425d85189dbb02fc76dc0ad07e93b6605f8023071a116c1b94d198c321ac419f8d189daf15342a785128583054c1604ed59a060422765c22b1a2d17f62fe81ba9b370ab4152438381a2056c09d84510706366c7654ed382f2369e11c81ba8d9f0f8c6d386ce9da3300c19f8c049d9f0e54766c2e106e53b2e075813b022d3b260488095194b0abc6524ec788a20462762c06b00d2290415089fc9d87055c076810a9d830bb42da4ebf846206fa75ec23f041606340f94ebb82ba042a6a5c15701da04dc6a54eb9856237aa75bc8870af2222a75ac3cd0a960bb41ba4eb3821a0d442324eb18e2a1baa757c5c10e8317bc2f9882889971a0434586090e82132c2e74ce184da043c6704ead8b92179a2cbc2f90962133a2cac5950b2e3372755c47509553aa617b8531099d389627084df0096389237ec4b10dfa1c3c2a04ea78562159404782209b3300646cc4ea5809202626e1c07500e6370a711ce230e0937766ee805e9d47130c2bc85589d43))) (q (ReplayFast.packedGroup 6 0x1ae439e8b7500b6129c53580ad017e0fcc23989e902a2016451688f70ef60a0452a81d9149203643b789c70bba26d401d87688edf02f405d82c916660ab43b744238b5e108a4e8cedd00b60b6453449c18502295216cc3df05b103b6277822b01b23814194800d00263b2a054c0bf01da02b41fa80a8937f016c5048a0f066e282a0dbc05b036e2974534834314d906de4e08a65066e29da054c1b7015226fa4e7c337146127364dc83371365270e5238337149903b60db80ed13851d9e11589dd090e0eec23d804f05b61d9c2c98e7709d22834702872e81db06dc02d80ed139d271e16d85dc8ed302fc05e80ad00b6013c01083f306f615942ae838f03e6299c51e83b70462198c0ff82011492074c50f42db817e02b41ce83f281db03b423d80a9036e271c16d84ab139a0ce467c839d0ed2268a3b6c04f0eda18c473b80cd13611db6115876c93930eec0aa849f16f1271e25489be85b703b405481b7138e0b6c47285dc938b279c19b89ec93830cf478549bf9dca274a3b4c0ed015206dc4e389d702aa0c7421681d90ed227223b6c23114711da606680670776055424f804f04562cc23b3c0bf015a175c25583f30ac214ea18ec0bf015a013c4f389a5066e0ce401f80cd13da27c41f981d703b20dec4ef831d13c90b6e3b382db137d1d9e19c89cc85b70b6c0eb89d685b710b423d85db09560eec0aa849f015a005c4eb82db03b23a0c1c889c913a203640368b3c85b70b6c06c822b138a27342ec80bb003e1d9c15882ad0256268c4e080671cf91d9e3b48d87088613943b382f90ed927164e282031345271e0db8059138d1e7e02c88ed017e02f4056804f004217741f981d703b20dec2b2855d073a285c51381f3135a011406c87a51e0d06de02d8059036e2d1c3cf8039068e06dc0768b0d162e2c9c59a815500b62dc406984a9093e016c49185dd166e2c3c09a805b015a005c0488a91162a3c3c06982b3161e35d409c8b5d05322c8259bc05b162a3c3c06980bd01760ab46ba82c916b92cd602d8b2e964f02fc76d8b178f3e0d140db805b16d92c461408720961f34d46c24b0d8f3e0d1c1a281b701da016c58a8b6d16e2164c7878b6b165e01b41db81d71e252c2e3098d849397080c04147578eae17bc3ac479f836e02a402d8b62836f03b4054833b067e0d045898059168a2da40db844703b22dbc5a946f583b231920dbcedd16c902a605f80ad0046005c05481b706161bd44e5833f06821e7c5bd49cb8046005c18580bf015a3bbc4e9879f88920fc237ac023002e06dc18580a901da02fc0568449088a0fc437a89bf13862d3c4e946f580b20cfc58b8b4916de3652243c15502be27721f0c0591462036c50041b786f603b405483bb0f2211ec05e80bb015a016402783e10f3e11cc585815f085a06dc243834116f62d2c1cb838b07322ddc54c8b350bba01b406589cb16be346c5938b5b16c20a641318e331bc1121e216815f093e0eec02c804f13a6271c4eb838b09de274439786b10dea121a0dbc0ed01520f843cf8b0b085a127c1dd81b713a62d541cc89a31386033459e41b781da02a41f08b0b085a057c1dd805903b206dc5868399072a2d245ac8f0d16e52c3602c804f152a2a1c545838b152601b45af41b787760dec585815f03b210b402c804f00ce032c586838b03ae2c445a18b3b161e354c0db8ed49623032c019806700b2013c5af8d85166e1854101862101052c3e0278b5716761cbc6c58d52961b36e45ac4b0b86f626fc58b834107322c6453f8b0b02aa2c340ec8b10961b26fc065803306822c6402c8b0f009e0c740eb8b0c8f3f0f8405480ed0f3e10b476e8b168f3f0f8407680a9077601643cf83411a523b7458b8b4902be3c0c54a839516e607645ac8f0d80da013c5af4f039dba0dec6ca8db9819600cc02c8b49009e0c746dc4d29817e02b4781479f9dba274a1f0c0ed01520eec19f833d137e275c21683e10946270a1f0cb550f3e26fc0af837b009e0f8430380dd05b5181e30383e687c30f8459e4b5580ce01b44d1839513a12cf63cf89bf02be013c598cb790c6102a6076805b1a522db41ef805b139e0d245b88f0f162a057c1d880d700b22d1c02780a91e1a34b430b8667166214ec27481d7037605e459e4b3189ba2d52054c05b139e0d245b88f0f07622c540118017165e02a41868b3109ba1d4c789c745167902a602d8b15139e3c3c0af80d708f6013c1bd846d01522a441ca8b6b08c239ec203861317a62d566a98b3c8153016c58a89cf1e1e057c1d880d7009e019c019866301522d52787c05900b62d1c1158b5583b22d52786c0bf00b6019c0368a911d9e2daa6f6c1df1931361e02d85af0b521102694c0ed1dba12a402d8791072e17740118017165e34a45924d718176007c09982af025934a602d89cf162a034c0af849f08f602ec1bd838b07322dac548806d076e00cc4e58b211a52378409a8dbe9a53016c4e780d3162a01645a380bd015a013c14482ad0532098c5ae8b55050237b2633c6dd0d1609f2614c64516f31be42434b759d5e173a307c60f0829272e06989ca96df0eec027815f085a1d445afc0d504561bec35786131b0d2d464c8834513092d3e251842d0f392d060c08d16967f08c46944397817e02b41cb83f296671eec12a87829647080c6b8871c944b11cc18547ab93f2) (q (ReplayFast.packedGroup 6 0xe640408ac68507016402d8c0301aa02f40568023002e00841eb83450692136c6158bd306160c3c5fb837b099205e404081a1158e07ec0fe839f0122302c0f88e37055e051a080c0a9069a016c02c80d305aa040416e828302a22e945e18bb107be051430c8659059e05d2141c34d0152034c01a805b00b20e846268bc318d203a4141814487430d3405480d3006a0f7c5874359882603fa16ec2dd07be0d341a481010152034c01a876b00b607645e342dd82020b541a680a900b62f0c0a880e901a600d46c28283961e184c30a849f04ff18ec31a872701fe10940b5c413089505660698d8482030b541a680a901a602ec056805b00b2007c00b8135027a04dc0808c4d17862bf45f38151012204ac0fd828902b234c41058c3d18be354c0bc82311add056600f80bb02560a2402d8bc300b23134634873f028a35d43098c750cde39d47238c5e820302a409e8135069a034c02d80ad00b2013c00b834506921b8c0808ba515522ee45e3809301220e540fd81d917822ec439f806d075a0514309861b0df619fc0b582588203007c09a80bb01520d341a283490dc604b409e815900b602b402c801702022b6c62280930742016c02c89b512be1772080c151015203a409a801f069a0d141a486e3026e04f4069803500b6013c3d88aff03b22bac39f81450e4235d43098615050609fc579863b1cea1c9c572806b02021dec37d840306b212e416e49b58046005c23687b788420c2a3d8c15905aa0d343d880ad002e024c04885650176007c096846d00b60e545a885dc8f6302b400b80930122159405d801f025a11b41d187910bb91cfe02d801f045608dc1188c631cea3172371c137026a034c02d80ad00b2013c00b843317b22e145f08be9012605441ca8be503b201b41d68bdf092f05141158d0c82b30b541a680a900b602b402c80170bb6056425584970e7e04d409b87b1068a1b8c2198bd917c2024c0488395042208645f28bdd17ae01b41d68b850f6708c43a247b180b62bf40a08be68e7f0b540ac849f069a02a4069803500b61cfc5e1876b82a22c3a39fc34d0152056416a85db0956125c24f80d3006a016c1a286e31b0a186432c816f02a2053c5c246e38bb2016c01180171ae2050422e8af719762c9224bc2d50bb60564255847b0bb20d3405480bb0046007c00b8077027a1b8c15781430266117465d873f068a2c9409e80d300b631ec1bf84968e7f016c3d98bc28dc70d3422484470eba1d7c3b283fb0b7e10c437086e30daa1cfc2e7834719a90b661ef876082b30b543b5834d0152034c01a80bd0176016c02c8d850c2618ec32382d9189a2f0c5f381371cae056414487b08ed70d34069805b00b205043b581510f6e2bf456d834915fe07645758933045635d45794933817a02ec3ddc29905911ede054813d02821dac0a8834d01a600d405d805b00b2007c3d783df189a1ecc095829b0532317c63a82311ae91ece02c805b189a054406980bd0176008415782b103e2317c1188d750f630b2463a47af82a21ea60698b0e8ed702a402d8bc315520f7c3b54141817602b400f801702821ea4048476b817a016c010813d0ec20abc15881f10ed62eac0ff82011762074c5cf42d585aa054402d815513aa2f1216ac0bf015a0b541fa47ab806a349a3abcd4502890b561a680a901a600d467182d48cab12a44e342d5893e0d3405480d30176016c02c801f02de04d409e865515b610cc554812b05aa0a6414d8af31b922b9216ac0bb026a007c02d80a9069a1954219812d08d204f455480e900b22b6c06980350f560e5c57b834715fe164c0eb8afb1b0a2b543ab82d51d02184a3d5c05b1222177232ac137026a02ec056801f002e024c2398399072219543d5812d015a005c049839108e61ebc2d284a708c11ebe0568017012611cc4e347ab80b624cc4e34655815a04d400b8091026e034c01a80bb00b60164027801f04220864156812b17ca2f5c5ee8be117b22e1416a8d5301d21dec30a434d80b602a405e80ad11ee27a4074834d14160544083863f0cae27443d58a690952195406680d9136a29246e589c68cab12a424f805b13d2054447b816f0caa04f44e389b48f57127c02d89e902a203a4083863f0cae23dc05d80ad002e036c0b78655026a04f409b89b513f2024c0488de3196d1d6609e87588ef701ac0c085fe8ef300ec3acc0cd01010e0e011801708e228921a6c05b069a29a44e880a9017e02ec0568023003e005c2248759094a11a4239847514d604b41858373012627e452e8a67136a010c1c147598152016c4e8849f14160d3453480db0caa23dc05680170956177423d87790a36147c52e8759026a04f44da80930aca02423acc0a90086016c1a68a6901b627a40a889d1093e03a402c8a2d009e05bc32b86370c7e03fc08283fb05e609fc14184310dc21b8c395873f03062dd43ac86008cab016c4f4815101d2016451680bd01761dec0b786570caa18fc32483ff14aa0b2414482991a8e27e23bdc05b0f551de602c805b145a27a4536877b0a5614cc3d985170ef217944e047ab827a26d405d80ad00b6007c00b8135026e1eac048476f827a36fa1a6c34d00b629b43bd85310a5614cc3d7876f0f651dee02d8a6d0f7614a429787b70f621dbe2e48ede869b016c4e8834d14151da60668438869b147c05483d7069a) (ReplayFast.packedGroup 6 0xb3c0ec81b6869b01644e78a2a859f0764167817f83b202fc05683f307ea09fc25484a7088e15940bf42cf91fe0ce447a427f817a02b4131417f817a02ec056801f0bba098c1588217055a04ac77b87650ebe1d8c216853314f505f608080a906760d0413f817d02fe0a5461182cf03b2303a167c059052a300407480bf015a0514309863b05e236b4610417f82fa09fc0808341067602a401a805902fe301c6008ac103ae0d3c0658bed06f607645918bfe82ff05f408080a9006a03a40bf8341009e076456680cb094a074c5fd417f82fa09fc08080a902fe0b3c06580d515850b3e1a7837b01d202fc056834d028a184c31d82f1059e36b4565434f817e02b40118017164a0fc2167c1450c2a188401a82cf01050d361a0803501d2013c5618c15094a075c5f842cf83f603a40a286130c760ffc30a8621068200d4027801f0042129404081ff026a04ec16781d717aa306c71b8c0c859f2fcc5f78e75179905fe0be810106820cec054803501d2013c6118ac5019612940eb8bf482fb09fc0808341067602a405f80ad009e05f430783f502a2034c01a80e90046005c24f84a708920d34167830b06f61dbc0bf82f1160e076457842cf82a203a4167863f0cae05bc09e8af903b22ba21a6c0d3052a356c167c2f1069e321214ac79106b105f6069827f02020d0419d80a9006a03a402c8edd094e1124223817d02fe0bc44b18359189105fe0698d5a82fb129c24f8151015203a4080805902fa2b64624813d1a0e0bc20bec4a7093e054405480e9020201640278023002e0c2c1bd838b052a0b3c5e9876f15ba2b8456883b505ae10b417887a10c7a19145ba86bd0bfe1ad439c835b02fe05f4397844f0b7a1caa167c0e915c631643ac8df505e10a56033806d15b905ae0b580fe84ff04040548035052a136c069827f069a361419f833b00b2311c01a80e9017e02ec30986150c761a9431a82f10e4e0b3c62a8425062e0c6c1bd8395093a314c226835a869b034c19d833f006a013c3078639069a361437a834d009e183c19f803501d2184c30a863b0c6a1c9c1678317072a07646368c3700da3a021a6c0d306820cfc19d803501d2013c6418c411b0a05e43098615069a18ec1ca8727191e0c5c03685fe8c73013c307833f0682075c0e98c6e8c1f054406980e9028a08ac30986170c763424393831f0636380a13fc33f068209fc30781d7160509fe074827f01a60cfc02c8adf15ae354c309863b1a120bc439383ff16020c7c57a8ed30bca2c1213fc0d3006a03a409e8d850c2609fc30a460f81a600d46c2813d02a2034c6a744a580ce129226dc33b067e0d0401a80e900b6016402784db180a30bc3078ac900ce032c0eb8bf9094b05e42528d53062e392a307c60f03ae2fe2307c059180a00d40278179069a0e540ec8c2d182601b416b8e4b028912960bc80670196354c309863b1a123a040838319014606ea201c3fd0c1d0a5619f833b017e02ec011801f052a11a4239838308ea12940968373183e32045f18c7f085a11446a542958892127c19d833f06820a54201863903b2320a31cc33f068202b402c801703b2315c6178639026a04f45818e270122074c647820b188201b41da87b318c118e60a880d3006a2c3a2f1c797063e1e6a25cc773063e1dd2201c035015a01640118017182631bc6328c4301a605441878bd3099230dc6a98179161e185409a813d0cbe2bbc6ac81a0852b0354224849f06820cfc19d803501d201646c286130c760a546418c57185e266c28d83ff02a22c3c2ee8c79026e24cc5f54295888e11240eb80d5006a36143098d090c7603a402c84030f220a52201c33f0676311c60f8c3b0456100a14ac0e901aa00d46c286130c7618543108d09093e0cfc02d80590046005c185851b061e0dec26c82951da205445878759026e2b7c2ee814117b50a5611583ff0956177414a833f183230e4201c72702f20c7c0dd4295817a02ec011801f0592123c2f18295082216d21d0c03b00ce03a40a88759019a188c30f863f0c021bec0da8cfc86b30e5c05f80ad002e0e641f88e83070617721a6c0ad0046005c1868095059e13240fd86390cc20682179c023002e0e7c3db42f182be0b562168106859f02b4011801701260c2c09a835880ff080c03f428383a61382080c34d0152016c080828318220b541798217059e0bc402d893f017e02b41a48c270caa0fc2167c05b059d0bce02d80ad002e0254167c2cf05e3076461542d580b62e4c0748059180600d40278023002e2b1c03380cb05aa0bcc311808106f6074c5fb8d5302f218542ff863505e203fc60e841306150bce02d8ac701961eaa16ac05b158e032c5c98059180600d409a843305aa305c16ec15d16f90b5600f80bb02560a2402d8e7518160b5410081d317ed0b5602c805b1806060411880cb0ce60782141c0a900b604045c980e900b2300c1a680bb003e051411586130cde18ec1ff8c17050604d416a8ac7086639d40958c0b0512392216ac0a9069a040402d8283026a016460181450c3619fc11580d5015a005c04881fb1abd0b3e1a48347184e0e6460e428380b62e4c074805918060514309863b07fe305c30a865f0c6a188406a803501fe104c1418c27059e30741a382f505e630ac0408ac703ae2fdc740806d0e9a0e4461242cf80b6008c00b830b06f6)))) (q (q (ReplayFast.packedGroup 6 0x19c0748151019a0e843ac41b781d202fc05d8059009e06dc14a834f136e26a44d6837b00da0ed416b8151042e26c406c822b0c720b3c212842d0d7a26ec1ad8393894e0a0e226849c842f1e440bf41b781d201645388a31141e26e41da82d702a20a0c52681b7020e191435a832909de076453b41b7884a10b453a81b705e6283c0a8805914621e4405e80bb0042112428d85dd042e19840f882c91482372452c428385e6054453883b500da0164518879101d2013c06c822b0c720d6468a8425085a0a0453a8a59036e127c224816f0a3604dc2ee893313f906de1798791017e02ec0568017093a112c20f830308ce02540a08e2e81a305b40be80a901d2040405f80ad00b2008c00b81b701a20c2c1b98413084211241ed8a31141e05441418a4d072608ac06c89b9012a024c158814708ba29d41dd842d1de10a0e068801702da008c18680bf06ea12f42ad81d905050f6e1ce83df0f250e761ed83d8872700ec22680e9141e054409e80ff0c6618ec32382f1022e29d422e89fc81a305b40db817d015203a40808059009e0dec1ca83930b260e740688a31141e054409e80cd0ef20e8631186210c7e0b3c08380a7062e0e82068c0a9007605f406881d91dd605441ef876e873b05f41ce81008b27019c1cec9b9067a07644de439382da0e540db817d0202008c00b839300ce26e419e83df137a1d4c2248447061e1d4418f85390ea90e4e0b6839507260dec0db817d020202a405d801f073a283c50289a9075e3bac06e859302be055c50889f308ba35c40a5812c8b2700ec02c8a010456013c33182030ce50e760b6839506f606dc0be80a901d2040405d8059009e007c0a882c1137226b44d883af01b60f7c115863906b210b40b789bb026a3bdc22e812c858305440be80a901d2040402c804f007604f406687790ede18841ef82cf146208ac52641b787160d3a0b6c17d015204040db82c102da0e7476e44a58882112a1cec39d0b2603a424f84a70bfe0b4c0218cf902a20dec1c884a5013e0eec3b789ba894b016402784a5144e0e844d844a582a203a402c80d90ede26b425289ba8bff054402c8a2b148e298c11580d9085a0eec357459381d202b402c801711d22804502822b0b263b742538a1102be0eec21686af1cee0e4474145938b2602fc05683f509b712a42ee43ff93aa28420b6c10102fa0b041ce81b7015203a402c804f09b6183c1da82d702da28ac5048a4714a608ac0a880d91b1905b60748059009e010c19c816d1402284c50383ff0c7a17fc0bc867383ae27fa0b6c339008603a402c804f02da29145138a4f07fe18f42ff817903ae286a0b6c1510672010c07480bf017602b402c804f01b219cc51482cb045a18e41ac8425085a05cc0b68a33093e04f41f8844b093a26b41cd8e1e8ce703640a880e9009e08ac6968d150c020a040bc8a5b03ae2872307c059009e28345178a4b14ae054406c822b05960d640b9849f1db9136e080817d05820e740db80a901d202f402c804f0042136c5068a2f14be292c0a882d30086036411582cf0c9218842ff877b02f228fc510860f1c6e07c44fd8289026e395a307c1fb041e37cc4db420d852e083226dc10102fa0b040db80a9017a02ec1da84db0c1e0b24330c5d50bb202b400b82ad1d91183e2ed85d9073a03a405f80ad00b20e9c1f884a70892183c5158a4714c608ac2168a090c73054406c86ae8c1f17642ed83a712663bdc0a1875d05ea1d6a26dc10102fa0b041ce81b70152136c76e839d0952129c224860f02a2057c508460f8c1e177416b83b5017a01640108cf906f636f42ae81f30c720ce43308a01140a284c3b38a108cc30ed402c86610f3e28d2330c2d7076a013c1d0876d137610b44e4463980b2013c5158a09074226ca307c5d10b6e23d41d3878889b70ed407480591dba129c32a88fd11d223b447884a582be10b406c822b0d5d113e02c8a4f045628d21cec44f069a01b4252839b07220e7447c85dc894b0d3405f80ad07e21d3422486550e9e0bd447a444f869a01a4036806711c6269c4db8ed90b2617721a6c06900ce01ac05e80bb003e00841a689a7135e0a6c0f882b102550d36034806d015a005c0a08e83072227ea167c63d059e18a2160c10102fa0d340db89c3045626fc06c8151015203a4027844f05820f7c0b9874b06b10b061a6822b137e03640a880e90176007c25283ff0502190c31f86a10cae0b040b68289026a04dc09589fc894b298402182d3137e0d3452c815101d2013c3a5835902da18d42528a410ef618a2227c17d036e04044e189bf0596136c1de83af077629e42278a5889b705f40db8101138626fc16584db139a0d3411580d902a202a405d80ad009e007c00b860f066e0f7c529863902de04d409b809113ee07ec0958e75051228ec0c081e10cea3a1231cc15101d2013c1ac806b00d228ec71c89f68c1f26fc165834d045603640a880e9009e298452c82d30086183c1ac86290ef6290431a816f093e05aa31ac01f026a04dc73a89fc8c1f02f405d8ec5059105ae07486af0df61094319816a89b704040be834d036e270c11589bf01b2054405480e9009e019c01d813d06b205bc0b683df0596298452c82d3094a1bec1d0863305ea03fa252c3bd077629e4227c5e514e90d6632b86530c7e1bec167c31b020d06de0be81010152) (q (ReplayFast.packedGroup 6 0x2ec08b8145029e054c0aa8b890f762eda0a2c0bd01762e5c0ad816117021eec5c7411786820cec01a84a700b2013c08b8b9117162e645cb829503b20eec54e8b8d00ce032c1158d0e822f0d0419d84a700b2013c069811719f205ac5de8ba3177e2a9c1dd81d902822ebc5c1822b028a01a4686416b80b2013c14a838b15622a845578aab03b20eec03684971549045e0698035093e04f458740ed8102129c00a81010152239c4ee89ef090e05ac26d8117069a03b44d24117877602b400b82951d0605044f3837b0722276c16989eb01d604dc228835b0c9a045a076c0150102040425389ef090e0eec4ee849f015200ec066813d02da27c407681fb1a6d03b600a805913c2040427783bb017a02b407689df1e02098c4f240ed802a01644f0810109de0eec02781d313ca03b41158ecb0856109c3168d1304de060c2cf86590c2205c4165828682db01644f0804f03b2279411586290c4201fc0eb89de82d7129c4f7848713ba01644f0839705b60c72040c015020202a407e816b010227b207ac091015a013c00b8141012a276c1ca80eb13d6277416b814f0d81024605e802100d6019c03489e3134a276c108829b03e10206776849f0046005c224844713ba0c3c1858bd309920dec4ef808103b22792040c05913c205e402083af04560244684808101e9024602c89e102f2010406d80ad002e187c329865d0d9a1d640d083e7134a07ec12a8091026a05d207ac04f1a1206ec274831f0bc61d442fd80f5097105ae080801501fa02a405e80590046005c0108035067e0d045e58ba7172a034c224830f06162f4c264837b174205e46a986130c2a1a94310865f0eb2068455681fb03b2389c5d98bc903fa0ed416b835d1ce62eb207fc1d9176503f64e2833b067e2eea07cc5a50b42110207bc3fd0829034601d876e814319940dd4081863206ea00ac0a90202008c00b817d02da1e440688081002a01dc05085d7070610844da830b1df611e477b82d8814302a4080817d01a205b40408015014201dc03383d703b203e4224839d058203da07cc023002e0c2c28d83a481ef02a4080817d02da03440408449088a03fa050c33d00b2013c7758a3514e60dfc1d04015820202a40be816d01a2020419e83af07ae016400a83e1145e26b451a83df00da02840ec8a2681430164500815101d2007c05081070d5e18fc11687a50cae28a40b78135026e39d44fa40a185e60164500842d14660284116822f1452179451b40a182a21e4407480ad00b2013c00b835902e605bc1658135026e28a404989f51266354200ac0a9020205f40b680d1010203a402780fd089200545068eeb02d601b416b8bd303b20c7c4ff8a05008205e41158604802b05b4011801701fa1124185837b015204040be80d101020f5c28d8383074a127c3c88015014203dc036806913f605042ee40f781b605441d7804f0b1e181a050c0a9020205f40b680d10102036c0a8833d075e03a402780a100da0d646cb8606814337645254015820202a4074817d02da034404083af01fa111c011801708920c2c1bd817f062e036c0a8849f009e02840db86450cb604140b781b5002a03e407b8770836f040406d837b093e0ebc36883e70bde17dc3c1417f81b6054424f87a102fe041a07ec101015205f40b680d101020ebc0748023002e03f4212844506160dec0b5815101b60f7c08387ad02ff191436885ef07cd05ae1d780e9009e2834775806d05ae2f4c0ec89ff140a01040bc80dd0456005435786b502be057473f8a11140e179450a40fd820202a40be816d01a2020407e80ff87be05b40be80a9020203440408eeb0896107c19e879d0f5a0c7c21784290b9e1e9c2e4826481fb02a4080817d02da034404083df0f3a0c7c216842f0852112c1ec8101015205f40b680d101020cf41ef87ad0b9e1ce4373841f08421e9c3a9804f01fe03f43d685cf045608e42278a5109f6099207fc0a9020205f40b680d101020f7c3c987ad0ea60cf402780fd01fe0b64719827e81ff08c411b813708aa1e8c23381d914b638e452140fd81b605441d785ef0c0d0206074804f0046005c040830f061a104c224844506f603f40b581b714e2283c03682d701fe027406c8a4d03b2074c53b8a2309de01040bc860481ff054416b83b500da03a40bf8a4d03b2074c53b8a2309de01040bc8e811a2e18cc11b823101fe296431a8a4082ff054416b83b500da02fc05d804f045618e4167842d0d7a05fc53a41b78102008c00b830f0892111407e816b061a0dec07480bf0176013c14a89b7135201b41da82d7042e05444d880d9045618e4167842d0d7a26ec0bfc28306b505ae02c8a31052a26b207ec01700460c341bd830f082603a402c803b01fa1da450040fd802e008c186837b017e02b402783a107ea283a040c0e900b2013c0118017036e019c01d808114e228c450783b505ae054409e80cd07420dec1858413089203fc0b586330c7617ec0da8104810306dc3c882ef069e0dec0bf803b00ce03a402c804f010228045138a2f02a204f40668759076a0b5c21c86230c3e189431b863f0c02191c35286fb0cb203f4178826b06b608a415c408180ee013c1d08a05141a39dc11583b505ae02040af83fe8103013c1d0803b00ee019c074801f1a2a0b3c14086210ef6281c0408a03026a39d477b43a18076) (ReplayFast.packedGroup 6 0x21aa3b6c5ef0ec717cc433463785f61db224cc6370852111c2d984290ef612643b847558bee223224cc7670ec612c424c83eb0eaa1dca24cc8c907f612623b1c8b70fe2230c41988bb08021d8a3bdc48f1c2918de3ba86368ef31ffc0cf881a8eeb111c21447598eb203da3b9c87b111e1d5c42a47719cce22323b7c4931d551db617c88908ed71b9474446378c6e0fac3b3876b0eab17dc3aa476389621d4a3aac8e10ffe233c3b1883d09621d523a9c5c70ea6178a3b5c63707d61d9c434888d10e212c441585c704ce3a8417c88548ed31ffc41e88cf0eaa1d8a3b3c80b0bee206a33ac8690bee231231bc0870b1f399443d4499906e1d5431b43eb87fa100445b417d87da0fac063408788520abc33a84750246123c15286350c2205fc2c782c5004205f40438499018d1d967588c9c88af150475884568ec317043b047639036178c41e476184ce182475084cb0e6e09dc26685ce8ebf099c711475d9d1a106a398c7310d011ca62e382670e511c0e381875b8db603da3acc41f0f291d5e1fe85978a5e165a3aac5c70ea7099c6d1408d811a02423a8c2f91d411d3e200871984ce171c38c449989320d94232474d9d62150210fc05b043d104601684108e97099c1fe8cdc8e7f0f741c2473b84ce1cd62e183fb1d410fc606183f08e6717242f447318dca1152397c3cb06e91c7617a8cd48e0b14ac44346f58976138a371c7390b9d1b3e1c286cb0db11b361fe8c9c8617006c016830a8d4b099c2e082848d4313cc765467580e2009c31a4673896a15ac2a1427184e209cc0174663847a07ca330c3d30bd1195e17083748cab146428a864d87a20cb2322c5b70ac2329231cc6390a5a14cc44d463991b214c445346378fee178c41b463585520a9412381f28c6732842e7462b81b23c022cbc2f90b2e3a7c381462787f62322312c3fd05f21052311c04b061d187e17d8e20836f16842d18512836b10b454b417d8bae05f40db83cd0369184609382c708c6183e2d585ea8c0f099c6d18e9a8c0b099c2e286088c03139c27083051c2117fe22f85b48b1f0abc091858e8bfb14c42cb45e384ce067c13b459384ce09da175c2eb1d8112e613c84b90d11163e23185a50bb9151e345827a8a370f3406344d38e061c1434586db04f6167420d44b98db61072254c569056a17b224bc19904ed121e207812908c5113e1e0837488830bec66a416d82da17aa21ccccb0546058c096442f8b9616d2215c52d0a5e22a2214c4290bee17cc2fc88d2885310a42f885ef10f910a644785f510fd0f6625a83d8884f17cc44544218b9212ec28e441f8db61c0a20bc2490bd9101639c86830daa09e42ce841687ff0bbc27243e798ce105a1f0c02f04e6102c2da43df81ba35921edc5a10bb90f6638c87130a8d0e86182839d835e13921cdc7dd01f623121cbcc6708390e0e0c6824503f10dfe2908c9086ef035c36743598096189a068c0cd01a10d3e06b8d18869b2b9c569431d81ba38fa18cc0551cf10c5e06b8e60861b057c66340238abe008a01ec03d13950bce02a877a85b7056c76342d98a46228a167c0e31cdd00ee01d8df28583036c39d42b981b21cd214ac3b50e650a0e11a873084ff015c397417f88de05fa137c24d1cb109ae0708e82820b014c082426581961c7212ac55b1c310836123820c842f091465141b786ee0dd401682eb1c2607da0dac5d70bce17b42d582a108c5060e27980fe82ff048c232417d8bb2175c091817588c616cc154417187a60924063416d8b5a0a8a0b5c62b000200347314145897a156c270414181aa03fa08bc0350d2504560fe8d4282030f34124854d0b0503fe6f385fc81fb060475f40f58a5e14a429988d681db0aa41038cd0817f1484297852d114902f644f889d113102a616f8ca8810313f46e9407f831a335a027c55d098a0dac2a84041830a0712011c1ed0439005e2798da6802b00540808081002e277405f80ad07ea0cfc5ca40178082020400a8101015201640278035067e0d0400b837b00463b745d38bcb155a07643ac87571765008e00b802305e60e6c07e4023817e02b41fa833b028a354407e401781a60d0419f8035017e02b402c8023002e0fc407e8ba717960c3426484dd03b22e845d981791aa61854310865f00fe06846d48aac809f01040408015020202a405f80ad0046005c02789a5027a02f41f880fd13da0c2c16c8421029502f60548015009e269409e80410102024416c8edd13d9024623c814a809f005447380410102040476e80fd13da0bcc1ef8d51080901060408015020202fc056804105de0cec1fa89c48083020400a8101015202fc05e80ad00b2013c01080ed13c2277404889e7008227b41f8829506f60e2c4d289eb007604f41da82d70eb2187c32386a506b60d74226853d1ae2276c075814f1a220454118828903f2278a020c01500b2278408080a9075e3bb41ef80db03ae277c020817903b2279411580ff134a050407a89db056204dc3b040ff87be02a409e820309a60b62076c035067e0d0476e8bcb03ae2e845ca80d31aa6184c30a862101fe342402c8ba702f208ac0dd831900fe2ab40a08b8700d203ac740407f827a01fa040c015020202a404080ed0676045c0a280350952129c24f80bf015a177432a839717222ef455380d302aa360c3b741458f2224b208bc4a7017a))) (q (ReplayFast.packedGroup 6 0x15c20fac58709da08ac14e806b00d2002c5448a81199a06ec150824703f619b40fa86a30a7a15ca14ec22b00aa345c3178f0119e205dc0c086f7150a07ec5448573041a38dc66c853d053a18d20a7ca671502053c5414a6788ba1c6e54b870b82aa2a0a030ca9509d208ac35986ad04a201841d783b307622a4454d8a9700b62a0c0728cbd151a2c4453f46b38002002c6ee467980da0eb403045379aaa268a18ec679063a162411784eb075e14dc38d85768a6f1624275833d0e1617cc29b467989d608bc2c483af0cf117e6545822f0b120ebc06e833f0bf22a6453386b30c3635dc7204a6789d6299637b85768bf308bc06e833f03062a1c2c483af03962a1401b805f0c36187433f86d10bf20972531c4f305a60ef419444fb99d234fa27bc4fb09ed29861588085029510fe21d84350b6910f621e843f19dd29261568a4894bf297c10081fd1549297e54f81ff1739297643487c901f6202a3a6c4010e9929664d0899509e62592503c0490b6e16e41708a06932f296427684ef132d29664b384eb12bd295e0248a0094a3289419e8a4d869223da525c2351ca5292666581630545291e19d8c22948b03bc095477f9c4a0c2213dccdb04f51ab635685f30bde1dfa520c5830bcd1d361ab874d08a528fe10081ff167528f62b28ca6947716b42d8851294373a6458d413b957e2f3409d8b28939b13bc53749b182762b024d7c0b70156098a219c433139926ae4d78a1b135607f44d84a1b83fe080450d4a39950a13345474a1980e601c415682a68f0f129c65a46ad8f0e17dc3df427f84fe1ab416d49af935e28641018a3893db172426189ec8c0315843004a338626376c1d24275805a00ac13a47198ac2137a23bc40106ae1c643898540884711dc1818423114528c625e802b03da09cc3d08dbb19960f340948372873b01cc03a8dba8127158c183839c804707b415680230446037c0494a2f85b2220a512c8ff144a266a132cd4504c928ae2fb880a942b0cfc1a28a1494530cfc4a64a278bde202233cc6790d7615da50aca151329289619f8994944717bc4374a218a3a14ea50fc0d701aa25e250ec59b04ed26ee1c880e11375285e67f84ce942b26340258a00942321a4507c5ef10cd25fe11c822b12fd28360bc8a0b845606ea504c3990611281e1ca8310940b12bc30248198b6e206407d87da940705743d9489181ae2242500c5b70b72359a4ffc5b70b7222f4462852f112927f62fb888488af0d5c22b49fb84d2077c14949f98abe130c2a949f7898627d62bc855293e710dc66149ef832607ca4f6c5790a2513860d5856309c127ae2e485790a2927a6028805300ae27a24f3c2cb045a34820a4c5d70bb205224e0c9c11aa527960238e288bff33541fd8cde855317fc15445f98bf20fa24f1c203019e199c33e8d5e89cf158427349e1827a04dc55a49df846e06f24eec54d03e5060e1de818293b7160c1e985ea93ab09240fc49d387860cca4e8c2f7099d273e4e7813b026e2b124e7cab7027a2f424e6c9cd1521272e4e58a86939b2cbc09c8b2093972c7409c8b2a9393064c0f849c782c60a846f049c587963b324e1cb7f085a2dc24e0cd5704b126fe1c589b893770f041f949b9815e030c1f949b78782195a4dac26d051d26ce03e8830814308c405049ad89d205e40dd49a987920b9419a49339c0a0c94006c00d0026345a464c55b11910bce25d893281430bcc05049a788d2123c23149a581f63a6a397c0d51916017a176c5af08c6119c176872e926714e4270469b8d3611520a0c22b02811c96028872491b301cc12280c691af0ed416b8322832b07d40f881950aa1232625e8552918f1b5435b48bb856a3a2a454c0d500bd229e26187a0914b0fec218460984d218223d0c55f1c190c76117831c811f023c3d043a18aca0e82451c5611c39008e1568022807b033c01e403b819a00ea090c46f024122760368c349137014c68a489982a21eca448c3450072017a1a7c6690c32361400281ba80230d3c19f8cc50e4e00440018e62911701a477e486b88d221aa43ec0fb1a8121de24a84aa90d7123c25542178aa6085c28e48658b5616b407948378c921852413c50d0b69201e1fe841a8fd333ac348c3d70d211ede15787968f3b01d43db412182421e723f3c1df05190fc605783f08f77058c09947b785c200ba3d9c0e9020d078e29f81e28c4f10b477e43eb87d6189c45d47b1847e14523d6c0491ad91eae4f8842d14d91e9e5da842d18d51e9602a8b5e82d7015c0b547a38abe17723d0c4791b791e7e06380851d711e76207846282eb0ac425e855f03da154c3ce812308de05d42f282a68f3b191425e855f03da154c2ab83cd06e60b840d584e48f37157c158879788ea17720bfce1502fe1e56206837486c732ec65c836319811e4e1c785dc8f23233c3c7c5f710e11e262588ea8884f17bc213477b85be0cc2043c0870ec31124214475f8a4a237a265c0150f1d12661fe83fb118d021e24c8429010e16cc3af85f310ca1dec265475f810e16cc24c84290ec217cc2f7882910121dec3af83fd10f11d863b684988eb711ec75544cb900e21dc3f38827033e099c1fe85c104ee1a24265875a8ebf12c43b04087810e12643c485f31d5e2024433887911161fa40cf83fd09621d7c41447898bde12623c1c5f30bde1fa23b9c3fd07f6) (q (ReplayFast.packedGroup 6 0x2a42007c021150e01540a6800f1532049c546816302ce2a0c53f8a811c9a2a5c069806903262a4416a80bb198a1c9c21281d901522a2c547822b05cb00e468740bb801e2a640938a8d02ce2a5c0b18a8301a6064c54882d5150201a40108a8700aa053430c8d53150a02ec31642d5877e0edc54d82d5152502ee0108a87045602ea0c9c127151a058c54080691506034c0b38a9714fe39340078a9900422a1c0a683bb085a0bc43d28cc5151618646a98192824f049c53f42d585ca0202093c021150e0a0411b800f15322a0c0698b111baa049a0c9c1d51509049e54280bb83aa2a2a007c00f016b034c541400f801e0084543814d016a2a442778341126608dc54682d51a06355205ac127152601b40108a8705722a5c007814d018602ec05a890309422a6c0c98d3b1aa636145478a85006200146fd82df195e173421a84e90a0a16d468b8ecb04e208c45458e6d1511064e0368021150e053406180af0c26185c3778319151a058c54083f508a2127c242412785ca008454382b90a3e030c06089030626330c66484e9137e2a3c01c834700be184c6848b3f151215bc6678e2d0812049c0c981f88adf130c2a68514801f030c057809f05722a5c1db8a93001e0d1c54783f187160fca007c09f05722a5c1dd8a91001e184c1db8a9305ca017c0188039151e330c1c58e3507e10ae60108a87029a059c15c425d96fa2a32007cd090c76029c0108a8704ba13a40dd81bd001e29fc1408a8d02ce2a0c54b8727076e1094553425d8c76027c0108a87029a097415cca8d16fa29fa12ec16302ce2a0c53f8e4d152e1c9c1db842513522a4a06cc313152500862c5802100830364541402195b6053406081d10392268c54c8a8500a2010415c861b152e19fc0108a8d045a39ec5498a83059604546a1825d151207ec54d818d13b9008656d863b029a058c16a8a7f1c9a2a442b78107153600841374add805a0cba16ac14d02c6059c53f8e4d05aa2a5a56dc6130082268a12ec22f04b901060208a99039e072c5458a8515b303546a9404180822a2c0e38a85006e05645414041818203546aa8d5306822a1454880410a1e2a6c2b78a7e95af072c54242b982ce0ae45414ad583a22a1a569c3bd077e0ee45488a9713e62a4a193c42d064d15be569856f15052b4e54182b915a3074454c456f82ce2a5c1df8163150201a40a680c31346034c362856e8573073415c4ac78a1e39c215cc2b915360304555ca8b14ef268c54682cb045a034c0e48a85006e27040fd81fd1512063464d8c9703e62a44274854d1bee2a4a15cc9a301a62a340e68a8b0b0e0ae433e81c90c2e1c366a98a8484bb161c12e456f8c4e15bc54846c5845e162e0e68a8a8adf01a44458d91084a00e429acdfb151d1286028823909da0cd668b83258df60014585414f80b61ab40638e51049609045448a87151601ac0c08ac701aa053c76541b584720eac2bb4021831a2a240c28a85004e0084192850f032206d45484325884a00b41928aab15210c961e88334831f0d04053809d044e016435682d7064a13a464b804115122a1411480371516017c30986ab064629fc216818f197a2a5a192c34105ae029c19286b50c3a02746aa43e58d5a027411380e31af61cb41e383c115222a6c54984eb1346071c53b8a8485a7071c54240d7875e00dc1a48a750c3a1b4430d870d0c261aec35580d709422a6c2c284eb1c820f9429a8d6905a60e1c362870f0ade15dc11a8e0889430ebc01b834914ea187436880d707a62a5c2c584a0959b073c5454787885a1e1c54b4acb868e2b2619782df151d2b1e35684ef09da2a446cf8a9a94cb2a6c2c483b301ba13a4113842514fe014c0ae81bf150e09145448a651d0906fe0ae805305022b146968d330cce003c0df4ac58012002c62d49b7849626dc5434ac380d606047654a39844e08fc1208a87151a0604140843d837e190476143df8b120f7a18bca9b077a0efc5488233886e2a5a0c8c9a302f606642878a9109fe2a6427480c9016600dc1a0805f1bee184c30a861b152619bc0c8865f0cfe2a2c11481fd1c86068412d853d147216341708a9507160dd20c8c0e3152a06441d783b31522143c54d41919506038c54a803709d201ac21e8a91062e06441198235151a2a6c53f8aab885a2a862f28a96887f127c0b9443d950601ac2878a9b046a06463a28a7e831f268c54180e3152a03240588aa1150e063c21e81c4831f03244d180e3152a2a0c5508a8701620644548818f0389064654189a302a201ac02880e3152a032419f8011085a342c54b86130c2e1bec5558235153e2a320c7c0c91346038c54a8a8315422a1c0c78191005a02cc481843f066910f648183ad075e0ec45498a91152e10f44d44aa180d60544118874516fa0ec41d98aa115192afe11481fd1af2078255bc42d14fd2ad600781ba9563128c557cd9705812ab66c58d54955701ac1198d2c955333d45444aa799862a4a552c22b04622a2c6bf8a8895432a5c54fc5e515352a762f28a8c94f307f45444a77806e37da0daccbd036929d606b805e94e707f412d4a718166091c103826294df01ac5a04a6b951229a671c8a8094cf1bec68b8613000a05624dbc9a30307037411c833f030518d65478573871626da0a7c4ed167e19b435185730a7a14fc549814f199d15ce2c384ed0456) (ReplayFast.packedGroup 6 0x3b454880f3150e13cc53f815701ce003c11e824115122a340c08a3905160a0416a8425050607d454b866501b6192454a83930231041e0768a9101e62a1c2798a7f01ce007c012800f053a032406d8107018e2a5414083c507822a3454b8a931af209fa14ec0ed15220ef40798a8714fe055c0348053013a18bc67d8017064a268a083c0ed152229fc073801f004a003c06480db018e2a541e283c1152e0c3454940f3805203cc0838041151608fc0e2410781e60a7453f815700d203b4548809d020e2a6c0e88a99134613ac30143e1878a129c24e410781e600a4083429d81da2a4401483bd1536041e12681c481e70434083824b053a29fc0ab806901da2a44029809d07c22a6c07983bd0396268c37d850515090f86086810704960a7453f815700d203b45488053013a13fc54c82350c261bec18bc3bb15410ae61938aa0853b03b402082071516073c0794107820e2b420fac0ed15220ef40c5ca7f00d2055c073809d1135041e08680ed1522007c012800f0a3e03cc126810707560ebc0638a9501c62aac541410781da043428f80f3049a081c2748a7f02ae01a40768a91013a180c4d140f390ca28ec28985af01e503b653f8053013a240c18b84e9020e062c543850f0a062a6c54c80ed150201a40ab81f50c5e1bdc0e68a8b0b0e15da0fac31703162a1c0e1801f004a003c06480db018e0f0c54a40ed81de03c4076418b94fe10f40158025003e006453f818b05022a3404e831709d2041c27b800f03ea2a2c16482710e5a2a5406d8a6f151238e454080f300d2102c68b8179150a29c419641f594fe268c18b84e9013a039c015804103ea0f441a78cc5057107d604e8041020e0c5c2748a6f151229fc0c58281151a13dc54d81f515320f8414e806914d10f8618b850109f22a6c0158019003e0094014800f1206162454a8ca907c20b2227bc241048e2a2c544804114dd041e4d1809f014a0eac18b84e914fe0274073802b065a10940838cc5069e2a1c28784a395a62a6a240c28115390ae615c810687cb29fc00f8025001e0f9218bc02b062e0cba1f2cdc501c62a346bd8281150d0e0e04e8c97151201ac392431794fe027407383ab079e0f241e18a9715262a540af806d01b61abc01584250661062e0c583cf152e29fc1d5815f07862a5406d80e7013a0f24549806d1135062e4d1818b151600ac196840b084a0cbc53f80e7086e2a5c0af810b198a01042748a7f013a240c1a78a8701da143c0778a9b15020efc445418b87062a54015832d003e0094007818b01c6064c18b438380560cb411980db00560cbc274832d0816109453f809d01ce240c0af83b11a6601a45628a81150e03bc07641b980be00140dc418b94fe039c015818b047e090411e8a87151a2a24196832f084a13a475d864101f9062e53f809d01ce00ac00f8025001e240c063872d01922a544d18a8302a233f444d8cc500d2000430c8a8100be03bc078834903162a621bbc64b0cce06041b0c28103710b6e05a89a28557152c11dc5df0b69081e00f8025001e032406d80c7078e2a52076c5090a2216d204ec22701da081c54d8029013a15e40e2423593460d046aa42078d8a0272076c09d044e039c00f8025001e03b454d823b046a08bc5468a8915160e0c03f82a10512081c5408a85039e098454c80c713460f9401b8a950692035c53a8a910c260f3c1e48647152e0b6c54940ed813a089c01480ed0389064619f89a281db15fc04e8227003e0094014800f018e03b40fc8a8904522a2c2c1819105a503b60128227003e02740158019120609c407685830a0e209a076c02b004a007c00c82710512027411380e70052103c0788a7f06f22a0454981c509d2143c54880ed04fe2a82076cd9b00fe0aaa04ec09d044e039c0158019003e00945438239046e08ac1188a9b151a2a2c544862d152a24cc54189a3137e0a2413882a1052e2a041b080ed150a17942c18037152e17842518377081e0de45498d53106e0b6a1bbc4e9014e027448185b50a1613dc5488a99067e37dc1bb8a9306f63ad21b0ca87046e2a3411c8a9b15422a1c1188a8904722a6c2a68a930a7a08dc54689bf05422a041448933003e2a0c3168a95014e028c07384a308a20b6c32786c30df20d841af848105ae39a4552c4251bf62a424dfca87001e089c11b82c9151924ce543823915360f3454983d3152e007c3168a9504622a2411b8a8d014e028c11380e7005215ec0fc828905422a0422882db0c9e1be424284a3150518b611c8a9b001e0f1c55241b589da08e40dd866d0d4606d2250ca7f09d212840e08a86894310f406d8177047212840358a89030e2a144d185cd837615be68485058c26354a250c2390766036c0bb8d16887b054454142d5847210b4279843c83c70ecc1de83b9152a2a4454980750e59064e1218d38824f08d40f1402199f603f2007c9a30326003c54a80db024e2a440108a8701860d141a48a8f153232b46fd8db509d213f42128a97153629fc05d8239037e222c54681631501064e0c989a28573109419641939506003c54a80db029a0ae454b84a31aaa186430e86590da22aba06dc0db1505049e53f800f152a0ebc0108a87029a2a0c06d8127085a2a5c0b38165151a2a047268237050201a444d4127801e2a5454183af01b600444d1400f801e268a05dc3bb05aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17c2c186130a7a19bc7218a7f15121d140dec10100da2a4a040c4fd195a02042c1853b05d2156c2724009845601040dc831f14fe1d146a98009083106e60bc822b0082173205dc0bb152e007c53f419395322b5454c81191516075c4d18a85006e08ac54183c7000e0fd424f84a7152e02ec0aa8a7f16221d143d48a8d00d601a409a8a891cea2a020b9c2df010104660ec8a9882170d0435886b5198a1874178800300c503ce337810b01e62a22085c3b9159a010464b806d0a062a4402b86fb020f10f453f40f38a7e03cc56640fd82662a02079ce4315ad03b61a08e40813f003c02c88d91512184c35d86ad018e35ec1268a8b1536161c1dc8a4a813b055473d409b859605ca012c0e30325007e4d1801f153a027c052805900432df4543401f8d5a003c00f82431b25007e54189a31516007c54385e5151a0b2c4d18011013e029c53b81c915322a1427f89c1192e29e200fcb1115390046126824f150e2c445464007920600ac0768a9101e62a0407780f1000e0eac1de83bb076a2a6c54b8a9308ba0aac1bc40078022041c54b80071536046400f802514fe02740738a8302a21aba003c0ed1522001c54384f3020e2a5c008801f004a29fc04e843d001900460128007150e03b45488a7f013a004401080fd153613cc0df8a8d0482091c5458a89136e2cfc54a866d0d6a39fc5318a9319562a3a010c0c5004a001c5438107152e03b45488a7f01ce026c06d8041152a2a2c1f28243047a042c54d8a890c8613cc01040fd804a001c5438a7f013a039c1278249151a2a240ae82811b1d00460128007150e041c54b80f3150229fc04e80e708ba2a4c036801101fa2a6c1278a8d02ba35ca07ec01101e62a040838a9708ba2a4c2268025000e2a1c0768a9114fe027427981bf1afa2a3429f8247151100460628025020e2a5c53f80e70136036c0208a9515160f94121823d02162a6c544863d0d7a0042012c007150e041c54b80ed1522003c212802501b6010400f8a951516031425383e5048608f424e8a9b151213cc07e8f050021009653f843d004905ae0c086a0804b001c5438025151a03b45488107152e05ac0038a8701e62a0404e8a6f1c722a220b5c4f3153d00960768a9114fe001c5438053013a0a04012816b1536046469686170cce06f418f81b9134506f604e80071a262a1a0b5c007150e03b4548809d09e6344c0768a91000e2a1c2798569020e2a5c0798a81005601ac03687b515122a4c1e5845d06f2153c7884025800e2a1c0838a9701e62a040768a9100560314012806b00da2a24549824908ba0de454d854f09e63c443da4025800e2a1c53f8053013a34b4333802515360924554402581da2a4404e84f30379001e0838a97000e0914544824d153601ac04e823f1516010453f805304962a340ae86310d86004437d8653018a039c0078a8305961abc0ae8425087e1272008c0f3150203b4548844d08ba0a545494007800e00940838a97003e03b45488a7f134600445414007934603b45488a7f084a00940838a97003e0274014816b087a001a0b5c0ed15220cfc0838a9701e62a04015800f00da0004549805f079611741b9861d093a0dec368849f07c5001e02986311b221ad400381c509d21c7a012c107152e007c0798a8101da2a4453f8053013a00ac0078a95078a2a0c0a889a3004a1094253849d089a1174549806d05ae18a437d8d910d7a184c01c803706b608d45478a8506f60d6454c4025820e2a5c0798a8101da2a4453f809d01ce1abc0b5806d06762a4c547845d1955007e00f8025001e032406d80c7078a2a52083c107150e29fc0af80ed152210b404e81cd151601040e481f513462a1401b805f0c3a0e0c39286b509d22ae20fac1d115320d044d14107950603b45488107153613cc53f809d03ea034c4d141f582be10b40064107820e2a2c53f815f01da2a44216809d01ce090c10386af023303cc540802b005201ac0368a8902322a4a0c5c54d13a904a6279800c820f010453f815f01da2a4421680f3150202740158029001a13cc54d810700d601b45448a93049204661e6854d03f204a41bc410794fe02740af80ed152210b407386ae801b3814006832881e704640838a9b01e62a1c53f815700d203b4548809d01ce007c012800f0486081c0c580c701c62a541d786271136120454b418b820e2a6c53f815700d203b45488053013a0eac1e683d3078e18c45498a97152a1ad40c54119820e2a6c53f815700d203b45488053013a2a2c02081f50c621ad408c83cd07a60f1c5498a97152a062e16b842d03220c8a08cca8b008229fc0ab809d00d2014c0fa86310df218a469780f3150e062c1408a8d0232041c54d85e5152e09fc54480f3150e06040768a9114fe10b40ab809d0056003c244844d08a22a4c1bc853d1af2079213fc0ed152229fc0838a9b1516062c0798a8705022a342f28a97085a01040ab809d00d2014c0fa86310df200ac244844d08a22a4c2a6837883eb29fc0798a8703160a045468107153603b418b8a9083172a2c0798a8714fe268c3908a82823301040838a9b01e62a1c53f815701da2a4404e80e7005603141278249151a2a24140828b06ee062c08c83b5089a2a4c2be8378820f03cc5438a7f02ae03b4548809d09e60ef4083827f151601040fa828109ee2a3213fc107018a) (q (ReplayFast.packedGroup 6 0x268c4488534816b01840318a9114fe057c1194061803e2a5400880631522004c00b8a870456268c0208061151e00e41a287250d6601b427480d880c3018c54882df00c22a24039801f152a018c548805b0026003c05a832f1ca2031c1968a8d0492299205ac06315220f24549806d016e0cc427480b4816f004c00b8a87045601044d180510022018c54883c9152601b431886a3003e2a541e88a9b0b1233c40fd80c500c22a2448185750a7a10d421d89ee80c3007c54a801100c62a440098017150e08ac4d1804100a201ac5378e851a5a13a437b861711222a3c16f83131ba62a4c54d853f1b6d007e00880631522016c0098017150e08ac4d1804100a2003c1e1801f00121ab40638249151201ac0308d2d14de185c2748df1195e2a3a030c01f00c62a4402d83c3001e1ab4063824f00c1007e0318a911346004c02080b909d232bc5478039003e349c35f401f80c62a441e180b909d20cbc168801f15262a6c007805b016e01847288a890a7e00446c1835c8173007c5498a9b00c62a441e1800f00b602dc0308e51151214fc00b8a8703020044009822b000e2cfc3328d2f0d7a079414483f306f60d7c226811101f902de00f8a9300da02d40098017150e08ac020801f152601b44d180510022018c54884e9195e0b9454740b58022004c00b8a870456268c02080510669018605b8a8c803f018c548831309d2005c0318a910026007c5468011150e08ac0208cc3084a06fc53f401f80c62a441e1801100b6004c00b8a870082003c7288a89062613a456189f30e35004653f80631522016c00989a3001e2b4c54d801f152e0ec41db8a95152634740088a82803f2b4c54d8a7f00c62a446da8437151e018400f8a9480c3268c05280631522004c00b8a87075a0d1454980611351027e1e083f080c7041c0318a950026005c543822b1346010453f809f09d202d454d8009040e0eec03240b58026005c5438a7f00c62a541158041077a1e1c094409f8026005c543822b13460104028809f153613cc1de87b50669027e53f8063152a004c00b8a871346002427783410f6a05043a38065803e2a5a031c013002e2a1c11589a30082060c19f83af153603fc2748063151229fc04f81bd00c9027e0ae80b51519018e00b8a871346004c0c18a9b00c62a3404f8a7f016b057c550409f802e2a1c03583af13460cfc009822b00820196028806480c7005c543806b075e268c19f80130456010402880b700c9005e00982511346005c1268a9b016a2a5403185f91521018e0e88017049a2a6c00980b5152a092c54682451512089c02089a315320d2403181c3150a0c4c04f40b782a62a0a031c06b00a200dc0fe817b00be184c30d866f0cfe390c0f0806304b20aec2b686fa816b005c1228a89049a2a6c00980411346074454c858703922a1433880630a7a14fc33e8a930c2e15cc6f88a8e813f061400989a3002e0914544824d1536031405b8059000e2a4c29f809f1be22a3c025802f05be0b8c5488559068213ac0e188a0802f01640078017152a347454980b9016a2a4205cc017152a016400783c3017102d600b8a9500b2003c05a8a97078a02e635680c6816b005c54a8013134602d41a08a9900122a6c385822f0082268c0288e010c26072c38640b5802e2a5402c8013008202d454c8009153608bc4d180f31b0102d616b80130082268c00786ad018e0f1c54d8aad01d9005e02c801304a2003c0e88a990d5a031c00b80bb15220c740c881c4802f268c54c80130082001c05a8a910a1e0f3c1e48a9b152e2a4c0e0870b002d02d627489a30692004c020831d15360f340dc4063845229ca009ca8b023208d400986ad001e13b42778a9b1522090c10f40139346018c02c805b14fe02d45438a91068202e43bb8281151a074c5428179006e017c30986ab1a12004c0dd8a9b014e0ae205cc0630172016c02c851f0a2e268c548834114fe179454b83bb02160c9a05cc9a300b22a1c05a8a7f05ba2a32031c1f515361ab428f89a3001e06d40318a870a2e056c6b180c715120b6c120806b167e2a343338d090c2635544d18347151e36d45698319152d018e0da81f515361ab44d1800f1af602e4548834101ae2a541e08a9305ae03b435a861d038e2a1401b806281af036c06b82d2817308fc3568007001e1cb41e7832b152a2a5c13f8031094202e213fc9a3047e1ab4007872d152a0d242c28a750c3a1b441608a82836b06d411ac1cd150d035e4d180371bee2a4c1e080d7152906d60fa8a9b1346003c11c815b1ac62a2416d8b3f1a12184c0da8a91077a081a0dac9a31596268c02f80391591056e11c86ad1346003c06283ab05b6081c548872d079e0f2454a8a97152616141a48679036a056c0b0818115022a3454482a11cda05e45424207868203fa0fac6ad1346003c0128243152a031c06d834907a20f3454881b9952635a435a861d0a6d064e1e383f483232a6c1e68a9307a62a5c0c882d700da015c06d83ab031a2a24114870b1a5a34ac55b832281772a2c2c6804107a20f2454d8a93038a06140c68a851cb62a2200bc34900a201b411783ab07be1c94734803105be02e2009cd090d56005c0098e4080c30f5c0208060810312f4272400995320464545819303a22a1c0eb89a3150a00dc11580b1150601041e380bb01022a440dc800909d2) (ReplayFast.packedGroup 6 0x224a023c0991d4a011c040413182620fda1aece8d08810d6e0cf837e86b311b41b68011138e119219ac8950c6e227a197c469091e16bc2d484610a960c92195c015098d0c9e2bc88a6864b123c2f34323858a0c762be85e8863315e475643178b7211c42ee4015802a132c2f7878c861b16dc2ad85dc85db11ac70f42e9889a0dca172c4af0a42133a171c51900090b6e73882d99c7a179a16ac5510aae09244e4413b8276286a169ceab08950b3631c88db0856238209dc13b027a04dc55942c380fa0002160c2c110a617bc42a42c18be617dc45542bb80ce01b455d42b9910a17dc46e42ab8bde220a150c7010e7a2dd214fc40f053d018623a8060853f1034017429d907a223c15b884a852b17cc2f7885e85170ecc2c483e8850730c461584f3180d0a061cf8df884ff004c1e687a0843f12f410f425d815e02c424782c90bd9096e3d58a7a84b30ab40f68d6082e301cc0b8425182c60a7c52242458162031471842419a92173a11fc15502be2e6211bc48f1d5908d651f800084671fec3ff85210ff108c60a1814b08de1eea0acc03502b1089e66a88c70695087e0d580168433149425789d0840f0ac43e485f70fb904fe0878d410d021a2433d86511a7e0b3409f4165895e1d4202dc5db0bb2016a097c165025d078e17f8cab03c600ba0fbc3a10562084410c8e451c4e373a0fac03d1a3e182a0f2c5791bdd078e0f58dba83c301bc10d41cb821e0ff434d89b48383012c6b541a3834606a401741bf8bee212a0deca27101506ee15b89b48373176c2ec84e501020bb20daceb508c1064e076846683230ed477f418f81c6064a0c6c0e31ba1061626189ea830711ac70741818ab637320aec49b0c2102a666180a90749014e029815d0c5d056e22e8cc082af107c66a414f8aca32920a0c523095e0bec2208e870db1046608c8c97054504c6184830f009232ea094c06700a2349206dc0db14be2a8a08cc24b038902860c080a082170d5c3b28540820f157465240818ab60202082c26d0e5503fe0cf86ff0d06287426840fd895e170c2cf40f58b92124c2bf85e681e7148c64840ed825604c40b2846081b701dc52f8b9b04062ea206ccddf0659035e1258dc6817b00a4016830b0c020c3a05dc20303fe30ca05cc0fb072d02de2e485ea816b36842f540ad97da2b041008bfc81570cec6f288d6814f077c33940a5855a07b45188175087101ae2ab8223079a3b3a002c00501ea01ac298852b11a901ae07a806b11b9028e2ae8ef280d7132407a875e80cb00b40f881f70492013a031c55f03da0ab411140618562051a02dc3a9074a0b841bc405980ea0164126851a808316dc7174021846229ba00fc0fb1dc2107200bc56309c9004e2af81ed0aad00461b68dce801f158c0d582f2801704f44f340098502041432089de800f058c0a14005817a0b6405f88aa800715746f74001800200145438003151a08b42c54003800a2a1c0e68005150e268c00080a70022032454580e5045e08a40018a9b15122a440048c97031e147c274850d152637a476b8634800b000411b8a8d04722a6c00880ad0c5a2a541158a8b13462a0c05180c9000a2a146a986190c3a196436881d915320d242f28ab1152d0016000822b03a62a2a001c00104522a241178a9b0456326c54340018002005c00880e5000e2a4c5418013152229fc4d18005150e000c309863b1a12330c189842509d22ad4393400794fe0ee41db800680072a0c0028a8714fe268c00b801101ca00040098a91019236140058003151e32bc05484e9084a0d3c6628726800b00040098a91000a2a140c2826f094500164d180171516004406480b1001e354c309861b0cde19fc00f8a89022a0014546401f8c3619fc30986bb002e2a2c0008013152200440648c97193613a42818a9b1532161c12d81fb00fe14f42b840178002029453f8011019202c44d1800f01c6078c54a8a9b0762005c54b8a870bca097200bc01315220ec41d98a971536143c71e401394fe0ebc1de83bb152a001e0328a9a800329fc21e8000800b05ec55f400180020014543800700262a2c00880c9134601446878031007200dc00b8a8e800f0044003800f00d601b40348a8915262a040c682a11cea38dc099845b14c100160008a7f003e10f40108a8b14fe004406480b31346014437d8d2d1a1e1e943098667000a10946aa81bb063e13a41998a9080430004009801f80d601a4535401394fe0044541815101c62a5406480b31346014437d8d0f0c26000c01c8d550d5e2a3c19f8aa4800329fc00880c913462a340ae80210b16004406489a314fe2a340ae802114fe2a340ae89a300a2004406480010df6184c0058a8f002600c401b8017950a061400880b1015a02ac4d18007038a13a4017879d05be2a4c0e58a910e922a62009ca7f151a05744d18051002203240008d0e8017268c01c801680032a3453f80010016004c54280170c2634241b081c9150d005e00880c91b0a268a009ca8d1506268c0348a81000229fc0ae80110192001c00782cb0d26354c09a861302561a7c14482c28023018c548806100220f3c38d401180c62a444d18013002e2a1c0308a7f02ba2a34008800f02ae2a04038805b02be2a5c65e8a9b029e2a6400f8a950b123944544822b008202d430d867f14e6075c54240b5816a007c54a80631522))) (q (ReplayFast.packedGroup 6 0x9540f880c51d9918a62f788868c4f0e7430f412d949204b230fc57d0af6031a308c1dd0c1f0d446dd460b8c021f3c20087d08c07162c0bf460187fa0fec3eb45fd8bee20aa2e2c5c5106a170c41d45c58b8a171c46642d58b62156c16a80808bf31fcc03e88ae85170a2c464458b8af227e418c873303d2162a0dfc1bf1081089e11386910bfd155645b88c1063e225219ac555066914de29b88b28b9b155c2a8857d1cd516fe234848f086916f626382e11b7516be12884288b3f1a746f642b7856e1f8a2c5c495059110e61648438863b07c466c831c8b0b11d42144463803a006c2be857b03e20dcc2ab428b8bb60a2c231457f8ffe17dc3f543df8be60f7a136c5ef04da1a5c155c5f3055515d60a2851f0ae915de0ee826c8aeb2dd439c869504db17bc2f98741099e21e43e3826d19c914b62f785f3070a217a293c23516710b562d985ad05aa0b841288373138a030c05a44cf8bde133a28ec5c90af2130c75687330a4e353424a851d0592330c1238ea28a4f15e42e4831901ae17a21efca2f0a5a149c44040038aba17242bc80031986085a1acc48f065e0f7c1ac860e8ae3157464f456d897a065c29a41c5818a07120b4c4a702d205f22acc4db094e0e3c230450d8a1a1564529834118e115661a3833914a9151629c8144898b048c237840d06e2119a032c4c500ca15122aac555117a0bd417c88b08aab0bdc17c88ac859b14fc166454f85f21d622a5c0c1015e098a2a2c36b1b9d14de17d88c489db1fe429787fe827310cc77c833b139e00042768139163d13b6596833b165d0f3e1e784aa89d713b451684eb146d14d604083f71b75092612481f089db13b44e6453389b605f42b3452b8dfa3a5a019c03500660002292cdaf1b82000228bc1790a2e282a291c3570d9d0f2e23483ca8a3714a41ee84bf85ea089a24bc31f044d109e0be886a82ff05fc3a043ff81fe1b8a0bfc17f084d0af625684e482ff1dd40bf42ab90ce214c42f8d2310f105fe2f9817e851b0bfc182802e851738e42f6428781d60282081c2bd02060a1a0bfc17f0b8202643b085ef1012219c3e385cf19da269213bc2510b6905fe04c842905160aac2e085cf0e720ffc0bf85610c8a146c14686d50d0617043b9872b095a12d413b80f705de17bc2728497101109de402887504ee12a60cc82f2851b146c04c85c10b9e1ce4388869508ea123c2f78783101220fc25f81df09520a320bfc42901320aac2e085cf0e721b542928ee30a36288c23a85c102fe148a292c7730bde105416082f510bd0ffe23a8061056201c41ff814a8a471b541fd872b096a214438e885c85571124507428b8b82026414585cf0e721bfc16085fd05550a2e04c84290b82148c2e787390d06112414545239c661124319852510c50ffe03b86c70b82158c719808b03560ffc427886f10b20bd429143ff8daa0fec66a83ff095a102c395811f0a35149642b87891099146e133851a820b12d4082452387ba0e2228dc26d10010a2e43187e50bc6200a05ec0dd0515009e01380bc84a316b412842bb80d20aea02ac05514cd145e11589e280d701ac2a940ab807202aa05ec01b0179144e1a48a148047157c011446d8bde11b2288cc8519120cec53d450d98ee296c19d8c728a17327c21442518b6609444d34443888610a21f2c2c7058a0f920bfc0f50b92123c0bf83cb023a02d2265c48f1d55126624c84148973272c4f089b1179d12261fe8e92836b11a40da445b81f612e204cc099058106d62d481b4813314ac29980990911094624782510bd50266214844908b6003c2658099099614cc3b145098b6e141e2b08c9e8a0b107c08e848f0169132e160845b0a3e14cc28384cb0a6611b2265c53308b612ec28f85f3085220a428481990b261a2436d850519aa111c265450988ea1bd478482ef0bb215840a3810d088e37ac43780491c520fec66a886b1d561b4c3b588788a0f11b425d85f310521f1c13380fb0972141617782f50e32217a22dc2c10a6214cc22d4501998a1eca0dac5af091e06d419244f985620102140c4ab1d56176c140822289ef16fc2de84ef8be621b2268c5f30bde1c1416044cf8be620fa235c5ef08d5132e427853310dd131e4648dbb0af60dca25fc1df13f63acc2a241a5835a069401744a388d217720cac1950aa9128623085d30b6912761e180d8891317cc44344818be621ba236c5f3101111ae2f987c6887710ec6a0445d8bde116e2f9888284f70fec07d827a887f00dc3d7443d84ce03ca21dc10f0e6110e64ed85e8886f1004502425f84be09840634435895626e405a442b908a215415b882e883f1eec09984950bd5107653080c6800f02d400385ea883309d406c44119d56031c0708dea82e3030c2c1409781be025a00ac01502e10a7e00a829e834700540d141e3802a078a05ec0150179103e00a8d1c804b0054012440b802a12fa1fbc0150f3905f600a817c87e300543cf4271802a09c21f4c0151ca10f9600a878a818f0054063402f802a00ba1f1cb6316ce10b4589432b86561e821efc48f1c2d0f2e24789a70f2a11921e4c7b906490f164e18b188763378423243a993723aaa1cbc61f0dc50e4e0fc89d5048e17a210bc4c3042d0e0e2ae89f486ff044408986c0851f0ad41474379805210421bbc3d70eb50d863818ee886bf17243cc40998bde) (q (ReplayFast.packedGroup 6 0xe2c25384610b56031202dc3a502b612aa014c5b70ac606ac00b81d9064e02cc214821b00e600a4253805b03d2125407f40298356005c00785b70ac6076419387750ef602cc21489e9046a039410d81dd055a176c03982ef1146147c1bd84c909560f5c1c58247018200a40f180e7027604340618193030e081c1f581a1112a15541a541a1882a1b4c33d801f192610ac1488844803f212400f88148327064c39c86950daa068420a8cd501ee1674300845b102506860d085ef08c60d2a0d0c82d10863264426413b8436325c3ba81fb026e064c39c86d50276182c20a85ef0fa504ee15d8ef9027610cc25c8125006605e40d0865d0cbe17ec30a82d715b22bb209bc77503f6061c1038ef9086604942aa800101f60b5440a40298436325c15681fb02fe07e42c18187040e00a42f687bb1df210cc25c812509e6000455e8137159d091e10d807307d2105c06341e1997e0a7446288d1039620f2062c5eb048e290200ac3e9002a17a2061c6b70d721a5436a873d03260fac20a8869106606ec42340b38b6e158c0d5801703b20c9c15687750bb601cc451823501660cb406180c5089605f40f0836309550cb61b3866b04a902ce0d5801707320e542db856303b20c9c10888a30166003c3ba877b08960cb41e9828086d729742fb83658736206a196c49307a90c9e2ee839f044908d62db8a3c83df21f434086e50cf6381c3088e0a83cf079c2c14187830e22220bac1dd0c1e1162035c1ef0a4d012611a87de8023158c25e817503da0204035801100910c7642785f7112d01b602b806d076a34b2183c4e90a2d0c1618e89f68607386c2d88012843f330c4e9877b0745028e10f82ff01450a3620c832c815f02c405782c8809b0a34026430189fa39c217bc3ad06fa1d0a0c4c37903110bb61c6879281b3036424e83ce85d70bac22742e78606139a026c04d09c9068e0d1821a85ab0c7c40640a38b6e12f41d080a2853f11744fe42958d9618341c482030b210a2e2fb886884db38ec4d4833105ce1182053c715014d0136026840a846b1fc407d87c0842f15e410b41ef800208d41018b4c83c312341b283b0830f17dc46f413185f20b02054ccc301520e9a072c3ed0112098407240ff82fa031c12f808901c901ce03981e08007062c7198002811b06c40c38daa800710a40bf818b01fe02340018429099205fc0c5848b058214c429d8331089204c42ae82d5094e0abc70b811d0b5602d2098c36d0aba04c2046c4c500c9000e2ae8dc308f2111c00181e504da0abc14a836b03de023401740ff8852112416085310bde3abc2e787390daa0a2c07f829e85ab023426d830f05572654150c98d067623fa14fc7f50c4a1fba14ac11f028d047623c836d023a1192147cae309e62bfa0c5c09908da11ac21484490be617bc0c588668517205c312880e84ff1b6c220402380c6008c22e427785f6106a10cc5b9080e06d413b41b3889a32c20c2c3270b15008e2148295043213a40bf853d0be61d042f78eb7101217041af8ead0b9209c419282b508f621bc43c84010046147c0c289ed03660c54352868f0861008e2f785f310121d042e083970eda008c1ff8782804705fc011860284330a5403183df043217cc314421985820a8410c42758cf60a3a138c5791a9909b6261838280d301a41bf41e3860a078a0fbc4bd03ed04b60cf843c804707b4011804900320074176826d0b6204b470d426d802609fc1b942659d3a3bd211dc2f70581082613a82ea83e30ac42b185b70f2d07ae2db855b0f6d064e27b85ce80c71d0421480630b6e064c15885630f2d064e0bf80630b6e156c0c98797055e11240f841938ab6018c2db80810326123c17780990b82173c39c86c708ea10d42d58eab08c20f5c1a8852c83270abc251418b81f6165420285ce8307100c2e7409381f61d744d2406382fe156c25e808100c60bfc13883a1073a16dc051806b0eea024a035c2ad03da01aa051c36d014600440f5802f053e37f470b80ef0475024e0bf808100c60c0c225809302fe156c03185b70a15024e031817f097a0204181827103ee156c17984f70132173c39c86950126176c1308209119236ec313838b10ed04961328dae812715dc10d406382fe020413880930093008c02480628127024c0bf81250102060c464857b04e236ec713821b04c20e7412f855b0446176c214849b1c61060e0bf80810126334c18581250852156c2db84a308d2123c2df85ab0326062c145412584e205fc04085bd03da05fc04085bd01260774136409382fe051429c817f04e20aac2148407097a024c2ad8145073a16dc2518251091e269c0c1828b06de040416a821b039e097c092856c85ab09ac43542ab84e205fc25e80930046020418084c703ba15d2138c17f0a8a10bc0bf80810ab60e742db82ab05fe0c1413882b30a150aae16a842f01322dd439c86d50bde16bc15542d58b6e05fc21784bd01020c1c1ce830104e2228c16a8428885f10bc2144463917e22d418f8892885f02640bf80810ec210bc239835905de2dd422387390e7a1cdc36a86b90dbe17bc24c88b9117e22d44498c9308021fa2217c17f01021d84177809902fe12f42db85ef16ea1ce436a8463085e102415544638be621bc66a886683e3156c04084bd0616334c316857d08c607c429a407d915a01f43f8462d9192) (ReplayFast.packedGroup 6 0xfe42d2840d10d603840d1853303c2069402086f4806b005c07a848f06320f2c05b85c9000e058c05a82991d2a08dc2c080c7006205fc71c8219036a09441ba8657055200b400e886b0b6e17440708335044224844ba890f036202ec0244007802e123c2e481211dc6001c2d98505134d001e00b85c91dc6132c247803500760e44003403b806a005c26582370b02123c18c80b701ea172474a83cb05d6058c2ea8410806b005c2e48ee3091e0484234850508c900ce12084ce8063038c4354017802e21ac0f7848f006203044dc8583023a05aa018c0311d2a005c435802508d2111c136844903de123c2268033006a16ac2f084611376013416080050a7601641f6803a80b3127c718830901921434288816100b22dc46358c2b15fe29b409e811680b30eec24286f30c2e14944eb80b313e101360128447009a00ec05883ed0b061524712404d8202075c026808109ca160c1c78244809b147c4dd83d705de0e2c0118187009a04ec3e5404d80460dac011821b000201ac113807d092e1fb201ac0330062094474a801710d60094234844903de123c2f580e703d2031c0be80c901c20b242438259006a16dc2ad85b509460fe42068299052e06940dc802300830bbc1b5806b007f1f843ef87f101261f0201ac48f0bd621ac0f781e900660944234844704da112400b849f089a0b04002853b0612144401a8139053200fc020818b06d501064eb8b69078a2dc40558b76807f152422f85b5003e250409e8916806b08fc01f846b042100ce43581ef006500c643581ef006200ce2d4832f03d100c600b848f1d2a3b8c090813510d60094234844704da11240f7849f089a00cc2f585ab0b5a118408089bb1bd6176415880350a7626ec0eb81d1032e13941fb804d013e00c403180c9008215fc4d580db069a1ebc60440418082036c4d582dd0f5e02b2020c7e1056e1faa01ac9bb1bd6176409a8025093e00ec06483ed0efe389416080050a1a14440b0803f09060f1412d87a7006a1a4c0d3403f8de61be430b865b0a4a05bc509403b86a2009422385690c3e0164718809f02fe076c0c3871903320b040028771019e14ac18f88ca8067005c2478e951dc621ac0f785e1049e031c0708006802f123c19285ab08d211842d4886b03de3a5400b81211dc609740198e31013e0da41c781ae8067123c2f683250b56269c0b180171dc60b241258e55024204d471c8d4d08d211844d485a9093e11341608033046217642a9817f030e14ec0028c4f050608fc02081f7019a016a019c48f064a16ac2348461137621aa00bc449091e17b419285ab134e38e40b18d4d08d211844d485a910d6113401982c90256395412580190056005c16081cb007e00ec1c8826a807f11a424785ab0b4221ac2ac82448077127c2ec82b30aa607ec0bf844f030e0dec29d8005189e0a0c11f81f70de2188402080cd0076020c01f8b6880830a3c584401780660974234848f064a16ac23085a90b4221ac0f78e31013e005c2ac4033891e11242f683250b56269c71c81631a9a11a423089a90b5216b44358e95093e1134162829902fa103c1ed89bb0192038c0fc84c90082156c0bf8573089e061c01682d10232019c29286130c2a1bbc35481e109c6313c0cc821106d600cc000822707c60d1c17e880d07f6056a113c5f90fb108461b5823f078a120a0f0c1d703c1019e0c3806703ae0dac03589d90ffa15ac3ff41f9858214ec00283090a2208fc0fb86f30c2e18fc292825b142627c444c89d683ef1214241831b077e32320f7c48f08d20f041e383c883d3039c2c1832483c7265419d898c83c30dac035857e83970e2c6cc40178e32005c15941af834a13920b5c3590b05019e033809909d6061a033ca7b14da293c53e89bd148628d411f83bb00ce05aa0d3ca471855068630f832a83270924316415b87ce225209dc7d50fb21f3409784be826f043c0f740cf98d631445e38c2b18ee2c4453640cd819a033c60a402f83560042009c4bd0026069c0d78a3106e200ba097c7d9063e1f2a082c321096e13d207fc02d003a06c2073c48f064a093c2f540e587020342062c2b10f45030e2268caa816703a42168c2905e1028e4488d5d05ed0226101812480b71be432d816e80531134766401f924e1772007c429035600a4273800f00b6138425682e7028a05fc3ba82ad0bb60bbc0fd8187040e0b04044801f05de0a2c18f85c30a52089a044ccbf118a206c46782690e6900a601480170b5206ac0fd85b70846022421481bf0a0e081c05185e90bce0c9415a847b03c217dc434882b039621ea051c0290b6e10a42838207001e06ac2118447011206fc00b84bd098216a41c984ad03f6028c2f5847b091e0fac2e281e10bee20ac670887a8147136425e800f049e160c1e683c71bfe06ac0ec8d9c81130ab402dc509085100a600b84bd02fd005e0d585630b6e228c00b81d9064e00a40fb817f00b501ce2fb88ce80b716dc2b181ab002e0764193800f00520e6404483950422228c0fb82ad0eea0bbc11a805b08520a0423d85db0eea01cc1038187055a171416080a30dc233ac00f40a38daa10544618833020a211a039c3f908ce0faa00fc01f116d016e225828110d604ba014c0b30356005c00785b70ac6076419387750ef6176c03982ff11460dec10d84290052028c0bf813700b6)))) (q (q (ReplayFast.packedGroup 6 0xc240548085014a0d04045407180ee1dd42e985d100e201d4054809f010901d62db85b900e90296052820103b225c2052c1d912a9027e03882c10676022e475820111dd02164a6820112d901d6001833480e3252c100896a806725840198ed3133901be1a082c080d7152c4d785a30b42038c01287b104c501962dc800280b3266c47f82c1144a36941a2898c807f0d244c4403392c226742798990805b23b447b84f3120100463cb8428801f07b4157855f0022088c12c82610352003c181807500b1003e0f682af0abe004411181a904b20984038800e80230abc037808501160164007c11f02360682001c429088e00040078003002211d40bf80c5030a13e429d82c105b6265471983090541004623a817f030a13e400240038bde000c003809e8007111c0bf8007000200442f78eaf08da1db404c80030b6e156c016819903120c14019402d9d5e0204177818280071db4001845c80231db400885ef000711b424080030be61e0c3a0885f06ba178a008c00f02fe07ac22e400f800e17bc2f9846d0e8211ac007876c800300043b3846d0003036408e8105000e17242dd85a1000200b401f8011020e00cc0cc809901020bbc2e787390daa03dc031c5ef013d00ce2688032807f16840168001007e28f40c5402d805a000406c811d020a17242e585a100c61e6c01181990be60194035881f10420504412406b8be6099c2c980f30d12217413f80da80cb001c42d88731046164c34486db1a460b02031c02d007f00042e4845d0bde17cc3c18741025a221a016c00101b204142dd85a10ab6018c0cc80110f6e133c04c824080230004082811d000e11ac2f785f30e82003e07d874b10f1000601680d900d602041778105000e003c2e583eb0b92061c08e85ad000207c4008806501f6106c369858f014a0102000c5c9001e03640168105000e01ac04085bd0616172c177855b07d6061c08e85a103261edc023806501f6000401f8093136501ae0eb8105005a003c0d5819901b2156c2e585c9030e04742d485a10302389417785cd0f6e02e4032c7d90fba1f34097851b0f95003e082847300ca177c25580d9005a156c08280070b52003c6dd8cab02560602007c10501b201942be802d073a003c284855b0b521534081814500d61732081c0d900ca15342e4810508e600b41f683d7030e04742d485a10a3e040c04082ef021e125c1604103801e156c0d685cd09ba3b241d34065820a00b428480d90ab6001c2e585a91c9e09540328cab09ca08342f6849507c101962e5879101b200b412a8351020a11cc00385c9030e0474255847b00ca3b9c16040658dc21b9c6eb858e805b045c2e48187023a172c1608cb3000a0c7c03283350612335463e86d91ce200b43808c8718963ba4278811880cb045c2e4818705820c7c0028cb301b204740828007093e172c2d084730aba087c0908139020604d408380651856188c61f8a6d087e2f1a081c2ef063e33545b886d30b1e03ec081413998fa0be415c41218b9604742e48187058232cc0028117020a11cc06c855d043e16842b8831f040e03ec5b841178b96041400385c9030e16ec08b411990721cec46540d982fe036408280070b960fac2e4811d0b760484515829f02fe061c08c85210272099c0988a16827305fc2fe412182fe17240c380d90232041400385cb07d604742dd85a1027200d40908565193e081c07d8607107904862e585c9020a001c0bf83eb01b200d40c38119024104e6082817f000e036408e88e111ba2344459853706ae019a090c76911b90366082811d000e17242e5818707d604844708035107a233c25a86050da604e406c88b28273172c4678035023a17240c3883d04ce16a42b0873505de1c64095c1d709c9048651585fd0b961e3c2e48187024215ac3aa4121820a17242e58267000e0fac0c385bb058214a418f85f70e0e12d4446411d8eda19d208bc3eb116e045c18e4119895e12d446d4117906a232c1338164821f172c3c841058b96112a081c7db0f861f6421b87c481cf19842f540db89de061a06cc71d0581033e2d185b71441016e02d862a80a7016c029403180b600c2066c05b1b21030602d87248177016c78040b580b63b2a059c05b0df502b602d8d168157016c679401589260052052c67b0dca043c0ba8e0a813f17cc43c4083810608041018968810725140ff894680fb13f429d406b85360a5c0b44067882610a42c780f707fa1b6436986dd0db61b2c38a86e50d160e146eb83d708f6019c01a88e100d615042b48d4d119e1ca441e406b806a166c13c8eab06c9019e2c780f70db21b2c39f82c080b7016c2f9806680230044052406780b617bc3be405b8f0a17dc3de40599c3607b413982a7058e068202ac2650bc500b61988333005a0712027c02d009e198a026c22902f6397a008c39d002101262e181048083133c0df403b800e107a01ac46d103500c60698054802f171c081401381f60ff4087843b117613ea008c0130021001e2478017063205fc0188017046e160424780b71d2a001c4d38163084d001e20485a50062001c1288017046e16042478319016e172474a846910d603640be815d02c611941c8857305da0acc1608139040d00c6003848f002e02dc11b8581063203d42e48e9508d20f2c10c81631c7205fc06380b50062121c14c803508c2) (q (ReplayFast.packedGroup 6 0xedc47e401f91fe168427f85e88013002401c801b12fa260c01b85d30baa16e42e8894102a60b2c02e8a11003e04d407d846d14b9002601c802b09d200f424f84a703a200b400480d515b2184c30c8d090cb228344b1893912b6058404d4009803625cc49d8959001224aa01ec5b907de112c1bd842503a200b401e83f5196a010a01ec037003603240708d850c26185431d8d090c4200f44b98a03125500f6506803d1211011600d8977141a257a021c3c301f100e60158027003616dc2dc894712aa252411682c10072253419d894b06120e2c1cc894f120e0ed40948153126d00e600d894701aa140c4a182dd125100ae2d085eb006223fc0138955130600ac01c89411c7a054c00d897d045a03544ca801d00be030430d83bd076a19fc4d08999022a04044b84039810a23d402288ea805716dc657853b004e25544c1899511fe00dc00d897d045a174c2ea85d11282054c01583b51332281c48b800b003d00ae47f801b12fa03540664027803616dc2d185a10ba200ac0258a01004e075c0e48519008602340fd804f132a266447f897d12ca015c1da80d5045600e44c1894102a60b2c05540398056075c0e485a10b46012c500851900ca061c01c85b70086009c2e8808d0aae013c47f820f122e259400d897d045626544cc83b50bca267c4a081550251013e2db8004808700ac0e485a103ae168c0258a010a3201940c38039078e160c12785eb016236b201cc99714b100b600d88e5123a246c48f8d05123100ae16081d700e2075c015802d11fe075c2d185a1039200e428a82d8807300e4497801b12fa259411580d500a2174c2ea85d105ba361400f89411306184c07481510bca18ec059899f0e4e0edc2128cc3133100b601583c3058216dc2ea85b9068e001401681c909d223b447388e511d203a40a8804307ea0fbc0708003012227fc17c88188087010c2db849f088e193466182d101fe23e405080e511de083c471402b83ae23d44c6802b005b16dc2d185a10a3e00140e48514805716dc012898d000a0724274892d003625d44ae822b00a2035416e834f124224f44c08cc502b222642f28613084a262c661809d130d009e2db85b905c20e2c18840258b6e01f200dc77500560b04016802700360f446fd88f50ba6174404582430d5a1cb44dc80a901c60094476864d05a239c427481d311d623946e888e7008a082c07480a111dd009e012802d0a3e009a012c02d003600ac35682c10eea16dc2dc8ac711ee00fc19e830911f60dec1cc8025031e238c0a6849f11d2034447240318b6e14ea016c1d9005623fa00dc1cd00ca006c01587750ba617440c3806b043e00b200dc02b00361dd42e985a10ba213a401881d5039e033c48088eb11da330c0bc8ed311f21994697812711de019403580a914ae082c1d1804f195100c62d185a10a2a00c40db406b805616dc2dc806a806317442d187751986154401585d30b6e16e40e3890111fe23ac04c8031015201ae184833511e900c604c802b0eea330c47c85b714ae3af447a88ef099a14fc46d402b8eea174c2d185a10ba201d404a821f005607346c4402b858200c41a380750eea174466185d3012a02a452b83a3195200ac2d2806b011e1ab41e1825f0b4e082c52480ed042a0214168821f09d21754180850f12ca007c49a828712e100c603a87750ba2330c2e980950152295c1d18ca900561694035808f0d5a0f0c12f85a7041629240768215010a0b4410f84e9006225ac49089310a1e03ac050895c80d701d43ba85d11986174c04a80a914ae0e8c03b806a806301d42e987750ba202540548a571986261c2db85a30aa2263c01881cf1d7a2634166896a806301d42e987750ba202540548a571986261c4c783b907460f0c10f84e900ee1ab44ae823900d6097c0a68031127902560ec85b70b720c243ba807519860b04225849f059e02541a4808b131102564cc899b0146263203ac1d900360b042db85b9003a0c241bd8075144a0e64092891680eb16dc2dc830906f6006c1608349068226441cc81251221007601f81e280370b043ba85b70b4616842dc81fb003603fc31181d5038e19541988070803707ec00d801d00d71dd403a89d303b201aa042c039006e252a03ac2c103b200cc3d68071855600fe0428339068223d2019c91712220d0447140278b6e168c2d082e2803b00cc00d802703f60b0400e88fb13220d040ec899a8067006c01381fb058200740ec8a50803b037c3ba85d30ba2330c52b83a3012a025c00e8db30eea16e4169402785821dd42e985b70b7217444898027121e0c240548911067e238a013c2c1068a238a00dc07100ee07ec16087750ba616dc2dc85d1003600cc013807501520c24045803f11e9022e1a3834311f501d61608a4d1321009e28f82c100ea009c042c985068e23da019c01b00ee00cc03a81d9132901d611e86ad0eea174c2e880a913721cb2019c01b00ee0b043ba85d30b6e16e42e881d9133626540548309131a0d1447f401b847a01dc16085d30b6e16e42e8831500ea032c1a0833b067e0214512898912a2073c18483a51aa60b84309830f1a12006c4ee8032810b0764013898c80eb01d40ec88fe80eb0b0419e88fb05820ce428f88f5004f08f42db85a30b7217441848027071607cc0c6855080e301dc16087750ba616dc2dc85d100e2) (ReplayFast.packedGroup 6 0x21600188148107000c420407f800621fa03ec003111d01d6001883080e3000c457406f80062182036c003116501ae00187dc80cb000c4084063800620aa02fc0030ffd017600187ea80b7000c46940598006212a02bc0031039014e001883c80a3000c3e4404f8006021c32282b8809b001c673800c8097000c3b8404588ea0abc02282c7058a1072022c16d0bda02dc0f340038ec2000a021c2f5058100ae2b3802a807f000c462403d833e09f200ac495002900e643785ef10e10046003800c80130024008403780120822019c009018900c6004828c805b00243d1402b80121e5a013c009193d0096004814e804700243db401f801216d200ec0090bb9006e29482c0801b018c2c7400b87ba0b02004c2c1001a002c004801b0b6e16842dc801d11f623b406e822b003e23d4184837b0046076c475853b02f213a450585170cca19b43338cfb11c61af435a8a57140e23dc06788f9075e0b5c0368191065211fc47e85e511e6014c47340238b6e16e400e801f11ea002447d862305be23dc19e81d711fd007e004801d11f60d0c47f81d70012007447d833711ee0d0c47f85b70a7613f448083b309d2003406e800b11da23ac05d88e702a223a200ec00d0016002400d85b7143e007c4b080231312022c4cd853b09d2075c00e40238012002c00f89610036287c2e985b70b721744184802313220d044cd853b09d2009431182e101fe0e94107896f124a2cfc6808dc0804b16dc004899b0a7613a400589610036287c006801d803a2542011c5b70b720c24004800b12c200342e985d105be295c3118a3312260c1c4a8401f801a002c2db85b9068a0cfc1a4801f12ca25744af830914ae07040b9837b1212250c4b3822f0b1207d200fc01f03ae144a00fc00d04560d140058009003616dc0ed853b003e00944a58a5702e636d4483895712a624a41d9815f0251007e274801b143e00762b78a0c801b002c004801b0b6e16e44bc88f112b2287c00686131a120b041a2833f069225d44bb897d038205cc29d894712fe26b2006cd55003622444ba833f12ee295c292400b8016002400d801f12f2007400681fd192e25ba006c01b0012002c00f8031133607242ea85d1001a009a00fc00b0392007c64b81d10b6e001400d897d12aa07f44b8401f8016325c0e881c90036002400f8a1f001617542e8821d004e25f44aa89710046289402c8313134239744cc402383a2006c00585d50ba2072410e8027003e25540048a1f1a16184c3378022804f16dc03282328047006c2d0897d12aa25c47218027009a14f44d08289049a05c421c401f8392002c0e888ff00ca16dc00d88f1001223ec2c688dd0baa17444758779001b325c10e400b801a002c0048023003e140c287899b134200ac0e489548057162411785b70b72009c1a2898d0612295c1bd81f5122d009e01b8589006a08bc2db872f1152067c30e88dd0da217c405e401f8012002c0e8801e804b28a44a840238016074447f401f944a0b02006c00b0012006c4be897911e2140c4bb833f0581002e00d800b11e200244bc83490581002e004800d0016161c2c6899d0a1e01bc4c8400b801a0024005401d83922542005c5b70b720b040458341069226444c48d670a1e0c2452b804b133a0dec489800b12a1003600485b70b7223ec2c682c101160cf447a88f70612295c6b3850f06f6238c025890111d6002e11781f48013002428f802700360b040ed800b007e16dc002850f07860b0400d85d30b4617542e8801d07de0fcc22380e1198608940a5855100fe008c00684ec803b16dc002850f0786168400e80e100560fd200ec5d30ba21dd4054400b804e006c004851f0b6e076c00282c10b4616842d385d50b7217442d2830906f60e2c1cc8225003a002c2878db50aa2128404c807f001a00e2005c51f003600cc00f802511e223cc475800b11d1009600d8341024a25dc101894c803b16dc2dc830907320dec004851f004e006c0ed800503860b0435685a10b4a00740db80330bca129424f817d029a007c06888e9068224fa00fc9230682239200ec5a10a1e36d42f3400d8036020c486890703fa242a004c02d08f616842f383c7003e0b040048027003616dc2d385d50b7217442d2801d0a76009427f84e90af2129400689771276256419d83bb01a605544ba8021061225a41f6839907ca089467b400d88f616942d085b9094a001c2f3857909d2035401e8937129a250c0aa83bb045600342168928807b035423d85a10bce0f1c2dc8003058200f407083f307322b643098d09008a283419d895c807b006c2ea85d1044a00e41018909120a2444115817902aa0eec05640398b6e16e43fe87ff0fee1fc43ab87f8803b0f1c160801b0b6e16e44be895503b600e400e830907320dec04489168073143c56e826e805b007c013802d094e10a2016c2c1003616dc2d085b9133e254c2f3897b0a76009427f84e91326258c19d85171316282448a402b894e179a00fc0270b6e168447f853b11d2007c25388fd005613fc2f3402b82aa16dc47f853b09d2009c475801b11e223b428b805b11c60edc4dd88f8803f23a42db853b09d223ac00d88f10b72112c21288e702a207444768a0d11ca140433440098012009c47588f3003623c401584e911d2054c00f88ed0a2e016c47183ab01c226ec1fa88f9094e))) (q (ReplayFast.packedGroup 6 0x1a0430484ad03ae137a009c4e5010212b425d804b0d4e029c04e4009882a1b6436986dd0d721b7c3458d3d03320bcc04e80b700120ddc452400d8006067c059813100c9002e01380110122004c0464007803e001a004c0b7003602e2003c00900b6002c003806c8017002403e805b0022001401a806b027e112404f4009801210a402580110142111c0114009885200240c280a5013a0024008800504d21dd40058091001a000c05f85f7095e004403780390b86100411d8a16801b04dc012400b8abe00b418b80208013019c2148009000a0a2400680150a3e002a00ac55b097a00440a281810b9a00a4061876e8017001400b8d3d0d0e18342fb805d011200340508015002209a4005859104ae094c00e804300490076340867b0d0e1b2c2ad84bd05120e241c281ff00f60d441a98355052609542ab806902ee092200bc0050512147404e85f700ba022400680a1002a00441348199033a066c040814505de147c00582950d32018c00b85910e461b1c1c4838500f208041a98355052636c415f8068802f0a54375869903360674008800504d2095c12981fd04060a4c6d883890222044c15a86c9113a1244384804f0092325423e8068801b0014134828900190026002826905120acc2148009001b000c28e809d06b60072004c01706190016006800908520014050800700d50016020800908521dd42fb805100de001402580238bee00e42008449023a002c01180430a45007e24f8428801302940048429003e03ec012c4490239007e74d86890db61124673811c8033014c2e386068013014c2fb8062800f00441bd80090892001a004c009089200fa004c00500b20dec1fe801f004a0d4400480190bb200d4134802b08a2010c223808703ca02742e180b70bfd00ae1fe805908aa11ec22380870086335436982750175006623a814b028e043422a847b1d5638a400c83a901610026158855f001100961fe84751bae116423d810d00c2050c0a385d9048a3aac0708e3113760f1c0ca401f800a016423a86e90d0a1b5c01980351a7a066404d80031c560202003c06d007e11d40258357000e0abc015814b0dd601dc3658043070d001e036804b06ae00fc1fe8059005e1a040008447006a021c69e8007021a00ec07880ef0d9a007c37684ad0e52014a003c199006a09a423a8061028e017c04d85d903be000c0128006805f01b41ab84750dca1c3c6eb86cd08f604340308143028e017c2ec8e9103be3aac0018e8f0f5a279415e402b800a0abc0258085028d00962e183d8804728440218414802b15a46a68289002a012c2b5809d1d5a1ccc07a85c901ae00c4210401586f600442b4828904aa156c0d980a9013a15a4144856b0096232422480bd000202bc00a85e6800b00142ad800e8043008c01080030b0a17dc01f80970125008e01080030b0a175c037807d004601fc23880ab0002023c50883fd05f609dc36c870105ca028c04e819f13ee01740f68036804717d403e40218852005e238801700421614028808f00de020c017804705860172010c017004200bc0204021814a161423880470bee01b403580990586017a00bc0a5015611c42c28017004217dc0284021815611c409b811c802f01ac09b803e800f0bcc04e40058852008c02280250006001c157801100560154029806d006a022c03e809b0b26099c34386810d16001433b86e50d1a021c00b84010b8e1d4c07e84b3013a0c642e4835f01ea11ec0b38323056a031c229828501920d4c05a8021040901562248067004601140128003014217dc0318a1105f602cc02a404f80e600e2022c0070aba013a012c00700be00762fb805c801f0abc00440078852001c00782c7058a0abc249859907e1003e2148449085200042f382af0b32003c29e8eab078e0112003c025000e1d8405e400d802210a2003c0cb03ba0304001800f096202942b485430e261c5c376801d021a0034056800700e2042c2fb8401010d01c603a874f00e102b6031806f08ee033200ec0c10006003c0658569014a0abc15285ad0bd611ec06280ad003a084c0a440c5896207742a187170dda031400380a10bee1d3404340c580c601bc23b84890189033636680c481970304001800f09620abc15382a3021a00342d680cb1d4e17ac2f4847b0ad2115c05040cb855e0a8c2d682a702362864073825e801f003c02540c59422111401c40c1855e158c0044085821a021205ec0010bd10216366800c80cb015426b806502ae021205dc5eb0892000201bc0f503ca00dc17440b986960b0205bc31f058102ce29782c081631134099400d82460032056c46f001902ae234800c8153172410b40a5806a019e2fb81bc80af09a41338056800f0b04214806708860014003811d0096153c00640a389a6201c26a86dd0b36151a033c067000b10a416084c90886001c138811d001a027400282f906c1019e21482c10096110c003811d001a0be41fe80670142165c04d8e330125019e1608443023a0be42148007001a012c1ab8066804f159401340938852001c00683fd006a01ac0498052814301b42fb806e8007000c15c40678006019a039c00300e5027e0018364813b000c0c3409b80061de204cc0030735025e0018536812b000c14e40918006081a047c00314b902360018cbe8117000c3df408980061e02043c003119d) (q (ReplayFast.packedGroup 3 0x24a006c00500ce17dc5088051011e10a40088ce70dba1a2c4d280628013166c25884b5000602742b084a904f500160048289001e01140024009808202940038009007e00340018e3300a6017c21485e300221a241fe81311d3d003604a805300fa001c02b823500be10a40088447009e171c00681991a7a1a04344867b0db61f9c07b804b05de075c0c0400d87fa158400686d301ee0bbc2728081095a167c025400d8ac219ec30487e71b6206ec256804b03ba043427281091b75002608e80a5000e010421485f71c66111c031805d001a001c2b08063088e00e42e3801107fa38cc02e805700120bbc00981991a7a) (ReplayFast.packedGroup 2 0x761001a00d400181fb001a00fc21480070002002a001c005001a01ac01f80350132000c0258429000e004422383fd010e002400c4003801a017c01f80050132003c001803d0d121b6c009400f800a003404c800f04fa1a2436d8005001a026401f8013809a10a2007c005001a00fc0cc808105de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24492 : (runProg 6 (evenMask 217) (s24492,get4 s24492 0) p24492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h92 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z588 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z592 76) 92) 108)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s24492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5327 u90 90) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R (R Z6780 u68 68) u80 80),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z7415 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨Z269,(R Z5638 u96 96),Z269,Z269⟩,⟨Z1358,(R Z6885 u74 74),Z1358,Z1358⟩,⟨Z2423,Z7809,Z2423,Z2423⟩,Z3563⟩,⟨⟨(R Z464 u12 12),(R Z6026 u68 68),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1746,Z7028,Z1746,Z1746⟩,Z2647,Z3780⟩,⟨⟨(R u1 Z823 1),Z6570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R (R Z7173 u75 75) u80 80),Z1931,Z1931⟩,(R u127 Z2869 127),(R (R Z4461 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5434 u91 91) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1126,(R Z6800 u68 68),Z1126,Z1126⟩,⟨(R u108 Z2173 108),(R Z7465 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3373⟩,⟨⟨(R u7 Z309 7),(R Z5698 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1487,(R Z6904 u75 75),Z1487,Z1487⟩,(R u64 Z2462 64),Z3611⟩,⟨⟨Z632,(R Z6138 u74 74),Z632,Z632⟩,⟨Z1779,(R Z7061 u74 74),Z1779,Z1779⟩,Z2667,Z3825⟩,⟨⟨(R Z887 u20 20),Z6710,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1969,(R Z7210 u75 75),Z1969,Z1969⟩,(R u121 Z2949 121),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5519 u96 96) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R Z6824 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2241 u75 75),Z7559,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R Z5781 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1574,(R Z6933 u80 80),Z1574,Z1574⟩,(R u121 Z2542 121),Z3666⟩,⟨⟨Z686,(R Z6342 u80 80),Z686,Z686⟩,⟨Z1828,(R Z7092 u74 74),Z1828,Z1828⟩,(R (R Z2740 u54 54) u61 61),Z3864⟩,⟨⟨(R u84 Z947 84),(R (R Z6732 u68 68) u74 74),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2007 71),(R Z7272 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5606 u96 96) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1220 84),(R Z6858 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2342 u125 125),Z7680,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3495⟩,⟨⟨(R u71 Z364 71),(R (R Z5869 u120 120) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),Z6968,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2608,Z3718⟩,⟨⟨(R u7 Z725 7),Z6430,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z7143 u74 74),Z1897,Z1897⟩,(R u126 Z2815 126),Z4094⟩,⟨⟨Z1044,(R (R Z6751 u68 68) u75 75),Z1044,Z1044⟩,⟨Z2049,Z7370,Z2049,Z2049⟩,(R u127 Z3255 127),(R (R Z5220 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5349 u90 90) u96 96) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R (R Z6785 u68 68) u80 80),Z1104,Z1104⟩,⟨(R u121 Z2121 121),(R Z7425 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3327⟩,⟨⟨Z289,(R (R Z5645 u96 96) u124 124),Z289,Z289⟩,⟨Z1447,(R Z6889 u74 74),Z1447,Z1447⟩,⟨(R Z2427 u63 63),Z7830,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3569⟩,⟨⟨(R Z518 u12 12),Z6050,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1759 u100 100),Z7036,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2655,Z3787⟩,⟨⟨(R u65 Z845 65),Z6610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7185 u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2888,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5440 u91 91) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z6809 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R Z7471 u80 80),Z2204,Z2204⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R (R Z5703 u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1498 u125 125),(R Z6910 u75 75),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u108 Z2491 108),Z3633⟩,⟨⟨Z644,(R Z6178 u75 75),Z644,Z644⟩,⟨Z1791,(R (R Z7068 u74 74) u80 80),Z1791,Z1791⟩,Z2672,Z3833⟩,⟨⟨(R u84 Z902 84),(R (R Z6716 u68 68) u80 80),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1976,(R Z7227 u75 75),Z1976,Z1976⟩,(R u121 Z2955 121),Z4658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5557 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z6832 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7609,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3443⟩,⟨⟨Z334,(R Z5794 u124 124),Z334,Z334⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6941 u80 80),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2560,Z3674⟩,⟨⟨(R Z702 u80 80),Z6366,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1837,(R Z7102 u74 74),Z1837,Z1837⟩,Z2748,Z3881⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z6737 u68 68) u74 74),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2016 71),(R Z7278 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5615 u96 96) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z6864 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z7713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R (R Z5970 u68 68) u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),Z6984,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3737⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z6450,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1902,(R Z7150 u74 74),Z1902,Z1902⟩,Z2825,Z4218⟩,⟨⟨Z1053,(R (R Z6757 u68 68) u75 75),Z1053,Z1053⟩,⟨Z2055,Z7381,Z2055,Z2055⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z5244 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5380 u90 90) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,(R (R Z6790 u68 68) u80 80),Z1110,Z1110⟩,⟨Z2131,(R Z7437 u80 80),Z2131,Z2131⟩,Z3339⟩,⟨⟨Z294,(R (R Z5661 u100 100) u124 124),Z294,Z294⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6894 u74 74),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2433 127),Z7852,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3579⟩,⟨⟨Z615,Z6074,Z615,Z615⟩,⟨Z1763,(R (R Z7042 u74 74) u75 75),Z1763,Z1763⟩,Z2659,Z3803⟩,⟨⟨(R u65 Z853 65),Z6634,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,(R (R Z7194 u75 75) u80 80),Z1954,Z1954⟩,(R Z2901 u54 54),Z4514⟩⟩,⟨⟨⟨Z35,(R (R Z5462 u91 91) u124 124),Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z6813 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R Z7488 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R Z5741 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),(R Z6915 u75 75),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2512 57),Z3647⟩,⟨⟨Z650,Z6262,Z650,Z650⟩,⟨(R Z1815 u100 100),(R (R Z7077 u74 74) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2680,Z3840⟩,⟨⟨(R Z915 u90 90),(R Z6720 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z7241 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5593 u96 96) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z6838 u68 68),Z1182,Z1182⟩,⟨Z2310,Z7616,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u7 Z338 7),(R (R Z5835 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1659,Z6946,Z1659,Z1659⟩,(R (R Z2582 u54 54) u58 58),Z3696⟩,⟨⟨(R u7 Z710 7),Z6382,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R Z7113 u74 74),Z1871,Z1871⟩,(R Z2766 u125 125),Z3939⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z6742 u68 68) u74 74),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u71 Z2022 71),(R Z7299 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3204 126),Z5013⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5623 u96 96) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R Z6869 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2386 126),Z7769,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5986 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1713,Z6989,Z1713,Z1713⟩,Z2626,Z3752⟩,⟨⟨Z782,Z6486,Z782,Z782⟩,⟨Z1914,(R Z7156 u74 74),Z1914,Z1914⟩,(R Z2847 u63 63),(R Z4274 u90 90)⟩,⟨⟨Z1070,(R (R Z6762 u68 68) u75 75),Z1070,Z1070⟩,⟨(R Z2078 u100 100),(R Z7400 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5406 u90 90) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z6794 u68 68),Z1119,Z1119⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7456 u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3355⟩,⟨⟨Z298,(R Z5693 u100 100),Z298,Z298⟩,⟨Z1476,(R Z6899 u74 74),Z1476,Z1476⟩,(R u127 Z2441 127),Z3594⟩,⟨⟨Z625,(R (R Z6102 u74 74) u75 75),Z625,Z625⟩,⟨Z1768,(R (R Z7051 u74 74) u75 75),Z1768,Z1768⟩,Z2663,Z3818⟩,⟨⟨Z864,Z6666,Z864,Z864⟩,⟨Z1963,(R (R Z7200 u75 75) u80 80),Z1963,Z1963⟩,(R u57 Z2945 57),Z4566⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5497 u91 91) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R Z6818 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2221 108),Z7534,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3418⟩,⟨⟨(R u71 Z326 71),(R Z5765 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1555,Z6925,Z1555,Z1555⟩,(R u57 Z2524 57),Z3656⟩,⟨⟨Z654,(R Z6298 u80 80),Z654,Z654⟩,⟨Z1821,(R Z7083 u74 74),Z1821,Z1821⟩,(R u84 Z2696 84),Z3859⟩,⟨⟨(R Z938 u20 20),(R Z6726 u68 68),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7265 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5599 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1203 u20 20),(R Z6851 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7630,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u7 Z342 7),(R Z5857 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1674 1),Z6963,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2589,Z3712⟩,⟨⟨(R u7 Z719 7),Z6406,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1883,(R Z7123 u74 74),Z1883,Z1883⟩,(R Z2771 u125 125),(R Z3967 u124 124)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R (R Z6747 u68 68) u74 74),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2036,Z7325,Z2036,Z2036⟩,(R u126 Z3208 126),(R Z5027 u124 124)⟩⟩,⟨⟨⟨Z263,(R (R Z5629 u96 96) u120 120),Z263,Z263⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6877 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z7789,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨Z458,(R Z6006 u68 68),Z458,Z458⟩,⟨Z1726,Z7014,Z1726,Z1726⟩,Z2642,Z3757⟩,⟨⟨(R u1 Z814 1),Z6514,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,(R Z7164 u74 74),Z1923,Z1923⟩,(R u127 Z2862 127),(R (R Z4358 u91 91) u120 120)⟩,⟨⟨Z1075,(R Z6772 u68 68),Z1075,Z1075⟩,⟨Z2083,(R Z7406 u80 80),Z2083,Z2083⟩,(R u64 (R u62 Z3280 62) 64),(R Z5301 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5342 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z6781 u68 68) u80 80),Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z7416 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3322⟩,⟨⟨Z270,(R (R Z5640 u96 96) u120 120),Z270,Z270⟩,⟨Z1361,(R (R Z6886 u74 74) u80 80),Z1361,Z1361⟩,⟨(R Z2424 u63 63),Z7810,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3564⟩,⟨⟨Z512,(R Z6030 u74 74),Z512,Z512⟩,⟨Z1755,Z7029,Z1755,Z1755⟩,Z2649,Z3782⟩,⟨⟨(R u1 Z827 1),Z6594,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,(R Z7180 u75 75),Z1937,Z1937⟩,(R Z2874 u120 120),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5437 u91 91) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,(R Z6801 u68 68),Z1127,Z1127⟩,⟨(R Z2187 u74 74),(R Z7466 u80 80),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3375⟩,⟨⟨(R u7 Z314 7),(R (R Z5699 u100 100) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1495 u125 125),(R Z6905 u75 75),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2463,Z3613⟩,⟨⟨Z635,(R Z6142 u74 74),Z635,Z635⟩,⟨Z1787,(R Z7063 u74 74),Z1787,Z1787⟩,Z2668,Z3827⟩,⟨⟨(R u84 Z891 84),(R (R Z6713 u68 68) u74 74),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1971,(R Z7219 u75 75),Z1971,Z1971⟩,(R u121 Z2951 121),Z4622⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5522 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z6827 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2269 108),Z7583,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R Z5784 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1577 u63 63),(R Z6935 u80 80),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 Z2544 121),Z3670⟩,⟨⟨(R (R Z699 u74 74) u80 80),Z6350,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨Z1830,(R Z7096 u74 74),Z1830,Z1830⟩,(R (R Z2741 u54 54) u61 61),Z3866⟩,⟨⟨(R u84 Z950 84),(R (R (R Z6733 u68 68) u74 74) u80 80),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2010 71),(R Z7273 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57),(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5611 u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6860 u68 68),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2344 u125 125),Z7698,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨(R u71 Z370 71),(R Z5954 u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1695 65),Z6969,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2610,Z3722⟩,⟨⟨(R u71 Z745 71),Z6438,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R Z7145 u74 74),Z1898,Z1898⟩,(R u126 Z2816 126),(R Z4110 u120 120)⟩,⟨⟨Z1046,(R (R Z6752 u68 68) u75 75),Z1046,Z1046⟩,⟨Z2052,Z7372,Z2052,Z2052⟩,(R u127 Z3256 127),(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R (R Z6786 u68 68) u80 80),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z7427 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨Z290,(R (R Z5647 u96 96) u120 120),Z290,Z290⟩,⟨Z1461,(R Z6890 u74 74),Z1461,Z1461⟩,⟨Z2428,Z7831,Z2428,Z2428⟩,Z3570⟩,⟨⟨Z519,Z6054,Z519,Z519⟩,⟨(R Z1760 u100 100),(R (R (R Z7038 u74 74) u75 75) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2656,Z3795⟩,⟨⟨(R u65 Z847 65),Z6618,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R (R Z7189 u75 75) u80 80),Z1951,Z1951⟩,(R u64 Z2895 64),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z6810 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,(R Z7472 u80 80),Z2206,Z2206⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1499 u125 125),(R Z6911 u75 75),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2504 u80 80) u128 128),Z3642⟩,⟨⟨Z646,(R Z6190 u75 75),Z646,Z646⟩,⟨Z1803,(R (R Z7069 u74 74) u80 80),Z1803,Z1803⟩,Z2674,Z3835⟩,⟨⟨(R u84 Z903 84),(R Z6717 u68 68),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,(R Z7231 u75 75),Z1977,Z1977⟩,(R u121 Z2956 121),(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5584 u120 120) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z6833 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7610,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3445⟩,⟨⟨(R u7 Z335 7),(R Z5805 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1614,(R Z6943 u80 80),Z1614,Z1614⟩,Z2563,Z3675⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z6370,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨(R Z1839 u44 44),(R Z7105 u74 74),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2757,(R Z3923 u96 96)⟩,⟨⟨(R u84 Z1000 84),(R (R Z6739 u68 68) u74 74),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2018 71),(R Z7285 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5617 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R Z6866 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2380 126),Z7716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5974 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z6985,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2619,Z3738⟩,⟨⟨Z761,Z6462,Z761,Z761⟩,⟨Z1903,(R Z7152 u74 74),Z1903,Z1903⟩,Z2826,Z4226⟩,⟨⟨Z1056,(R (R Z6758 u68 68) u75 75),Z1056,Z1056⟩,⟨Z2058,Z7390,Z2058,Z2058⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5245 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5382 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R (R Z6791 u68 68) u80 80),Z1112,Z1112⟩,⟨Z2136,(R Z7439 u80 80),Z2136,Z2136⟩,Z3351⟩,⟨⟨Z295,(R (R Z5669 u100 100) u120 120),Z295,Z295⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6895 u74 74),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2435 127),Z3589⟩,⟨⟨Z618,Z6082,Z618,Z618⟩,⟨(R Z1764 u100 100),(R (R Z7045 u74 74) u75 75),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2660,Z3805⟩,⟨⟨(R u65 Z854 65),Z6642,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,(R (R Z7195 u75 75) u80 80),Z1955,Z1955⟩,(R u57 Z2939 57),Z4526⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5471 u91 91) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z6815 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2216 108),Z7504,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3412⟩,⟨⟨(R u71 Z322 71),(R (R Z5750 u120 120) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6918,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u57 Z2516 57),Z3649⟩,⟨⟨Z651,Z6266,Z651,Z651⟩,⟨(R Z1816 u100 100),(R (R Z7079 u74 74) u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2683,Z3841⟩,⟨⟨Z917,(R Z6723 u68 68),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z7243 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5595 u96 96) u100 100) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1186,(R Z6848 u68 68),Z1186,Z1186⟩,⟨(R (R Z2316 u46 46) u61 61),Z7618,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u7 Z339 7),(R (R Z5850 u120 120) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1663 1),Z6950,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2584 u58 58),Z3707⟩,⟨⟨(R u7 Z713 7),Z6390,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1873,(R Z7120 u74 74),Z1873,Z1873⟩,(R Z2767 u125 125),Z3947⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z6743 u68 68) u74 74),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2023 71),(R Z7300 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5626 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),(R Z6872 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),Z7774,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z5994 u68 68),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1714,Z7002,Z1714,Z1714⟩,Z2632,Z3753⟩,⟨⟨(R Z783 u12 12),Z6498,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1919,(R Z7158 u74 74),Z1919,Z1919⟩,Z2848,(R Z4278 u90 90)⟩,⟨⟨Z1072,(R (R Z6764 u68 68) u80 80),Z1072,Z1072⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7402 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u64 (R u62 Z3277 62) 64),(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z6795 u68 68),Z1123,Z1123⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7459 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R Z5694 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1481,(R Z6900 u74 74),Z1481,Z1481⟩,(R u127 Z2443 127),Z3595⟩,⟨⟨Z628,(R Z6118 u74 74),Z628,Z628⟩,⟨Z1770,(R Z7054 u74 74),Z1770,Z1770⟩,Z2664,Z3821⟩,⟨⟨Z869,Z6682,Z869,Z869⟩,⟨Z1965,(R Z7203 u75 75),Z1965,Z1965⟩,(R u57 Z2946 57),Z4570⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5501 u91 91) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R Z6821 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2223 108),Z7541,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3422⟩,⟨⟨(R u71 Z327 71),(R Z5766 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1556,Z6926,Z1556,Z1556⟩,(R u121 Z2535 121),Z3661⟩,⟨⟨Z657,(R Z6306 u80 80),Z657,Z657⟩,⟨Z1822,(R Z7084 u74 74),Z1822,Z1822⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z3861⟩,⟨⟨(R Z940 u20 20),(R Z6728 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),(R Z7267 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5602 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1205 u20 20),(R Z6854 u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2330,Z7631,Z2330,Z2330⟩,Z3475⟩,⟨⟨(R u7 Z343 7),(R Z5858 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1675 1),Z6964,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2598,Z3713⟩,⟨⟨(R u7 Z720 7),Z6414,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z7126 u74 74),Z1893,Z1893⟩,(R u126 Z2803 126),Z4078⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z6748 u68 68) u75 75),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z2041,Z7327,Z2041,Z2041⟩,(R u126 Z3209 126),(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z266,(R (R Z5630 u96 96) u124 124),Z266,Z266⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6881 u68 68),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2401,Z7797,Z2401,Z2401⟩,Z3546⟩,⟨⟨Z459,(R Z6010 u68 68),Z459,Z459⟩,⟨Z1729,Z7016,Z1729,Z1729⟩,Z2644,Z3763⟩,⟨⟨(R u1 Z817 1),Z6522,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z7165 u74 74),Z1924,Z1924⟩,(R u127 Z2865 127),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z1076,(R Z6773 u68 68),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z7409 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R Z5305 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5344 u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6782 u68 68) u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z7418 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3325⟩,⟨⟨Z287,(R (R Z5641 u96 96) u124 124),Z287,Z287⟩,⟨(R Z1363 u28 28),(R Z6887 u74 74),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),Z7815,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3566⟩,⟨⟨(R Z514 u12 12),(R Z6042 u80 80),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1757,Z7030,Z1757,Z1757⟩,Z2651,Z3783⟩,⟨⟨(R u65 Z840 65),Z6602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7181 u75 75),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2884,(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5438 u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z6806 u68 68),Z1128,Z1128⟩,⟨Z2189,(R Z7468 u80 80),Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u7 Z315 7),(R (R Z5700 u100 100) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1496 u125 125),(R Z6906 u75 75),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u108 Z2481 108),Z3620⟩,⟨⟨Z638,(R Z6150 u74 74),Z638,Z638⟩,⟨Z1788,(R Z7065 u74 74),Z1788,Z1788⟩,Z2669,Z3829⟩,⟨⟨(R u84 Z894 84),(R (R Z6714 u68 68) u75 75),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1974,(R Z7220 u75 75),Z1974,Z1974⟩,(R u121 Z2952 121),Z4650⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5530 u100 100) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R Z6830 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7605,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R (R Z5786 u120 120) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u127 Z1594 127),(R Z6938 u80 80),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2550 121),Z3671⟩,⟨⟨(R (R Z700 u74 74) u80 80),Z6354,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨Z1831,(R Z7099 u74 74),Z1831,Z1831⟩,(R (R Z2743 u54 54) u61 61),Z3868⟩,⟨⟨(R Z969 u91 91),(R (R Z6734 u68 68) u74 74),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2012 71),(R Z7275 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57),(R (R Z4964 u91 91) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5613 u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1235,(R Z6861 u68 68),Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z7707,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5958 u68 68) u74 74),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u65 Z1698 65),Z6975,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2611,Z3733⟩,⟨⟨(R u71 Z746 71),Z6442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z7147 u74 74),Z1899,Z1899⟩,(R u126 Z2818 126),(R Z4114 u124 124)⟩,⟨⟨Z1049,(R (R Z6753 u68 68) u75 75),Z1049,Z1049⟩,⟨Z2053,Z7377,Z2053,Z2053⟩,(R u127 Z3257 127),(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,(R (R Z6787 u68 68) u80 80),Z1107,Z1107⟩,⟨(R u121 Z2126 121),(R Z7432 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨Z291,(R (R Z5648 u96 96) u124 124),Z291,Z291⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6892 u74 74),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,Z7832,Z2429,Z2429⟩,Z3572⟩,⟨⟨Z599,Z6058,Z599,Z599⟩,⟨(R Z1761 u100 100),(R (R Z7039 u74 74) u75 75),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2657,Z3799⟩,⟨⟨(R u65 Z849 65),Z6622,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,(R (R Z7191 u75 75) u80 80),Z1952,Z1952⟩,Z2897,(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5444 u91 91) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R Z6811 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R Z7474 u80 80),Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u71 Z319 71),(R Z5715 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1535 126),(R Z6912 u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2507,Z3644⟩,⟨⟨Z647,(R Z6202 u75 75),Z647,Z647⟩,⟨(R Z1813 u100 100),(R (R Z7074 u74 74) u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2677,Z3837⟩,⟨⟨(R u84 Z906 84),(R Z6718 u68 68),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1981 7),(R Z7233 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z5588 u96 96) u100 100),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u71 Z1174 71),(R Z6834 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z7613,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R Z5809 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u64 Z1616 64),(R Z6944 u80 80),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2576,Z3689⟩,⟨⟨Z705,Z6374,Z705,Z705⟩,⟨(R Z1843 u44 44),(R Z7107 u74 74),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2761,Z3931⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z6740 u68 68) u74 74),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2019 71),(R Z7293 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5620 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6867 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),Z7718,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),(R Z5978 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z6986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2620,Z3739⟩,⟨⟨(R Z779 u12 12),Z6466,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1905,(R Z7153 u74 74),Z1905,Z1905⟩,Z2828,Z4230⟩,⟨⟨Z1058,(R (R Z6759 u68 68) u75 75),Z1058,Z1058⟩,⟨Z2071,(R Z7398 u80 80),Z2071,Z2071⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z5256 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5388 u90 90) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z6792 u68 68) u80 80),Z1114,Z1114⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7442 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352⟩,⟨⟨Z296,(R (R Z5670 u100 100) u124 124),Z296,Z296⟩,⟨Z1474,(R Z6896 u74 74),Z1474,Z1474⟩,(R u127 Z2437 127),Z3591⟩,⟨⟨Z620,Z6090,Z620,Z620⟩,⟨Z1765,(R (R Z7046 u74 74) u75 75),Z1765,Z1765⟩,Z2661,Z3806⟩,⟨⟨(R u65 Z856 65),Z6646,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z7197 u75 75) u80 80),Z1957,Z1957⟩,(R u57 Z2940 57),Z4530⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5479 u91 91) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R Z6816 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2217 108),Z7513,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3413⟩,⟨⟨(R u71 Z324 71),(R Z5758 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z6919,Z1553,Z1553⟩,(R u57 Z2518 57),Z3651⟩,⟨⟨Z652,Z6286,Z652,Z652⟩,⟨Z1817,(R (R Z7080 u74 74) u80 80),Z1817,Z1817⟩,(R Z2689 u20 20),Z3854⟩,⟨⟨Z928,(R Z6724 u68 68),Z928,Z928⟩,⟨(R u7 Z1990 7),(R Z7246 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u125 125),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,(R Z6849 u68 68),Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),Z7624,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u7 Z340 7),(R Z5854 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),Z6952,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2585 u54 54) u58 58),Z3708⟩,⟨⟨(R u7 Z714 7),Z6394,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1876,(R Z7121 u74 74),Z1876,Z1876⟩,(R Z2769 u125 125),Z3955⟩,⟨⟨(R u84 Z1009 84),(R (R Z6745 u68 68) u74 74),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2024,(R Z7305 u80 80),Z2024,Z2024⟩,(R u126 Z3206 126),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5627 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6875 u68 68),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2390 126),Z7777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨Z450,(R Z5998 u68 68),Z450,Z450⟩,⟨Z1723,Z7004,Z1723,Z1723⟩,Z2634,Z3754⟩,⟨⟨(R Z784 u12 12),Z6502,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1920,(R Z7160 u74 74),Z1920,Z1920⟩,(R Z2849 u63 63),(R Z4294 u90 90)⟩,⟨⟨Z1073,(R Z6766 u68 68),Z1073,Z1073⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7403 u80 80),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5289 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5429 u91 91) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R Z6797 u68 68),Z1124,Z1124⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7461 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R u7 Z305 7),(R (R Z5695 u100 100) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1484,(R (R Z6902 u75 75) u80 80),Z1484,Z1484⟩,Z2449,Z3596⟩,⟨⟨Z629,(R Z6126 u74 74),Z629,Z629⟩,⟨Z1771,(R Z7055 u74 74),Z1771,Z1771⟩,Z2665,Z3823⟩,⟨⟨Z881,Z6686,Z881,Z881⟩,⟨Z1966,(R Z7204 u75 75),Z1966,Z1966⟩,(R u57 Z2947 57),Z4594⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z6822 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z7547,Z2226,Z2226⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R Z5777 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1559,Z6931,Z1559,Z1559⟩,(R u121 Z2538 121),Z3663⟩,⟨⟨Z663,(R Z6318 u80 80),Z663,Z663⟩,⟨Z1824,(R Z7088 u74 74),Z1824,Z1824⟩,Z2719,Z3862⟩,⟨⟨(R Z942 u20 20),(R Z6729 u68 68),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7269 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57),(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5603 u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1207 u20 20),(R Z6856 u68 68),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2336,Z7636,Z2336,Z2336⟩,Z3488⟩,⟨⟨(R u7 Z344 7),(R (R Z5860 u120 120) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1680,Z6965,Z1680,Z1680⟩,Z2602,Z3715⟩,⟨⟨(R u7 Z722 7),Z6418,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z7138 u74 74),Z1894,Z1894⟩,(R u126 Z2806 126),Z4082⟩,⟨⟨Z1023,(R (R (R Z6749 u68 68) u75 75) u80 80),Z1023,Z1023⟩,⟨Z2042,Z7336,Z2042,Z2042⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z5054 u120 120) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5635 u96 96) u120 120),Z267,Z267⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6883 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2412,Z7801,Z2412,Z2412⟩,Z3547⟩,⟨⟨(R Z461 u12 12),(R Z6018 u68 68),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1736,Z7017,Z1736,Z1736⟩,Z2645,Z3775⟩,⟨⟨(R u1 Z819 1),Z6526,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1925,(R Z7166 u74 74),Z1925,Z1925⟩,(R u127 Z2866 127),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨Z1077,(R Z6774 u68 68),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z7411 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R Z5308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5348 u90 90) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z6784 u68 68) u80 80),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z7421 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨Z288,(R (R Z5644 u96 96) u120 120),Z288,Z288⟩,⟨(R Z1364 u28 28),(R Z6888 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u63 63),Z7817,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3568⟩,⟨⟨(R Z515 u12 12),Z6046,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1758,Z7034,Z1758,Z1758⟩,Z2652,Z3786⟩,⟨⟨(R u65 Z843 65),Z6606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7183 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2885,(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5439 u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z6807 u68 68),Z1129,Z1129⟩,⟨Z2200,(R Z7469 u80 80),Z2200,Z2200⟩,Z3382⟩,⟨⟨(R u7 Z316 7),(R (R Z5702 u100 100) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1497 u125 125),(R Z6909 u75 75),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u108 Z2485 108),Z3627⟩,⟨⟨Z641,(R Z6162 u74 74),Z641,Z641⟩,⟨Z1790,(R Z7066 u74 74),Z1790,Z1790⟩,Z2671,Z3830⟩,⟨⟨Z897,(R Z6715 u68 68),Z897,Z897⟩,⟨Z1975,(R Z7222 u75 75),Z1975,Z1975⟩,(R u121 Z2953 121),Z4654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5549 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z6831 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7607,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3441⟩,⟨⟨(R u71 Z333 71),(R Z5793 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u127 Z1595 127),(R Z6939 u80 80),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2551 121),Z3672⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z6358,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨Z1834,(R Z7100 u74 74),Z1834,Z1834⟩,(R (R Z2744 u54 54) u61 61),Z3875⟩,⟨⟨(R u84 Z997 84),(R (R Z6735 u68 68) u74 74),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),(R Z7276 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57),(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5614 u96 96) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6863 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),Z7709,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z387,(R (R Z5962 u68 68) u75 75),Z387,Z387⟩,⟨(R u65 Z1700 65),Z6983,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2612,Z3735⟩,⟨⟨(R u71 Z751 71),Z6446,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,(R Z7149 u74 74),Z1900,Z1900⟩,(R Z2821 u120 120),Z4214⟩,⟨⟨Z1051,(R (R Z6756 u68 68) u75 75),Z1051,Z1051⟩,⟨Z2054,Z7378,Z2054,Z2054⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5379 u90 90) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R (R Z6788 u68 68) u80 80),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z7436 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨Z293,(R (R (R Z5650 u96 96) u120 120) u124 124),Z293,Z293⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6893 u74 74),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),Z7835,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3578⟩,⟨⟨Z609,Z6070,Z609,Z609⟩,⟨(R Z1762 u100 100),(R (R Z7040 u74 74) u75 75),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2658,Z3801⟩,⟨⟨(R u65 Z851 65),Z6626,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1953,(R (R Z7193 u75 75) u80 80),Z1953,Z1953⟩,(R u64 Z2898 64),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z6812 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R Z7481 u80 80),Z2209,Z2209⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R Z5723 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1536 126),(R Z6914 u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨Z649,(R Z6226 u75 75),Z649,Z649⟩,⟨(R Z1814 u100 100),(R (R Z7075 u74 74) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2678,Z3839⟩,⟨⟨Z909,(R Z6719 u68 68),Z909,Z909⟩,⟨(R u7 Z1984 7),(R Z7240 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R Z4682 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5589 u96 96) u100 100),Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z6837 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,Z7615,Z2306,Z2306⟩,Z3449⟩,⟨⟨(R u7 Z337 7),(R (R Z5814 u120 120) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u64 Z1626 64),(R Z6945 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R (R Z2581 u54 54) u58 58),Z3691⟩,⟨⟨(R u7 Z707 7),Z6378,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u44 44),(R Z7111 u74 74),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2764,Z3935⟩,⟨⟨(R u84 Z1003 84),(R (R Z6741 u68 68) u74 74),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2021 71),(R Z7294 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3095 u28 28) u44 44) u58 58),Z5012⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5622 u96 96) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1250 57),(R Z6868 u68 68),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2384 126),Z7725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R Z5982 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z6987,Z1712,Z1712⟩,Z2623,Z3750⟩,⟨⟨(R Z780 u12 12),Z6474,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1911,(R Z7155 u74 74),Z1911,Z1911⟩,(R Z2846 u63 63),(R Z4246 u124 124)⟩,⟨⟨Z1067,(R (R Z6761 u68 68) u75 75),Z1067,Z1067⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7399 u80 80),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5274 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5394 u90 90) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,(R Z6793 u68 68),Z1116,Z1116⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7454 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z297,(R (R Z5677 u100 100) u120 120),Z297,Z297⟩,⟨Z1475,(R Z6898 u74 74),Z1475,Z1475⟩,(R u127 Z2439 127),Z3593⟩,⟨⟨Z621,Z6094,Z621,Z621⟩,⟨Z1767,(R (R Z7048 u74 74) u75 75),Z1767,Z1767⟩,Z2662,Z3808⟩,⟨⟨Z859,Z6650,Z859,Z859⟩,⟨Z1962,(R (R Z7199 u75 75) u80 80),Z1962,Z1962⟩,(R u57 Z2941 57),Z4554⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5486 u91 91) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z6817 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2220 108),Z7517,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3415⟩,⟨⟨(R u71 Z325 71),(R Z5759 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,Z6924,Z1554,Z1554⟩,(R u57 Z2521 57),Z3653⟩,⟨⟨Z653,(R Z6294 u80 80),Z653,Z653⟩,⟨Z1819,(R Z7082 u74 74),Z1819,Z1819⟩,(R Z2691 u20 20),Z3858⟩,⟨⟨Z935,(R Z6725 u68 68),Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z7262 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5598 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1198,(R Z6850 u68 68),Z1198,Z1198⟩,⟨(R (R Z2319 u46 46) u61 61),Z7625,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u7 Z341 7),(R Z5855 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),Z6954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2586 u54 54) u58 58),Z3710⟩,⟨⟨(R u7 Z716 7),Z6398,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z7122 u74 74),Z1879,Z1879⟩,(R Z2770 u125 125),(R Z3963 u120 120)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z6746 u68 68) u74 74),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2030,Z7313,Z2030,Z2030⟩,(R u126 Z3207 126),Z5021⟩⟩,⟨⟨⟨Z247,(R Z5628 u96 96),Z247,Z247⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6876 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7780,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨Z457,(R Z6002 u68 68),Z457,Z457⟩,⟨Z1724,Z7009,Z1724,Z1724⟩,Z2640,Z3756⟩,⟨⟨Z811,Z6506,Z811,Z811⟩,⟨Z1921,(R Z7161 u74 74),Z1921,Z1921⟩,(R Z2850 u63 63),(R Z4350 u91 91)⟩,⟨⟨Z1074,(R Z6771 u68 68),Z1074,Z1074⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7404 u80 80),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5290 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5432 u91 91) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z6799 u68 68),Z1125,Z1125⟩,⟨(R u108 Z2164 108),(R Z7463 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R (R Z5696 u100 100) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1485,(R Z6903 u75 75),Z1485,Z1485⟩,Z2454,Z3606⟩,⟨⟨Z631,(R Z6134 u74 74),Z631,Z631⟩,⟨Z1773,(R Z7060 u74 74),Z1773,Z1773⟩,Z2666,Z3824⟩,⟨⟨Z882,Z6702,Z882,Z882⟩,⟨Z1968,(R Z7208 u75 75),Z1968,Z1968⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4602⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5518 u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R Z6823 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2232,Z7550,Z2232,Z2232⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R Z5780 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1564,(R Z6932 u80 80),Z1564,Z1564⟩,(R u121 Z2541 121),Z3665⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6322 u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,(R Z7090 u74 74),Z1825,Z1825⟩,Z2735,Z3863⟩,⟨⟨Z943,(R (R (R Z6731 u68 68) u74 74) u75 75),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z7270 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5605 u96 96) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1209 84),(R Z6857 u68 68),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2339,Z7668,Z2339,Z2339⟩,Z3489⟩,⟨⟨(R u71 Z363 71),(R (R Z5866 u120 120) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),Z6966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2607,Z3716⟩,⟨⟨(R u7 Z723 7),Z6422,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,(R Z7140 u74 74),Z1895,Z1895⟩,(R u126 Z2807 126),Z4086⟩,⟨⟨Z1032,(R (R Z6750 u68 68) u75 75),Z1032,Z1032⟩,⟨Z2047,Z7346,Z2047,Z2047⟩,(R u127 Z3254 127),(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5636 u96 96) u124 124),Z268,Z268⟩,⟨Z1355,(R (R Z6884 u74 74) u75 75),Z1355,Z1355⟩,⟨Z2414,Z7803,Z2414,Z2414⟩,Z3550⟩,⟨⟨(R Z462 u12 12),(R Z6022 u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1744,Z7020,Z1744,Z1744⟩,Z2646,Z3776⟩,⟨⟨(R u1 Z821 1),Z6530,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1928,(R Z7170 u74 74),Z1928,Z1928⟩,(R u127 Z2868 127),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨Z1079,(R (R Z6779 u68 68) u80 80),Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R Z7412 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3319,(R (R Z5310 u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24492 ok24492)
