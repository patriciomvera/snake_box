import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s36325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 8191093040436098662420) (lf 57349)) (node (lf 11208532131) (lf 1008923973604081750) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 8634031088580233429044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10268778629) (lf 3359083) (lf 8191246163922941165590) (lf 10268778629)) (node (lf 8633913990596238000266) (lf 1116987275789402156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849485) (lf 1116992771602710582) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444022773874507946) (lf 8559964864919107715080) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5436088337) (lf 126454038847590) (lf 7453250307880231714852) (lf 5436088337)) (node (lf 101716973740181) (lf 128653062029418) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 954875279644983372) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 8191264170624869285896) (lf 7986798679) (lf 7986798679))) (node (node (lf 828746454143238280) (lf 100064618856502) (lf 7453376419664914595896) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 7896026213243641315372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 1026943868799320160) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335429) (lf 3342663) (lf 8560117993903508357140) (lf 1335429)) (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 134703328395332) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 6789140494130157486106) (lf 81000833945388945089052676)) (node (lf 1062952877763674276) (lf 981884784526180406) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 738665108900970504) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403111059) (lf 1008892084880637963) (lf 8191246171619522560036) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1035940072937799756) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933496) (lf 7305577262904345001996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 102263910547514) (lf 8781560015069509140550) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 8486421102795223040044) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708973726) (lf 1103458883646619656) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3440925) (lf 8191183108030599725068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 693636808134836246) (lf 4630585349)) (node (lf 12282355879) (lf 1053968765970890854) (lf 12282355879) (lf 12282355879)) (node (lf 12101532526851584983048) (lf 963870381587365942) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 7231754255613330292744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 3178881) (lf 8191183115727181119514) (lf 647185)) (node (lf 12819226795) (lf 125354526933064) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 1117004865827602504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 765686706665242632) (lf 974899) (lf 974899))) (node (node (lf 117108525703317) (lf 1008900883591462956) (lf 7453376409769309945894) (lf 117108525703317)) (node (lf 1515577) (lf 918820094346887196) (lf 1515577) (lf 1515577)) (node (lf 123159665344664) (lf 9150621005030519259220) (lf 123159665344664) (lf 123159665344664)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990878240020267148) (lf 136348770959432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1540280) (lf 1008900882987483180) (lf 1540280) (lf 1540280)) (node (lf 6913024067) (lf 1130484879725854732) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 8560199054298754662412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 747680006884605974) (lf 13221798021)) (node (lf 127554490237064) (lf 1008892088639291420) (lf 127554490237064) (lf 127554490237064)) (node (lf 8043708269824413548682) (lf 9150548930943806783542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7453151213295266594824) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 10201653320) (lf 882806686598234144) (lf 1302663)) (node (lf 12550840499) (lf 1008923974476496982) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1053965465221333064) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7231979435594699227144) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 1035926879402246196) (lf 8781650071668893925418) (lf 118207768879251)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 9150639020528540401750) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 891789696731185164) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 112159246762060) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 954862082686779444) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 1103492969312894996) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375413) (lf 7453178241490100633620) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 747678907372978196) (lf 548869)) (node (lf 11476983971) (lf 117656200593419) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 9150548929844295155764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 65427854647335) (lf 134703328297008) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 3506539) (lf 1044917583902015510) (lf 106507)) (node (lf 26941055131661) (lf 918833290231250996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 102263037689914) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726061) (lf 6789095448238279049224) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 136349643374599) (lf 8781415881189735350308) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8412490002516081475612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 963882478899740748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130775) (lf 1071931485487497224) (lf 16712130775) (lf 16712130775))) (node (node (lf 85231410240267290920763402) (lf 954865381221548043) (lf 909828285167910968) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 9150422824656682041388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 9150639026026098540640) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 765688907835981836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7305793440084505690132) (lf 1597575)) (node (lf 15369412773) (lf 1117015860944044043) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575865442438) (lf 8634112153373526245428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 134703731048522) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 3408249) (lf 7453232287984164061210) (lf 112709673787525)) (node (lf 1433647) (lf 102264782520378) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1008908579568877626) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 7453223270889304653832) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 1116978477548142603) (lf 7010591501604692099110) (lf 14161240211)) (node (lf 105015642841255) (lf 9150404801462079504412) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 9150548947436481200212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 117653516124167) (lf 8560289160376162697290) (lf 18143888236557)) (node (lf 11732696719070564040734) (lf 8634031084182186917932) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1103472077786349576) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453340366678639755276) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 8191048005539336503318) (lf 2483200005)) (node (lf 12416508069) (lf 126452293746699) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 100064014434358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 8190984947447971807240) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 112159246352395) (lf 8191246166121964421146) (lf 385055)) (node (lf 16040583343) (lf 10201579592) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1117009263874179144) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 765686708812726280) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822122132367603810436) (lf 1116987274648551468) (lf 828755793683021866) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 954848891365916700) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1117009264277127252) (lf 1794139) (lf 1794139)) (node (lf 991329) (lf 7010456379322219577356) (lf 991329) (lf 991329))) (node (node (lf 1302559) (lf 954875280248963148) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 9150620983040286703660) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 134699570298892) (lf 15772459235) (lf 15772459235)) (node (lf 3260715) (lf 675621311187435540) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3514795) (lf 765694405394120726) (lf 319495)) (node (lf 58827831877675) (lf 1116978479696379932) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 981884782781349942) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 5682272789415183171592) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695903) (lf 112160387719244) (lf 891817184522125344) (lf 1695903)) (node (lf 12282388643) (lf 1026940572009267290) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1053967664244621384) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053))) (node (node (lf 118209782145171) (lf 1116991672963498036) (lf 891817184522125360) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 9150638988642703196188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 7305649320498383061004) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 963886877818667092) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1053941275965325364) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727093284) (lf 1103490770423824406) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506485) (lf 828743699054985236) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 765693305882492948) (lf 548875)) (node (lf 15235113123) (lf 1008926172627337306) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 8634058110177997701172) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777123) (lf 1103489673193881656) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3285391) (lf 84665616826394) (lf 1155211)) (node (lf 1351104630041640972) (lf 1026919681288339508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 9150539925943575281722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 693629114774667272) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 10201579531) (lf 7305739405685070168100) (lf 5570207763)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 8634085144969901506636) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 666609712812425228) (lf 16577650871) (lf 16577650871))) (node (node (lf 102814874558611) (lf 981886982677020730) (lf 8781650079365475319864) (lf 102814874558611)) (node (lf 12685107357) (lf 963864884029227052) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 1035953267077333092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 882782497342357516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3457357) (lf 8781532965983954173972) (lf 1335443)) (node (lf 30239724199971) (lf 123154631475296) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 1053941277307781172) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 5534653800828964536328) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3539321) (lf 7305676349792728727578) (lf 112711552966797)) (node (lf 7449485359) (lf 1026922979823222842) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 1035930177333149754) (lf 14966972615) (lf 14966972615)) (node (lf 16040960233) (lf 6789149491433807593480) (lf 16040960233) (lf 16040960233))) (node (node (lf 46732801122323) (lf 810742494416699403) (lf 828753596270444582) (lf 46732801122323)) (node (lf 135802505322647) (lf 918820090991411228) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950551) (lf 8412724220483030745172) (lf 16711950551) (lf 16711950551)) (node (lf 2007229) (lf 6124994649384040972300) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 123154362794056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 9150548925446248644652) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 1103483072902791176) (lf 6510223393) (lf 6510223393)) (node (lf 3326241) (lf 8191237151226128269324) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 6272631657866327261206) (lf 10000343173)) (node (lf 15637880999) (lf 128652189614186) (lf 15637880999) (lf 15637880999)) (node (lf 99740291233317385788735498) (lf 8486421108292781178934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 6051198663690790535176) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187979) (lf 85772107743243) (lf 909817289648668704) (lf 1187979)) (node (lf 167129056133136) (lf 112160387612748) (lf 167129056133136) (lf 167129056133136)) (node (lf 5839151171) (lf 1026938369496236104) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 909801896485978120) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 94567329153068) (lf 7305739408983605051434) (lf 7822230220957885309060)) (node (lf 16711622839) (lf 8265123215508996046876) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 8412724221582542372950) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 8191048000041778364428) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1026932874287022156) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1116987274044571692) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 134700106776596) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 6051225691885624573972) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3457381) (lf 7305739397988488773654) (lf 1368199)) (node (lf 102816082665643) (lf 94568201125932) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 6272568599774962565128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 117657945825366) (lf 108857020432416) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 1053965468308422752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 1117019159478976584) (lf 186922681532436) (lf 186922681532436)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 981884783653765174) (lf 999907975236206640) (lf 7896026205551489900678)) (node (lf 105016045559979) (lf 7527082324569524437036) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853205) (lf 9150621008329054142554) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8560027917512914272268) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455674384) (lf 1035944471588290644) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 97926681079912863791333380) (lf 8265060178308352278580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 134703730999328) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178809) (lf 909808493555613716) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 1044916484390125588) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 119855223881739) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 8486511179185817124916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1103490773108179006) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3359091) (lf 891797393312579610) (lf 1155085)) (node (lf 103915460059277) (lf 98966248079412) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 963872583295090746) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 891787497707929608) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 963856091224653852) (lf 882795692287361060) (lf 10134659219)) (node (lf 30239992635415) (lf 8412526031313100505116) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 8634103159368411021388) (lf 16577650887) (lf 16577650887)) (node (lf 8121032761) (lf 666609713886167052) (lf 8121032761) (lf 8121032761))) (node (node (lf 120409073868947) (lf 1053944576715079738) (lf 8560181070686570725444) (lf 120409073868947)) (node (lf 12685058221) (lf 94566456295468) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195679) (lf 9150639029324633423974) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 1044912086343614476) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8560181044298291658772) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1117018059967332363) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 8412553067204515938358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 6124949611188743929864) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 7231952423892539605018) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 112160387203144) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 981896874993221704) (lf 53331750395977) (lf 53331750395977)) (node (lf 1949928) (lf 7453232278088559411208) (lf 1949928) (lf 1949928))) (node (node (lf 10182981046450943836164) (lf 918828887084204043) (lf 8191210143922015158310) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239449) (lf 1008922873220038740) (lf 15101239449) (lf 15101239449)) (node (lf 1126034063100707004) (lf 7231799293808627335180) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 103914386186381) (lf 126453166161992) (lf 103914386186381) (lf 103914386186381)) (node (lf 12752224440) (lf 981879285223211052) (lf 12752224440) (lf 12752224440)) (node (lf 6913040483) (lf 1103492968507588616) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 891789697402585100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 738672807629848598) (lf 11074117765)) (node (lf 15637717129) (lf 819740904289386524) (lf 15637717129) (lf 15637717129)) (node (lf 120410282221763) (lf 8265096208204882935862) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 98966248185908) (lf 891806189405683744) (lf 1695889)) (node (lf 3959857203) (lf 1053958871238656084) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1008926169741606984) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7453313342881852227592) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 954862082686615563) (lf 891806190077001770) (lf 10256777044238822162438)) (node (lf 12416622745) (lf 8486511165991677591580) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350219) (lf 9150611998930776129622) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 765688905285763084) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1053954470104891403) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 8264979113515059462196) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 134700106907668) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 6789095454835348815892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 7305793441184017317910) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 1008900884732313644) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 9150620988537844842550) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234498250) (lf 7305586267904576503816) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 2214731785) (lf 123155503964256) (lf 7231871364596804927524) (lf 2214731785)) (node (lf 1387139475112869924) (lf 125354527146084) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832803989) (lf 136347898544200) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 8191246156226359771144) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 1035927979182309430) (lf 7305793459875714990136) (lf 12416393367)) (node (lf 105015911276715) (lf 8486313016404165951532) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 1117012562812010586) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7231871351402665394188) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 981902375571374166) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9150503893848021368884) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1103503965503078436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 6789140490831622602772) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 8560027921910960783380) (lf 90117)) (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 9150539922645040398388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365639) (lf 134701315129382) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268844169) (lf 3391851) (lf 8560181045397803286550) (lf 10268844169)) (node (lf 8633913991695749628042) (lf 94568201568300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 963872580610621498) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941739) (lf 693629111553441800) (lf 1941739) (lf 1941739))) (node (node (lf 5436219409) (lf 126454038577163) (lf 765702101975515172) (lf 5436219409)) (node (lf 99517816152213) (lf 136349643423864) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 8265105227498765598796) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 8560199052099731406856) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 100064887291958) (lf 891813886658396216) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8264961094718503436332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8634112177562782056544) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7231889365801174908940) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3490121) (lf 7231979442191768993812) (lf 1597573)) (node (lf 12148121765) (lf 1035951066443415563) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 8634103146174271488052) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 1103503967650562116) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 7305649328194964455450) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 1026920780799967286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 8486511182484352008250) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 6789140484234552836104) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013723795) (lf 1026906486276390940) (lf 999889283538616356) (lf 12013723795)) (node (lf 105015777091763) (lf 7822239228152575868956) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976533143) (lf 9150639015030982262860) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 7453151215494289850380) (lf 2056427) (lf 2056427))) (node (node (lf 8043618172539877081226) (lf 112155286896647) (lf 1044943972181082182) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 9150503889449974857772) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 1103463281693196296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473693) (lf 8560117989505461846028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 6125012669280108625942) (lf 1409392645)) (node (lf 15503581351) (lf 1117019159478976523) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 7305541231908302716936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253963) (lf 10201653259) (lf 7305793443383040573466) (lf 253963)) (node (lf 16040452267) (lf 126454038577224) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 112158642372680) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 7010528434717234380808) (lf 811091) (lf 811091))) (node (node (lf 117108257235077) (lf 1008900880973791243) (lf 891803991053746214) (lf 117108257235077)) (node (lf 66524279136309) (lf 8265096193911231774748) (lf 66524279136309) (lf 66524279136309)) (node (lf 136353804877976) (lf 1035944470984310868) (lf 136353804877976) (lf 136353804877976)) (node (lf 14093884494345342271550) (lf 6125012663782550487052) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 990895282651873428) (lf 9060728904) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 1103475376589717516) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 8781559983183671934988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3277151) (lf 765694403246637078) (lf 1105927)) (node (lf 127555698213000) (lf 1026906487148806172) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634004080183119200394) (lf 963870384271835190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 666607517010395144) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 10201686088) (lf 891813885987192864) (lf 1433735)) (node (lf 12148170915) (lf 1117010365533585494) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1117015860944044104) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 1053941275965161483) (lf 891813885987192880) (lf 100615985504407)) (node (lf 1531963) (lf 1026906485403975708) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1117010363788755030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 909804095509102604) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 112159515197516) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 963869282075738164) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603338648727339044) (lf 134700107169812) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391797) (lf 693635711844433940) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8560036929110215540756) (lf 548871)) (node (lf 12013854883) (lf 117657073336406) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 963869284760207412) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 134703462531120) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 3539307) (lf 738675003700281370) (lf 221195)) (node (lf 24741897609229) (lf 954862087250280500) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 8265060181606887161914) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941733) (lf 7231817306008113594376) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 136349643497592) (lf 891802890870849572) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 8486276978811053899804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 9150566957436944203852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 8560289124092278980616) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 954865384912748602) (lf 8781560007372927746104) (lf 85232590831888008332066826)) (node (lf 1548475) (lf 837764097147093036) (lf 1548475) (lf 1548475)) (node (lf 69825498701903) (lf 1053965466563592288) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 8191120057635816423436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3342667) (lf 882786896194338836) (lf 1204363)) (node (lf 125905692565637) (lf 1117015862219309152) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1103503968053215306) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 3449251) (lf 8191102050933888303130) (lf 95118293082253)) (node (lf 3288719403) (lf 954865385785163834) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9150611983537613340730) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 738665111048454152) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 819740902544556060) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255893) (lf 963886876946251860) (lf 15101255893) (lf 15101255893)) (node (lf 2056381) (lf 8781316788803793485836) (lf 2056381) (lf 2056381))) (node (node (lf 15944730714125) (lf 117656804573256) (lf 1044957166320730192) (lf 15944730714125)) (node (lf 12819325111) (lf 9150539918246993887276) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 1103473177297993736) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 7305793435686459179020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 747680004065984534) (lf 4630683653)) (node (lf 11208532105) (lf 126453166358630) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 5534689829625983565832) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 117656804573195) (lf 8781559990880253329434) (lf 647199)) (node (lf 1369121227842879504) (lf 954875281389813836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 116556688949320) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 8191120055436793167880) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309074) (lf 1116987273641295883) (lf 891806189405732906) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 8265105201110486532124) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 8265123247394833252438) (lf 52232909905947) (lf 52232909905947)) (node (lf 211114689232992) (lf 7231817308207136849932) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 2214846491) (lf 963882476215304203) (lf 2214846491) (lf 2214846491)) (node (lf 97322144410151951708749891) (lf 1035922480751755308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789635) (lf 1103503963892465676) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 7305586274501646270484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3375461) (lf 891795194289455126) (lf 581639)) (node (lf 90067113590792198824411146) (lf 85772108546076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8412724203990356328502) (lf 1679437) (lf 1679437)) (node (lf 131407546245323) (lf 675614713043927048) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 116558434197588) (lf 891820483057057824) (lf 1695919)) (node (lf 12282388627) (lf 1117012564556841050) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 1117018059967332424) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269))) (node (node (lf 6715326495144419672198) (lf 98964502642699) (lf 107757508788272) (lf 6715326495144419672198)) (node (lf 1414164371814563866) (lf 1053928083168247836) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 1008926171754922074) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 7453223273088327909388) (lf 3326217) (lf 3326217))) (node (node (lf 1297054836638056464) (lf 1008922871206674443) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042054213) (lf 1116991671688036404) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132963) (lf 134700241387542) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522869) (lf 855765297221861396) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8560054943508725055508) (lf 286739)) (node (lf 8338730055520019054755) (lf 1026940571136852058) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 9150566944242804670516) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 1103490772705525816) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3309935) (lf 828746997589868570) (lf 1269899)) (node (lf 1351106279510409228) (lf 1035926880543096884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062970472097415308) (lf 954865384040333370) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676909) (lf 8559982879317617229832) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 837755301926486044) (lf 828752496758816804) (lf 1812127763)) (node (lf 34638441930791) (lf 7822230220953321111580) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967038151) (lf 9150593979034708475980) (lf 14967038151) (lf 14967038151)) (node (lf 1117028512710705334) (lf 6051198665889813790732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120407060603027) (lf 1008908580441292858) (lf 891817185193279550) (lf 120407060603027)) (node (lf 1548469) (lf 1008900880974020652) (lf 1548469) (lf 1548469)) (node (lf 105785658228184424395685918) (lf 9150639028225121796196) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326231) (lf 891789696731316236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3490125) (lf 7453376399873705295892) (lf 1597587)) (node (lf 56628540203047) (lf 1053967664244621323) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 1116991672091082804) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 5682227753418909384712) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 765696604417376282) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035930179077980218) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9150639005135377612858) (lf 16040714439) (lf 16040714439)) (node (lf 15973843176) (lf 7010510420318724866056) (lf 15973843176) (lf 15973843176))) (node (node (lf 46731190509573) (lf 837764092583575563) (lf 8191183122324250886182) (lf 46731190509573)) (node (lf 135801968320663) (lf 1008892084880998428) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 8486511196778003169364) (lf 15101255833) (lf 15101255833)) (node (lf 1941725) (lf 6272568601973985820684) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305586188) (lf 123151745351691) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292319) (lf 963864886713696300) (lf 12819292319) (lf 12819292319)) (node (lf 15101321437) (lf 1103486371437723656) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 8560172032700990390284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 738672805482364950) (lf 11074084997)) (node (lf 15637733513) (lf 136347898544139) (lf 15637733513) (lf 15637733513)) (node (lf 113813212455107) (lf 8633995060882726027318) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908965) (lf 6124985639985762959368) (lf 1908965) (lf 1908965))) (node (node (lf 1187975) (lf 85772108652572) (lf 828753594659684384) (lf 1187975)) (node (lf 167129056116752) (lf 981901277200597076) (lf 167129056116752) (lf 167129056116752)) (node (lf 5839151123) (lf 1035945568885194824) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 74772159791112) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 837768496066019380) (lf 8560118005998136262698) (lf 1237015)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224209946) (lf 8486511197877514797142) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 8559982881516640485388) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8264961099116549947444) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103472078591655956) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 6125012668180596998164) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3506533) (lf 828744800177422358) (lf 1630343)) (node (lf 102815948431523) (lf 918828892184739884) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1008906380545622070) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 675614714117668872) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 117657945423883) (lf 999907975236206624) (lf 2214731789)) (node (lf 1482805) (lf 1117015863091724384) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 126452293746760) (lf 14295916741) (lf 14295916741)) (node (lf 8523817079) (lf 8781532959386884407304) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 1008906381149601846) (lf 7305766438277950718008) (lf 7896026205551422750854)) (node (lf 105016045559963) (lf 7822230229749414133804) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 1035947769519194202) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 8781388846397831544844) (lf 3260685) (lf 3260685))) (node (node (lf 1297089471455658000) (lf 1117009263874179083) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117111747289283) (lf 8412634130898297126964) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 16442327072) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227961) (lf 81369229426708) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7231952420594004721684) (lf 1106053)) (node (lf 10773348927598900822020) (lf 119856096591962) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 8634085131775761973300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 1103492972131467326) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217707533) (lf 3391859) (lf 909811792090497050) (lf 42334217707533)) (node (lf 103915460010125) (lf 100065759264822) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 8265123232001670463546) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 74772159660040) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 963856087935844363) (lf 8191237164420267802660) (lf 10403094675)) (node (lf 34638307581975) (lf 8486313007608072929308) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430036119) (lf 9150611993433217990732) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264484920) (lf 6789068428839538032652) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6862900449933387776138) (lf 1116994970222805003) (lf 999906875724660804) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 1053968765098475622) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 7231952416195958210572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3244369) (lf 909808493958610964) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9150422830154240180278) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 6272523563778688778248) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7305739400187512029210) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 116558433779784) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 1008918473160097864) (lf 44535388905489) (lf 44535388905489)) (node (lf 1933544) (lf 747672310303211528) (lf 1933544) (lf 1933544))) (node (node (lf 10182981059645083369476) (lf 954857684640038923) (lf 7305793449980110340134) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 8265060165114212745244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852185) (lf 8634103163766457532500) (lf 16711852185) (lf 16711852185)) (node (lf 8523735135) (lf 7305586270103599759372) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914386137229) (lf 128649974579211) (lf 103914386137229) (lf 103914386137229)) (node (lf 12752224440) (lf 8412724198492798189612) (lf 12752224440) (lf 12752224440)) (node (lf 7181475939) (lf 134699301863432) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 8191246158425383026700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 8191093041535610290198) (lf 13221601413)) (node (lf 15637880969) (lf 85772108103708) (lf 15637880969) (lf 15637880969)) (node (lf 129206375243971) (lf 9150539923744552026166) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801099) (lf 7010429355525432049672) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 100065759813686) (lf 909820588183601184) (lf 1302667)) (node (lf 3959873587) (lf 1117009266021957716) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1117012562409111624) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 828737103596027912) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044239291965446) (lf 963869285364187188) (lf 909820588586516522) (lf 10256777044239291965446)) (node (lf 1515673) (lf 8634085118581622439964) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 1026938371241181270) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 828739301008474124) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 1117004866834595916) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 9150422829054728552500) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1103486372243030036) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260721) (lf 7010456383720266088468) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205138888510980100) (lf 3424615) (lf 882787995705966614) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1026915283241828396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920055308) (lf 1035927978309894198) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224444023324234498218) (lf 7453160220494521352200) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473609) (lf 123155503644683) (lf 8191102056431446442020) (lf 3288473609)) (node (lf 1387139475112869908) (lf 1117019161626607718) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295802005) (lf 8265096220299510841420) (lf 14295802005) (lf 14295802005)) (node (lf 8523800679) (lf 8560181037701221892104) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876937) (lf 1053942377691824182) (lf 7453367412465659838520) (lf 10268876937)) (node (lf 105015911276699) (lf 9150395803058917769260) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 8486529217773582450784) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7305658327697637818380) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 981902375839809622) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 918833288486420532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1103483074916057126) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7305649324896429572116) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 6789149498030877360148) (lf 155653)) (node (lf 12013838499) (lf 1117010364661170262) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 954862085505450036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 134701583564842) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 684626317392527492) (lf 3441003) (lf 909809593470238742) (lf 684626317392527492)) (node (lf 1417261) (lf 819754098428919860) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1008908577555415098) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 6125012661583527231496) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 126454038880358) (lf 8191120070829955956772) (lf 9731940489)) (node (lf 103916265447573) (lf 774704902646890524) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 8412679180088710447180) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 999873890375827464) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 102259413696523) (lf 8191246182614638837816) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 9150404810258172526636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 9150621011627589025888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 7305676342096147333132) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3162443) (lf 7305766418486741418004) (lf 1204359)) (node (lf 15369347237) (lf 1053965465221333003) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 9150611980239078457396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 1103492972668338246) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 6789149501329412243482) (lf 81000834017453136398098442)) (node (lf 1062952877763674252) (lf 1116992773347541046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6375989319) (lf 8634085135074296856634) (lf 6375989319) (lf 6375989319)) (node (lf 16040943823) (lf 7231862342004387381256) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 1116978477548142599) (lf 6789167522324991524902) (lf 14161207443)) (node (lf 105015777091735) (lf 7896026204447548293148) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 1053954471447314508) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 666609716033650700) (lf 2056411) (lf 2056411))) (node (node (lf 1286173) (lf 112159246352456) (lf 8560289158177139441734) (lf 1286173)) (node (lf 11732412989545260630046) (lf 918828890439909420) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926440472734) (lf 1103464381204840456) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490077) (lf 7231979437793722482700) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 7305604289999667413014) (lf 2483134469)) (node (lf 15503646887) (lf 1117019160754192486) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 1026920777310076982) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 7453115184498247565320) (lf 15638257893) (lf 15638257893))) (node (node (lf 385035) (lf 102263909990407) (lf 7453376403172240179226) (lf 385035)) (node (lf 12819226791) (lf 128653061865544) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 1008922871206674504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 7231889363602151653384) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 1035922481624170540) (lf 8191246172719034187814) (lf 117110136348821)) (node (lf 171531867463734) (lf 8634031075386093895708) (lf 171531867463734) (lf 171531867463734)) (node (lf 136354475983000) (lf 9150639019429028773972) (lf 136354475983000) (lf 136354475983000)) (node (lf 1040505) (lf 6272586616372495335436) (lf 1040505) (lf 1040505))) (node (node (lf 990895282651873420) (lf 8456306699) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 1103490769752735756) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 5682272796012252938260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3318163) (lf 6789167513528898502678) (lf 73735)) (node (lf 127555698196616) (lf 1035913686403563548) (lf 127555698196616) (lf 127555698196616)) (node (lf 8634058124478226456714) (lf 8265123229802647207990) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 8191020976244990836744) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 112160387686476) (lf 101160438923296) (lf 1695879)) (node (lf 12148170899) (lf 117657945751638) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 123153758814280) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7453340364479616499720) (lf 1728691) (lf 1728691))) (node (node (lf 118208171548823) (lf 1116991672695062580) (lf 101160438923312) (lf 118208171548823)) (node (lf 34638576050203) (lf 9150620974244193681436) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 8412724223781565628506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 6272631652368769122316) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 963886877550231636) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 1008905279020531764) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134550210374361710628) (lf 1103503964429336596) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424565) (lf 738671705165398036) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7231889370199221420052) (lf 155659)) (node (lf 15235080355) (lf 1008926172358901850) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 8265123228703135580212) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 134703730999344) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3162479) (lf 747682203089240090) (lf 352267)) (node (lf 26941055082509) (lf 963869286505037876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 9150503897146556252218) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 7305604282303086018568) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 136349643530360) (lf 909817289648767012) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9150359765465805717532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038163) (lf 8412724216084984234060) (lf 14967038163) (lf 14967038163)) (node (lf 16577781975) (lf 5534689831825006821388) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 963872580610506763) (lf 999900278654894136) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 918828887084433452) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701855) (lf 1117015861346893920) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 8560054939110678544396) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3375437) (lf 8191237155624174780436) (lf 1335435)) (node (lf 8412526040113556504708) (lf 123154363039840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1035926878798266420) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 134705073340496) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479126669) (lf 3473785) (lf 765696602269892634) (lf 112710479126669)) (node (lf 3288719399) (lf 963872585039921210) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1026922978078392378) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 8191093033839028895752) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 85770362912779) (lf 7305739406784581795878) (lf 1220629)) (node (lf 105015642742935) (lf 9150422815860589019164) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711868629) (lf 9150566961834990714964) (lf 16711868629) (lf 16711868629)) (node (lf 2007277) (lf 5682272791614206427148) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 117657073008712) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 954857687458938924) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 1103475376321282056) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7453367388276404027404) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 891795194289324054) (lf 4630814725)) (node (lf 15637733541) (lf 1117021358502264843) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385855918090) (lf 8265060179407863906358) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908967) (lf 5682263782215928414216) (lf 1908967) (lf 1908967))) (node (node (lf 647215) (lf 123154362793995) (lf 765702099425329184) (lf 647215)) (node (lf 1369121227842879504) (lf 1053954473192144972) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933443) (lf 981902372551442504) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 828737101985349640) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 1116987274916986924) (lf 909820588183650346) (lf 7822230218758660702340)) (node (lf 1515703) (lf 9150548916650155622428) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 963882479772155980) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 9150638997438796218412) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1103466581033435156) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 675621313334919188) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3391845) (lf 82468741185558) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 810742501127651372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8486511180285328752694) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245291) (lf 6051207670890045292552) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 116558433779723) (lf 107757508788256) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 119856969007194) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 125352782102600) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007253) (lf 882780299124572168) (lf 2007253) (lf 2007253))) (node (node (lf 7895918115861830975622) (lf 98965375664180) (lf 1044942872669356080) (lf 7895918115861830975622)) (node (lf 1414162721943142426) (lf 1116978477951549468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956382669815962) (lf 9150612001129799385178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 738667310071709708) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 1026937272333533268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 98964502806580) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 1103490770692259866) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 882786895388737556) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 891794094777827348) (lf 548883)) (node (lf 1351717) (lf 1117012562409111563) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 981883683269722164) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1130512370469748792) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1400971) (lf 3342703) (lf 855768595756744730) (lf 1400971)) (node (lf 103915460059301) (lf 1053941279052611636) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 828737101985218568) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 85771235688476) (lf 7453340379872779288612) (lf 3422740499)) (node (lf 34638441930775) (lf 7896017197248293535772) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577716439) (lf 1008918475173527628) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1026922976333217803) (lf 891820483728162884) (lf 120409073885339)) (node (lf 1548461) (lf 1026915279751938092) (lf 1548461) (lf 1548461)) (node (lf 123710025195735) (lf 1053967665586847844) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 909804095509233676) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3539277) (lf 891794095449096212) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1053967666459263076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 7527109351664846848054) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 630578716770140168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 8191120065332397817882) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1116994972370796602) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1053944575842664506) (lf 16040845519) (lf 16040845519)) (node (lf 15973843176) (lf 7231871349203642138632) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801187861) (lf 837764098019508268) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1116978477548503068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868569) (lf 8634085149367948017748) (lf 16711868569) (lf 16711868569)) (node (lf 1941693) (lf 675616913140924428) (lf 1941693) (lf 1941693))) (node (node (lf 86322065875085) (lf 125353386082376) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 8265123224305089069100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101313244) (lf 1103489669972656136) (lf 15101313244) (lf 15101313244)) (node (lf 3227941) (lf 8781532961585907662860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 6789140491931134230550) (lf 13221568645)) (node (lf 12416491657) (lf 136348771008632) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 9150503894947532996662) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 6272559592575707807752) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302673) (lf 94568201642028) (lf 891803990382395424) (lf 1302673)) (node (lf 1466419) (lf 1026937273474383956) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1117010363385823304) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 7231952413996934955016) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 98960878764043) (lf 7453367404769078444074) (lf 10256632915856606773254)) (node (lf 1515701) (lf 981870489130188828) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 9150593984532266614870) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 8781343810401557757964) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1026932874555457612) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 9150404814656219037748) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 1103473178103300116) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 6272586620770541846548) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539301) (lf 7305766419586253045782) (lf 1122313)) (node (lf 129205167038635) (lf 954857689203769388) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 9150611981338590085174) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 6789077433839769534472) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 119856968712203) (lf 1044943972181000224) (lf 3288473613)) (node (lf 31339638579237) (lf 123155503890528) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916693) (lf 1117021358502264904) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 1008906378532012043) (lf 855785089639366712) (lf 10268893333)) (node (lf 103916399648939) (lf 8264952087519248678956) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 9150639022727563657306) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 6272640659568023879692) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 1117009265149542484) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8486421107193269551156) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1103490771363348516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277113) (lf 6272631656766815633428) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7305739396888977145876) (lf 1138821)) (node (lf 12148056227) (lf 1026943869403299936) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 134702925742142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217805837) (lf 3424627) (lf 6272631660065350516762) (lf 42334217805837)) (node (lf 130303739076749) (lf 918834389742878774) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 9150566947541339553850) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 1044909887320227848) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013707411) (lf 963856091493089308) (lf 8781532974780047196196) (lf 12013707411)) (node (lf 65424633159703) (lf 9150395794262824747036) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 1026932873683042380) (lf 16577650839) (lf 16577650839)) (node (lf 16712130793) (lf 7010429357724455305228) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043492070650799079562) (lf 1116994971498381370) (lf 1044942872669454404) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973774) (lf 1117019159881777254) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293467) (lf 7305739392490930634764) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 999880487445594132) (lf 1409359877)) (node (lf 12282290339) (lf 125352782102539) (lf 12282290339) (lf 12282290339)) (node (lf 57729259970569) (lf 837769594705231926) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 630578717843881992) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139275) (lf 3408255) (lf 7453313352777456877594) (lf 139275)) (node (lf 7449600047) (lf 117657945423944) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 1026932871938015304) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 8191102041038283653128) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 963864887317676076) (lf 882796791798988838) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8412634117704157593628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950489) (lf 9150611997831264501844) (lf 16711950489) (lf 16711950489)) (node (lf 8523735103) (lf 7453160222693544607756) (lf 8523735103) (lf 8523735103))) (node (node (lf 121506572181645) (lf 128652189450312) (lf 121506572181645) (lf 121506572181645)) (node (lf 1556668) (lf 8634085127377715462188) (lf 1556668) (lf 1556668)) (node (lf 6778806339) (lf 1103503963624030216) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 8560181039900245147660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 6789149499130388987926) (lf 11074183301)) (node (lf 101166211170440) (lf 954848893110747164) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314784459) (lf 954863185017077814) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7231790284410349322248) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 102264782405643) (lf 101158828245024) (lf 1433739)) (node (lf 3691405347) (lf 116558434123860) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 119855223881800) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 8191183105831576469512) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279781031942) (lf 963869282075574283) (lf 8191264189316566958122) (lf 84023517546408279781031942)) (node (lf 2039993) (lf 9150593952646429409308) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 9150621006130030886998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 855760899175350284) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 837768495193604148) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 1103489670777962516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309873) (lf 7231817312605183361044) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188989885118226438) (lf 3457383) (lf 8560172038198548529174) (lf 1188989885118226438)) (node (lf 8633859947400709554314) (lf 1035922482496585772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 9150639002936354357302) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234301610) (lf 675614716265152520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 125354527219812) (lf 6789167521225479897124) (lf 5435957257)) (node (lf 1387137825643986964) (lf 126454038773862) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 8634031101774372962380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 8781541966586139164680) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 1116992771199516683) (lf 882806687403638840) (lf 12416393365)) (node (lf 105015911211163) (lf 810742499382820908) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 8634103170363527299168) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7453232280287582666764) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 1008923973335646294) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 8265096207105371308084) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1130504672680280102) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 7453223277486374420500) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 7305658332095684329492) (lf 286725)) (node (lf 15235063971) (lf 117656804900950) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8265105214304626065460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1130531061228175402) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 3457387) (lf 999881586957221910) (lf 1138699)) (node (lf 26941055131685) (lf 98966247637044) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1116994970222919738) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 6272586614173472079880) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731932296) (lf 128653062135914) (lf 8560054952304818077732) (lf 9731932296)) (node (lf 101716973625493) (lf 8264916049926136627228) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 9150548943038434689100) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 1044909887320621064) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 918836587893719098) (lf 8560181064089500958776) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 819749698637578284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 1035951068054077536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3195211) (lf 855765298430066708) (lf 1335431)) (node (lf 12148056197) (lf 1117015861950873696) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 1026919679543509044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 134703462613062) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 86321394720901) (lf 3375481) (lf 7305658335394219212826) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 100065759707190) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 9150593969139103825978) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 7305649318299359805448) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 1116978478555529244) (lf 828753594659766310) (lf 12013756563)) (node (lf 101717107859607) (lf 8264961085922410414108) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1117004866230616140) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 8191020978444014092300) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236565) (lf 112159514787912) (lf 8781650087062056714310) (lf 18143888236565)) (node (lf 11732696719070832541726) (lf 8265096202707324796972) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1004422578034032798) (lf 134699301470216) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522845) (lf 7305766414088694906892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 693636811356061718) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 126452897923174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174300739) (lf 1116992771199664182) (lf 58829174300739) (lf 58829174300739)) (node (lf 136904835916005) (lf 630578719991365640) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647179) (lf 9060286475) (lf 891797393983979546) (lf 647179)) (node (lf 16040452263) (lf 136349643374664) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1053958868151468104) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7453250292487068925960) (lf 679987) (lf 679987))) (node (node (lf 6641530511650192507012) (lf 1053936877918584843) (lf 8781559997477323096102) (lf 6641530511650192507012)) (node (lf 171531867463732) (lf 9150539909450900865052) (lf 171531867463732) (lf 171531867463732)) (node (lf 136354475966616) (lf 1053958869493825620) (lf 136354475966616) (lf 136354475966616)) (node (lf 1040481) (lf 6789095450437302304780) (lf 1040481) (lf 1040481))) (node (node (lf 990895282651824268) (lf 9329164360) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5033730115) (lf 1026915281496997932) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1103492968776024076) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 6272568606372032331796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3342687) (lf 7305676347593705472022) (lf 188423)) (node (lf 1400875) (lf 1053928084913078300) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 9150566945342316298294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 8559955857719852957704) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 112160387203083) (lf 999900278654697504) (lf 1433759)) (node (lf 12550856883) (lf 1008926173499752538) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1035953265466703944) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8781505937789120135176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782161559) (lf 1116991671687872523) (lf 1044936275599491120) (lf 118209782161559)) (node (lf 1414164371814629418) (lf 1035913684658733084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 8486511200076538052698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 7231862344203410636812) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 963886874261880843) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1026919677798449204) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1103489670912180246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 765693303332274196) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3457347) (lf 7305676346494193844244) (lf 286731)) (node (lf 12013887651) (lf 1008926169741606923) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 8486484157588052852788) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214755541699262988326) (lf 16442327088) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3244399) (lf 765696601867157530) (lf 614411)) (node (lf 1351106279510458404) (lf 1008905282778824756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097464460) (lf 8265096210403906191418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941677) (lf 7453178234893030866952) (lf 1941677) (lf 1941677))) (node (node (lf 3422724115) (lf 10201653374) (lf 1044925280483147812) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 774704906270769180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 8486511192379956658252) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008792731) (lf 963872584167505978) (lf 1044936275599687736) (lf 102815008792731)) (node (lf 12685107373) (lf 954857684640268332) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 9150621013826612281444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3440973) (lf 8560172037099036901396) (lf 1597579)) (node (lf 1368103) (lf 123153758814219) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9150639001836842729524) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 5460866824533992112136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 3506553) (lf 7231889373497756303386) (lf 112711552868493)) (node (lf 4228259887) (lf 1008908581313708090) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 9150620990736868098106) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 6272640657369000624136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190509587) (lf 85771236130844) (lf 7453313359374526644262) (lf 46731190509587)) (node (lf 135802505322663) (lf 837755301054070812) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150809) (lf 981901275455766612) (lf 14430150809) (lf 14430150809)) (node (lf 2007261) (lf 6051207673089068548108) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635348) (lf 119856096297032) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 8265105209906579554348) (lf 12819325087) (lf 12819325087)) (node (lf 6510338081) (lf 134699301601288) (lf 6510338081) (lf 6510338081)) (node (lf 3277089) (lf 882782498147827724) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 82468741054486) (lf 9463472261)) (node (lf 12416508041) (lf 1117021359777448042) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233316286277107722) (lf 8412634131997808754742) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712016103) (lf 666607513789169672) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 85772108619804) (lf 891802890870751264) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 1117004867975446604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 1008923970718318664) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 891787497708060680) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 94566456066059) (lf 1044928579018031146) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 963856090620674076) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 981902374967394390) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1053936879261270060) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1130488178797658132) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 8191029990041315360788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7231952421693516349462) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 819749700382408748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 8634085132875273601078) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900137643) (lf 6124994647185017716744) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 116558434230356) (lf 999906875724562464) (lf 1187857)) (node (lf 12550824083) (lf 1035951069798908000) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 1053968763756265544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007221) (lf 8191237149027105013768) (lf 2007221) (lf 2007221))) (node (node (lf 7896026202252887867526) (lf 837769595577647158) (lf 108857020432432) (lf 7896026202252887867526)) (node (lf 105016045559987) (lf 810742495758942252) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305051) (lf 1026940570264436826) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8191093036038052151308) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884652048) (lf 1026937269984591883) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926090784102505085681668) (lf 7822338320538517733428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 134703462531104) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 891794094777696276) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 81369229557780) (lf 548899)) (node (lf 55528894341157) (lf 1117012563684425818) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8412724202890844700724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 134702523088952) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 3482023) (lf 882790193923620890) (lf 1663115)) (node (lf 95119232770189) (lf 1116991673835913268) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 9150548933142830039098) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 882780298318970888) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 954848891969896476) (lf 7305793448880598712356) (lf 5570224147)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 8486529206778466173004) (lf 14967038103) (lf 14967038103)) (node (lf 8121147449) (lf 6272559594774731063308) (lf 8121147449) (lf 8121147449))) (node (node (lf 120409073901723) (lf 1035930178205564986) (lf 8191246189211708604484) (lf 120409073901723)) (node (lf 1548445) (lf 1116987273641525292) (lf 1548445) (lf 1548445)) (node (lf 123710025195727) (lf 1117018060370149476) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 999876089398820876) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 8191246162823429537812) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1117018060974129252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 8264979114614571089974) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 6051162634893771505672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 891797393312710682) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 102264782962746) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1116994970625966138) (lf 53331750412361) (lf 53331750412361)) (node (lf 1949932) (lf 7305658325498614562824) (lf 1949932) (lf 1949932))) (node (node (lf 10182836931262867980292) (lf 94562832187403) (lf 8781478932684030279718) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 85770363273244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 9150593983432754987092) (lf 16711950549) (lf 16711950549)) (node (lf 1810621) (lf 6789077436038792790028) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186389) (lf 125351037042699) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819341497) (lf 9150566939844758159404) (lf 12819341497) (lf 12819341497)) (node (lf 1859683) (lf 1103490769484300296) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 15637880997) (lf 774704908015599644) (lf 15637880997) (lf 15637880997)) (node (lf 129206509478091) (lf 918834387998048310) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040041) (lf 666607514862911496) (lf 2040041) (lf 2040041))) (node (node (lf 1433745) (lf 94568201674796) (lf 91264834125856) (lf 1433745)) (node (lf 3691421747) (lf 1035944472729141332) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 117656200593480) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7305739390291907379208) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 918833285130780683) (lf 8781532978078582079530) (lf 10256777031044682629126)) (node (lf 12416622745) (lf 8412724189696705167388) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287405265141786) (lf 1008923972731666518) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 738667307118886924) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1035940073810214988) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 819754096684089396) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 1103475377126588436) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 693635709696950292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188959098322862084) (lf 3359079) (lf 8191210135125922136086) (lf 1188959098322862084)) (node (lf 102816082649251) (lf 963864888458526764) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 1026920779055136822) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 7231799291609604079624) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 119856969113690) (lf 6789149506826970382372) (lf 5435957261)) (node (lf 31339638464533) (lf 1117018062114979940) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 128651317035080) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 891787498379329544) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893321) (lf 1008906381418037302) (lf 8191210153817619808312) (lf 10268893321)) (node (lf 103916399583387) (lf 8412526040109193527340) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 1053962168028708954) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 6789149493632830849036) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 116556688949259) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8633995059783214399540) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 134701180911652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309881) (lf 738671705970737172) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 828743700665794580) (lf 1204357)) (node (lf 15369281699) (lf 1026943867054456843) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 1008905281033994292) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1103490773510832196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 738675004505620506) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 954863186761908278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 981886981804605498) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 6272631650169745866760) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 1008892087498440732) (lf 891802891542118436) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 810733703289798684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 9150621000632472748108) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712016057) (lf 7231790286609372577804) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043618172539944263818) (lf 102263037575179) (lf 1071964470836330564) (lf 8043618172539944263818)) (node (lf 1564735) (lf 8412634126500250615852) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 1117021358905032810) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375389) (lf 7453313345080875483148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 1044916484390387732) (lf 2483101701)) (node (lf 15503515811) (lf 125353654730852) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 918834384642572342) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 6789032397843495747592) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 3473791) (lf 828746999200677914) (lf 385041)) (node (lf 11745452199) (lf 123155503644744) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1035940071326974024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 99516339658901) (lf 963864887586111532) (lf 8560172046994641551398) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 9150503880653881835548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475983060) (lf 1026937271729553492) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523604031) (lf 675616915288408076) (lf 8523604031) (lf 8523604031))) (node (node (lf 846763051944411276) (lf 136348502523976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1556664) (lf 9150593961442522431532) (lf 1556664) (lf 1556664)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8191264172823892541452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7305658333195195957270) (lf 13221666949)) (node (lf 127555698213028) (lf 981870490875019292) (lf 127555698213028) (lf 127555698213028)) (node (lf 129207314768067) (lf 8265105215404137693238) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 7305577260705321746440) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 102264783069242) (lf 108856349163552) (lf 1695883)) (node (lf 12282405043) (lf 981902376712224854) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1026943867054456904) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 8560117987306438590472) (lf 2056371) (lf 2056371))) (node (node (lf 100615582834835) (lf 1026919677798285323) (lf 8560289142783976652842) (lf 100615582834835)) (node (lf 16711622809) (lf 1008892086894460956) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1035945570495938646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 882782497342226444) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 1117004867103031372) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 918833285130944564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1103490770289606676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 7305604288900155785236) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9731907717) (lf 3309929) (lf 891795194960723990) (lf 9731907717)) (node (lf 8633913991695816810634) (lf 1053936881006100524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1053942376819408950) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224435015574619766954) (lf 8191029983444245594120) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288604689) (lf 125354527252580) (lf 7305676355290286866468) (lf 3288604689)) (node (lf 1387139475112755220) (lf 1117021360649863274) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 909801896888844296) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393353) (lf 1116992772475125814) (lf 8560172056890246201400) (lf 12416393353)) (node (lf 102816351084699) (lf 7527091331768779194412) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 9150612004428334268512) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 6789167508031340363788) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 1008923970718318603) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276964839618) (lf 8412670159695316156468) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 1103489671985922086) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 738671708118220820) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p36325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b940f8530187924c0203ec76100f949f693e80cea4830acc920531f9032209e45a882688cb025c232407b80ca033c3bb88b30ec201ec00388b6a63b11ac260527f819e49fc0ab531b865a0ed2234c09708d14c6621d84bea62b07540459314a62f0194004807aa4ab0c6c92a531582260c6c95853138076028a3bfc0cf0efe2194449869ea6234acc3e3530f865a098a985c49700ca0f24985530d80ca4c2e21a8418a61322cc983c83709811f7643287dd05a11e063c080cea60b033c3bb88b30ec201ea981c06502ad4c0632e84508f0716b43c152ffa56620ea97ec2870595491e3bb80ce8ecb1d9445287d905a122de923823690132024067489b916e226c36452fb855a0b42447c065111d4be61b283a4a5ef03e497ac06500f94bce0be81c2a5e303e41569254a51316b4262525580ca4a2443287bf046a004c0039254a51301943b48791251149f693e823890131df44488808a4b3033c92c81f0a5df078496547998f1a1e6292ec019019e49743a8529380de079c28b816c902722944094821901620823cec8650f39497e94980ce8ef31de406751c786ca033c92f81888f07033c26291c70eed04de01e806501f2069c03c8783026d4bb695a81eaa5d74acc3b852e98e923392973c4cf0b0a1542135c08d04d51fee45b87faa5cb1e343d647c991221f22971c84110161dd2970c74518614b7e54a8ad995b204d453352dd90ca1d5a964d2c91b3d496e92d81eea5b71d1c60d4859916e216296cc77f019d211645b8844a5af0b6417d52d585b20da2394c72925951eee45287bb24814b4e16c82f88f6f024c39187270f6d4b463a28c2ea59f07841da523786820f023dbc28104fe00c407392368e9f1d3c3db52cd869a0ee2965c72b07794b263a48d8aa58f02640e352c585924a2a961c2db07460da23c1c783116a1d8a960cbb70b1e2ec2394c72924854afe25a85a28e531ca4391928b05924ab407492bd8d5e193435d5275820a49d292bc11b24ad4aee0c292aea55b1c9c95652af85b24aba95cc0cf24ba1f123e1c8b30f854ade45287baa56b1eb4959c8a50ec94a9e03492a6a563019c067927f02b94abe17c922706d11fe645d87f8a55b0d341da488f807e01da3aac7bb0eaa223c34d52ab81d20ed2954c2b125454a9e01e80768edf22d43b752a58bc64936364924d10d54a8e06787770e9f1d3c950c7d505a14a7e158923ea53b096c1e0529b8f724a6645a87c4a4fb49f43dd528f80d24a3a94bc1cb03524a5606780a125271ddc459876ca52303d414682cca4eb024402780b28eb31edc3df874f0eb21d8440f92748ef71dec0675275a4ea01ea40dc8a510354a3e0fd8236a51b0f24282841ca5171ca435b528980ee00140aa5287813e0b2c942c76f250722d43eb5281a4fe033a93dd27b019d1e36452878ca4ff1e3493ec8a50ef549ee3be91dd02a949e616792778eb21f7293ac009083149ce34c8b788f1322cc3c4527180ce00fc07c926f80ee48f6067923d0ec149b607f80cf0eee1d3c3ea926b85620b42934c8910f35499e14282caa4a349443db526583a60552931c8b30f6d1e5e45a8796902f22cc40b5261819e497e3cb925d916a1de292dc0cf24b348f43d4419f8126067a92bc1e1246d1e3e3c788910f7949560aa807724a71e24928c8b30ec1493e45a8782a49b22ec44c5245812a49128ebc09723ad492e0338154a4931d643df4883916e220a923c7bf019e1d643bf5245858209fa0d1c0930345490e39583c0a48307ec11a41a38242068a91fc2cb019e1f5491ec8b30eed48ee06a80d7076948e611491eaa46f1c9c39292358126068a913d2270ff148ce1cb91fea463059c19d47e3916e1f8a916c6ef245948be38084150a1148b616f830aa457081401b47ed91761fb2914c1410385489e45d87e0a44b132c276489d913a1b22911c68d0d6d215e3d088479156211a3cfc85711761e7a910c129024e1b9a90fc6e90cae1c8290ec71f0d71486e32586b8a4331a3490bc6570d75485642f88691001484e32b86b2a423210c907c8bb10ad1d6e284844510a6153c3ad885a91731b2442d88ab1139213e45d884e8ebf1d7c45c8742a41b1c9c1c1838505da09f2905c2fb24131fa43aec75d109613b2903c38b240b0d741e047e591561f92901c5310b4d47fe2c091fea4030844161827ca3ff02b40e251fd872e1ce28fdc2c104f547e615f827ca3ef15f434883f9091147d6343857308ba12228f9c4c909d547c600f8033080147be1c191e5012a080c160827c852b080c14a827a8a3f148c28f812aa38b0f548e251ed812e12ac1ea8468a3d71bbc1aa8393061147a616691e78f6e22cc3ea43878e4e0e3c1c351e58e4e0e1a402c8b31009478e1ca8738a3c301cc212870d0845477e40e91dd91221e3a8edc6130c361b9a103c0df01ca00da102c205040e1b9a8ecc0730956108a8ebc4ad08d14756384859ca3a712d407651d18af2123a8e7c497098547362bc8492a3971a5439c4cb58e461c9c65a51c9902e471e4598836a38b025c25584608b4301cc1e684248b3b1684074859ca3871b7436783972383160439c466d8cda46fe161827ea37b082413d4665888a19928ddc8a910db22dc43651b98dba1b3c34a91b78af21ce28dac4450aa946ce45d88b889bb136c26e8036a363082415f8246a35f16148d6c4cf0a9d) (ReplayFast.packedGroup 6 0x4ae604682b506ca4ae29e1c579091149469288236a7530c6c9d453c1829a15fc0e253bf8c0e1a6a9dec1f7111e494411a53bb85be0c22865d0cb0c0e43129dcc4b10855462e24e84992316460430b8424a76f126c43453b580de079407653b3807610ec239807927634bac05053af8d0e19fa9d6c6830e714eae2e485f4a753042c9258791249249029d3c0f1007601da9d2c3af01d94e8e0f491d2a7430f1420b539f8d4a03b29cec68d0e711d563aa928ea73700f403b539982ee02129cbc51b02da00cc21147ab83da02843b787aaa72b0f442025393803e02129c8c237002e10629c7c22d0ca6098a9c6c33106561b9a9c5c2ad0bfe1a6a1e5c3cb101d474e16491d2a713172433f53878f0a1dc29c2c6830cfd4e0e95a81eca7030f349bfc5130962108a9bec2d906cd4dee23980a0a6f30f342005377806a100a9bac6e90e714dce39a86baa6e305fc04251e9855a17fc8f48236a6df14140ae536d806208b29b5c1a5029d1e660ab879903154da628b8170a6cf19fc2e485d704594d961e6842aa6c70a1405b536186c60ed29afc43b0ecb1d9403c535d8afa1ce29adc20504594d669598078a6af12cc2d053558be6098a988c0fb05560a1c98853538eae1f829a8c8690f910a8e16484b301d90a7e1518735053d4d3e95b883aa69b17cc202534b8a124d2642a8898a68f4acc97a5345a56601da98cc1cb034e4c629a1c3cd08094c460fc803f04da4c4403b5319807a4cf298ac68905494c4e93c8768a61b494c03b43d187a60f44373530380b20a7424380b6a6030a749a152f183ae21a294bc07724a64992946c4870e71499e93380b2a5130aac16852878fda1f8293ec57f24e30e5c0e251ef81ea011414691eea48f014c042433d8a36108a19ac3350db20cf2067c103019d47be0449286900f022440348b780d222da460c06924f922ee0799296916b0144042475980d61d62459c1cd24e122ae07e9318914b126c94448a3811e4c02450c2b92629227e250928c826f043409b489d8e4e47ba0aac1cd02a9225e0e69302912b0734978489389324c32448c089262501de032807680f3019403c423580d208d2051c089014509b6046826c8317022c0c5418d8116063220cc06b0831027e044809e8897023c225441780d6105a20ec06b0839106e035841a847701a411d423980d208e20aec06702b9055e033815682b3019c0ac415b80ce056a224c08f08911136047844c889f023c22740a181120282052c089014909be046826e88a3023c228488d9156227243dc8ab10f5214e455885290df22ac4374753914a1d4a3f9c8a50fe51ed645287b48f0b22943c248699166491a3a6c8b30e992096459888c901b22cc4124803901a200a3f5c80d0fd51f4e40687d28f4f20343d3485f90d2217a42ac86910a9212e434884a906721a4419482390d2208a3d2c8690f490f2e44b83ca910f225c443487d912e21f2418c897106121c644b88708eaf22ec3ab48819176220243bc8bb10ed202e405889490cf202c43348419016210240ac80b10292196432889290ff219443f47f790ca1fda431c89110c51fd644887f48f5f22443d74751916a1d42408c8b510211ece45a87b28e9723043a546c991461b2244cc8a10d91203e44f86c88eaf226436443cb901e0f2a00cc75700311d4e3a980188ea31d4400c474d8e9a006299ec0f900ca4cf2920c06924814996089806724c906260e58188a55b4b149565201812a48028fcc09523f147ee04a91fa852b025414a4461812e118205dc091017502de04880b68bef1bac2fb430d8dde0c32231c09708c5119e04b84668cf71c8c33d424780e2091a141c095050509ee04a827a84fb025413e427f812a09fa8dec09523790a0604a828087071c9c1c145678e4a159a33fc7230cfd15a639285688ad71c942b545658e4a1592336c0950cd91096039842482d701bc0b5417180de05c20b9c06f02e502d604880b48167024405940b9812202e20b7c06f02dd05b6037816c8beb1bac2fa45f98dd617e227ec6ed09f919f6391867c8d031c8c34046798e4619e2185c6ef06150c3e377830e86131bbc18447218dd21c821c4c72707110e16393838487031c9c1c0419d812606720cdc0930335068604981a08adb1c942b6442780e6109a214c0730851108e0398422a3b30f548ec51b180e246c29a1c29b0e714d06027810501094cfe2e583dea67b4bb403b4189811604340d38188a677175401b52f98d0e1ce23e7c8970f9d4a9e15782d0a50703ec9534ff18d061aea0e0c395054106fe0e08737037d3d8e7b181a9034e3c8a7b1cf6303563fc2167c0ff059d1f1694187c48eef1a5424440cf819e126c2d6877711661f2641b84c28f37022c3cd442b80e610aa3cdc18d0f3609ba3dfc5a30b4a137c2b5479b8f921e6a3ddc2b900d207543dd92f88f3b1e743df482b901620aa3cac8b30f294ce604480f5051a011404f52dd80324b743df415582160552042c06d01094cde01a8406a5734ae4137533582060b428dfc095237d4cce143923ea6630b0c357423780d208da067c1030936033a3bec77d019d4cbe034831b24f9201e92f80a28f771eec403478791221e1a996c06524dd4cae04692b0a653205c3b05309819e4c243bb53278f2e2062992c353066d4c8e15792a2a643095c1dc407d819e1ddc459807ca5cb)) (q (ReplayFast.packedGroup 6 0x3f9e46b921e9fb70374016864f048d278e04b8091005e0074328840509151d2e434874a92ff235c27f921f12ef037c06d809701261b5c2d2856c91b7236c4bf89769307235c06e80db29361cdca56497f8e8e260a46dc95112fe14f446d4951a932525446b89510e923f9ca6090950e8a3f4c4f185771461278e3a280dd012200b40498fdb13c60274a6194c51e8d42867a3828b21413f9e46b89512982531c84a88d7292a037406d80970056007404a8093217a15ac1da86e107761cd41c9867f029e3f9a85ec7451fb6286c4f1818501ba0244016809321795316a628719048e19347a94fd5812e02549c48091005e00743438fd4a98f235ca4b54c59e8e3cb418b8f42a987061450d50bd813a42f47968719062e3d4c7a1864d048d53061cb83c0a97f0fb4a5ec8992977212c27554b990962262a5bc68b0e7152d646b80dd01b652b61da83b89fd31a8c35a4fd99fd23f640d48f1aa17b025c048802f003a024c7a390bd08e2100485c48d98af23f6a46bc8d927de0d6c46b49518e8a25427edc68d29593f5620284909f8b3f547ed83651f8952ce2f194b190e21f9aa55c225053d4fbe1ca90409faf0b5c17d48d991b23f5a84fc3970122024ca5550918e8a26827ebc35b11bd23661ad835511b20e5c84f4f5da7de4a8246cc35b11a600ac1ad801d06aa051c14280970122025401680931faa09a47ae8fd72122241c46c9389045a23fc10b8f409ebb0d6c1aa802b003a051c7ea80dd01b602447ae54af9fca06a47894f5d86ca0ed47ae5091851206b48484fd78122024c78782891fad3f1604880931f8a3f6aa56c0970122123aa4fc5bb0bc53f9e7ea826901ba036c1da949f1fb53f5604a8fd5295a06a40d58fe6a95b3f5404880951e2e069c7ac54ab8af60712a54c5bb04d2198aa53c4450a9d3f4e04b80930ae23f4a477c8d311b204d447754a38fd2212c9fe53c18fd6213284fc0910056007404993c1037d4276048809501263d0484e8289213d4106048809529453f4e26c856a9f8b3f4c18d8fc5208206b479654a594561d1c52a46118c221b9a7e9c091012642347e981ad1e85528e34782a4a943221c3ff508f90e217827eac091012a024c7a2908f035a3f52a4fc97b074629424b8ca1b074625c27edc09101263d747ed54958056036c0b5817901ba3fae1da83be9ebb52547f581ab1eb942563a2892e9fb73f6c84a542d8dde50b2a4ed3450f59526e04b8093250f137c2b543218df20b6c1a182fb250e0c82a4cc7451305525e39b83c09fb73f6c0d68f48a92b069c0d48f1ca927016c05b54918d7a1b0c284548f841e0844373548d811a0aac96c548b893e0f2420e931f08a1522603481f70e99521e25183c90c0e1072a42c11324fd520e23184690ae6288aa40c08f094221a2a3fc1e106fa066aa3ec65904f951ee2598428a8f3080c13d49d189be506a4dac5bb0bcd26964da89a507d627424dac3ed07ce26d2a3bc46f08da3c7a994d329082d51d601d846f014151ce2a68448a8e301740a6546f8c52091a3b9d2690ee6028234ec65d0d3951b604a82c101d951ae07d8076a8d3042c0898f0ea8cf1d443b1527f80ce49faa32c28904d707ec13554638ba21c3c3735461872a1a5405782a48f8b0aac16587c504d5517e15581f9050e09b2a2ec4a70bfa1062a2dc1df024205caa2cc51328af12c4214544b8956512a7e7cfcf0a263f2a940c1cd2502056aa2ac37d23f5514e2958400a8a30eac1738380a89f16e42f153fd899213b2952c87710d529262dc92a4827f04fc1854a438aee1ce2511c4df0acd054608d819a8297054400f814a92074ff45218a490e8e288c29e8902a89b165c231544b87aa1092a24c86f1109507634586ba8813507423c43ff87fe008c204544780b611fca22c3cf0801510e3f582f8a8832174a1fc83108f14f2e22e93caa87b0b848f2543b908a21b42f086c309d5155e2c78556a873136427e54378e2214a2a1ac71106710c3e1c98229061d50ce42384f0a863211c275542f910e199aa16c3930e711f2e44087caa8570fe42fc5429a44e4b5aa13c71102ce0ce2a12c275070d508e2e48678a84315cc22e8564a83f15d4a0d541d910220b2a0dc1950acd5066045808f27ee132ca0bc85b108e13b2a0ac5cd0b9600daa09c4d90ac950461c78738a81f1e94a06c1350361502e3e98290a81309d433d540784ea0e02a02c83110b9500e16c836ca803080c13e53ff811e02349fd53fd8e8a29229fdc5bb0ccd4fe61ae8720a7ef132c2aa53f585820df496747a388ee20c43d153f380d2207c40d924927e31dec0078236a7df023c2518868a7db15cc2b553eb879a108a9f4c05b01694f9e2328469079e47329f2c0670a0a227c8ef815ca7c71e243b653e1808203ec21e8078a7bf173c33c53dd8af6071a9edc04108624f6620c9329a65201e29ebcfc30c0e3eda9eac56f0af2067400f80b4a7a7013c05a53d18b36137c2b253cf83be04840cd53cd8bfa1a6a988c12705c2066a2e0c1cf267913360ec831b249504ee98882b303f60194046803d2506042c3b087630e9a498c3e1924f24824a3c1378703062e0c6418d85c1255e0da409d87fd099a22329e5c4df0ade16542b253898d0a4e229e4c19b033e04a42b2533b8bae4cea9e3c61f0c4a1b9a9e2c57f0e710f661ec83d70dcd471e04682b5238d) (q (ReplayFast.packedGroup 6 0xc162168435096e12e425e897301ca03840368e351daa3bbca7085a300da36d4777806f1cee01c475a872912e613642b884fd02fa151427f83051d1615ac4508ee1290e0edc39c548781ca00a471f43058a9201b46da80711d6a009400d85611dd60f2422488291036521c77986b10e720c140db8146a9c301b4216806f086a39dc2a3853f02fa13fc74b8e5d039a042c0ab878b104e53842a487991d16158477594e387921122a70c0e501c2168aa6fc1d3290953760708025033a3e9491a54d78ae6038401293ed091e06e40cd4e358052006c71a8e838ca6101271ac72929ae13dc27d843512e638d24b2c94912ca085c51b4e358dda1ce407080d300da009400d89e3072a0e5c059819b29b638d47278e2f0352393271ad4dd1c6a06ac74154dd835a069c71954db8e92249aa6cc2170bd1535e014801b0d1a17c4201538781424e1c09c4e3f8d1a1a0c23148c980da022404788c91c7e11fc76c4ecd855a3b32a6ac07300da399c2198e5ea7b3005c00393d89d0301cc037806d1d0210cc73c4e9d80e601b474e84331d31526e1c8949aa9a71a2c2fa54d18b721782a67c4c9245d53361ca83c0a99710d421d91789cbb01cc72e8435087640a272ec07300da397c2168e5ca9931d8440b8416a98f00a400d85f10809531638591a586a21c82785c07300da3c2c8d2843f1df13c2e21a84331e15530e3498738a96b223c3b0823310d14f6e1e293daa6a74d4c17c54ad853e513a72ac025003605241cd814c8f7701bc0368e4b00e2394c07180e1004a009c1ca838b072e0edc13d819b1cb63954726831b0f751e3e11d878f02b9291e18289b1872e051a4c0c70906ba487a4b9c657296a0d7ca5689b112e61d1c4c049b181c2039429a85a529861c8438394c51362105452354c5940e1d1c4fe4a47948e1d1c51049b193861d1c4d854c380e601c4037918521020c5c8a254b591f21d1c48754ad8e161c82a4dc575032a070aa4cc38d0e7147061cd91c0a8a315d439c5445a7824b5aa21c07300e24f462e38632a6b31c049a4922ea6371d9c40e8435262e105a8eac6750cee18b28c8c2ad116d1d663ac8236a2ef0a0c13e82e722cf0e3c1c1513983be430628d90bd82ee05b2855c2bb046d424625f9077a6b220ea824c20708493f9e25984249fb70b1498d4fc981b2035c3574fc788fe3f161e784608f8f011415b81f905161d4c3e3826c8abf157c91a4fa5872247027c0c54d03193d2603381db25b13cf62708f3987ba1b9a798c2b304753cb60da8150943715cc22a93d08f33074c08981a70f311d56303865d0ea928460db81509417221c42e4a0191021f824fdc38b28a1176e3f087eb0eae22c42ed871a93d316ec2df8d1693c71c9c1c58738935b135c4d0c7110dcd264e1f589918b76178235fc6bf0d82482a4c7c57b0b69262e26f8565289614a24c3c3e90c8217824bfc3eb287525de39a873312df07140e18057016d254e31e85b90bc211d44a8c83310e524fe2fb85f500c2511249ac5870a9d24762dd886b1227220433048df873a1a5405882a491b7016c05d48d3a24a44bc32e9136918b16ec3fbc5e3053f510c43a422384460a7a1a3d3ef003104ce92880788033234c00c9091133904be8a98fa30512459a00cc8d311b6235c4bf8019243e25bca4a80df01ba036c384870712ee260c8ea898f132e0ed44d08a1113321abc34c8a1b062a464200cc8d30032263c29a88de8033234c46d899312de1c1400c83970122024c0df81c5025a15fc2ba898b132213249fe85851086213c285401991a6006429d88de8033234c46d891312de13fc46b897f0e2a24d4a4a80df01ba036c017802b003a262c2118019029e0e4ca5640198122025400c8f0d1f8e0a247e4401989fe264c46280df01b6025c0488087012a024c0998135025e254c1c9830b0dca006404e81ab130e4fb44c8859f0b0a412200ccf331e6e3cc479d8f3d03f60f2400c87f7068d236e29e88de91a7236c48e893f213e254429e88d292a3235c4bf909f0a6e25424c1c097012a1b549c249518056007429e8149292a037406d89ac927f247484f88db12a2235c4a6892b11b2525406e80db012e024404a809313be02744c18269149e4e244f1893f142d278e51d89df01ba036c048802f003a3f4c4fa8407076a29541f683a31f49260ea4a80dd01b6024404a8f7f1e660c541da8f80927f06147968f47062a0ed47a4491d92a2529446b94c1123924be09684ec923b280449788d712fe236ca4a893f1fa614b44c1891c927f24bc46b893f123a2736384921e927f280449788d712fe236ca4a80dd01b600ac00e893f130614d40a489ad876a3f124c1c0df01b6024c4fd859f215524fe46b897f292a0244017801d130625dc49f89e90e4226b44f189cd013a0f9c2008a0a93c715cc4f14a0b9e723e6c18b8f78940324bc04b8091005e0074049858314163f4c4c185691fce24fc500891d13d215cc20089cd135a02741f384b91f5d282e46b892f243e1c244fd8a010b0e282a497cfdb125d3f9e04b80930aea15a27edc397296925fe06e802d048e3f6c4b8c7070e4124be27f88db11ae525406f80dd01b600b4049897f0b3e3f9c3838247076a28448248a1b074625c40c2892e943745dc83b83172271284685e8a110b12286a85ec5850b1e28c2855c1852093430482483172155) (ReplayFast.packedGroup 6 0x141e27f806d00e2394c0378e4b1b4639643948029003623e42ca852b0b66393c73181011cba535424c9453298e537439c8e4d11420edc72d43058206395a0ffc06d1cca01b40388e5300de392c72c80e51c9e398c72e94d5093210cc21681010e3e0c1420a85010a0e07fc5038a030112023c0458e2f1cc239342b08fc6940f01b40388e53055a395a0ffc06d1cb21c7c0388e5303ee07fc0fe8e5110d6229c2f985e50e3628da501c1cd116d07f60ff81fd0ead0c165018745140d045e03685a9059a0c1408b8e62903b207440d91dd0ef600340ab41178b520c14166811700da01cc77b49b1804a006c39c942d13613a4e34b86390d69045e1668305022e3c2c4b9806d204a3a4c7839027885e3bb2523ca470e71409603682571d553c2e166830500da3b6a08bc30512e6045c0368f0b02fa3a52808c5c70bed045e18281168c13009400d814d02921bbc8e0411780da0b347828edb12e63a4c0be8eed078a013421788c31da601bc0368e7d039a01c475d81f701fe404408ac2ad00c61de48c887510c12181408a81170eae229c38d890aa02301c40368ebb055a01bc73e80e501c2018c0638413093e08dc77f87b90ea2044c74885610b4522ee04588ba8f6b0ae492a43058f6a0c144b9817d1fbf242c4b2c745121d1ed616687b512ca3f3e21b903e92cb0b3431ac073206918c631a86d50c611ed61668073206a0c141668029003610c47e7902b1fbe13dc3da840312ca3f8e12b8ffe92cb1ca44b989490e920d544b249498d2a478a3dac071201225cc2ec83f90be63ffc01f81f712920a1410c87b50fb2405c07d82ad05952526069801b016e3c944a4828d202d25263a489489fbf10c48158071201201bc7e689730052006c013853f080a1e1c27f8ff30bb23ffc07c81cd007e223c0fb87610ec61e243d9815b112e086480b831b02260a1414390271fc651548084fcf8052006c37686eb080a3772770c1cd21190c16166901f12e63b841828f0a9dc325cc29f84fb1dc13eee7dd843d0862461a7ddd179086e45fa770c073059a28468c1843122f90c16166872900e201bc01480250036009c27f852f060a10c421b8e17231a44c483990e522fa463c28a850d01f2073420287870bb217b488986e7007e223c0fb87610ec61e243d9889702b6086c089831106360bcc85f82f106f645d23c3c02900364d3225ec01108390c160399182836f0384012801b036e28441c6814e859b1ca44b9807300e201bc0368029004a006c01384bd060a1e1c7098ed7225a41c48c2843f2996461c166901d09f614fc20284ff0a2a143487185d90bda17cc0e686e7222200fc44781f70ec21d8c3c487b3112e056c10d811306220c6c17990bb05e20dec8b942cd8f0e01cc182806f20e201c489684b9097a25cc0858ee10ec21d8c3b487890ede493c93b84cd22e63eec7ce806f00e641c4085806d1dae00f40968071225a034c00d9163055a0b3414280b3034a04e427481810a8d3eee03680731dae00f401380a1112206ac14290bb28aa454414491629dc301b4039939b1dad1e1e182807300de40943c38fcb20ae42023c3cfcf12e612f41828ee1204a14fc21f872901ca038403987871cba40dc81c8fef09e613dc2cf8fbb00e63fbc7ef888f04ae3fea7efc1cd25d93eee37680e100e600940d28fbb1e4206a47ef8561033643241c59082a1931a342474fbb81c2034c012801b016a02cc23f848727da50440cd47879f9e25cc25e84b9060a3b8429f84e9087603840698073004a006c01e810b20ae43cc8cb84f309ee42647dd8787034a069c05a90c908fe15940ce478780e201cc8a2803d02721e1c3b3928322e142660d69386a0af3f3c4b984b9060a409429f86ed0e520394070859f09b215c427e9057273a420e014801b201e100a82bd0570e92276a82bc73509b215c427e80d30036415c841847f01660e3ca6b508380e6123c2b094db20eb41d484c81ab1ec141d60d681a71e99415e39a839129ae158423f81bea04b05f47e789730a89403e37594b69f9f13fc770843b060a12dc25e807300de00a400d94e129ce14bc7e78405201d3f3e7e784ff087601cc037900f9cba41e401e810b201e43aa7e7c4ff087e01cc0378fcf210640e401e810b201e43d27e7c4ff0e5201cc038806f1f9e417c86a9007007a042c807d30d112d3f3e2f985ed0dd61764039806f004a009c8078fcf209a420482b803d0a2a14340fb888f0dce1d843b187690f2a1ecc93b821b05e6409483a832305e20d8c1bd818920894096039806f254e41aa807c6eb0bb213fc03994e9201e0a1481280730ec21d8c3c487b302ae0014009810b04323fea807c073201e1d84812c88f27363fea807c07300c6009c3c4815702b600340858113063621a47ef90250566515480754e980e6009401380c903b2074c0e690e9219e426487985150a1a4ef4373831106f60d5c17854e792e63c2aa21c6450e1a510aa72c45d0cf153864b9817d1e171d244854f0386360ae49404ee180e60c1403685b11d311e660fb9190860b10d421984b7097201b41828edf1e163b8427f80e501c21e642d14e9d8052006c346868b08051e66219843500da25cc2168ef11d26399c7408f0b0f323a72749c17d09f6151a3ccc1cd0a92042c3cc81571d261e2c2b0882729c63c0a770c0e501c2169271ad31f0891)))) (q (q (ReplayFast.packedGroup 6 0x3e403b8761102e1e240ad8897001a0054a5a841c836f013410d830900da160c21a8e591d2a16b42da806d0e5201bc73a850503b6129484381fd13fa1ce440381b70a6a3a24513811302ae1d143c988670b25086e0268073203a460c87185ad00da01cc76b821b21c50c2639481fd009a01cc014801b0e6613dc20085790ae611f4a6e89ed0612460c8c090bb0a9a28342d690e293db01b439487330052006c27b840103fa15cca6e847d0af23b6c76c8e890a9a28342d68e9486131ca43998029003613dc20081fd0ae6537423e85810e6e01342c1807300de009421a8437203e41cc8c490bf231e053c282854d0f0e0c244fc86e50db214a24f0c0fb055a21a493f8761000a01da4edce270876387a4e4c1fb116d24f6a5885e891930acc94748078052006c7f947c78af210023aace8d0cdf0e3c0cd466b84ae3a9a304c68f0e71104e15681f7051a201c05184130ee217ae95b823683ff0e5415341fd8052006c37686eb0809045e27d8608809b045c0ff806d0052006c0fe804d0e523c1476e842d02fa4204777404d83fe396c08b81fd140601c4037806d0b66013421685eb02fa14e43948eb11cea36c476a8e95210e1ce40db8e8902263b34216806d1daa00a400d840108d623240388eb11dbe1e1c75181f7020201bc73a81cd093249fc20a88b68bd701b4014801b0cd617ac39490811da919ae038806d0052006c39490811d69182618086088bd717ac08a802500361ca452345eb893201b41808ef10bd63b1415986b1290e3bcc3aa8eea8bd7038c013868f0d0609f2180c4fb210d0456012801b0dde1bb40a6404d9cb616cc0ff811700da009400d87291b763b6c0be8a4703fa045c03681ff1cb63b6c5018f07060213ec77683c50a5601bc73e8e9b039a1c7c0be80711d76038c01385eb0d2a1a1c13e82571d923b4c755808d03f60a1c07f804d022a104449e45eb83fa045c03681ff1cb63b6c5018f07060213ec77683c509ea1c7c0be806f1cfa16cc07280d300c600a400d85eb1392051418380b51d56391c04489db1dfe15842318e910cb219ac33781131e121f1c76449db88e223924e4c06d004a006c0a389c913b615840da8eff08e2391a4edc0e501a600a42b589770d12118a4e4c9db0e8a27822f5c11700da07fc72d81fd1db6280c78383010a56039407085a6860301b438f817d1b761ca42d98025003639540a685430e720c0428a850d210e1b9c77685eb0d1a26964d289c907d227b2501c06d0052006c219842f1dda1ca48128eda83fb045c0ff807300da00a400d87291dee3b5c0be81fd0872420477448fd89fe169a280d4910c1507f6036811700e607fc76b817d1cca3bea08bce5b03fe045c0fe85010a7214dc7ef4501886210ec1f0807300de009400d8a1120fe05f40a6814921e20c1c0d280f9039a3a0c88f41fd8e52396c0ff811700e601c403780630052006c78585b3210603e40fe817d0a72140420290870dd61ce40db821b230641cc85f9131086e022c089918f0f0e444c01f81f7111e1d843c4874d081a225a10dc029003610142ec80f900e601c40378025086a10fc8389187225a07343c39111007e07dc44787630ece1ecc3d7821b03da0bcc9b541fd83fe1ca40398029003607f48408501a99645f20fec1ff1cb6045c78590830b661ca4012801b20f21bb4295853709f623c4523890b0dee230c07c807300e201bc47e919520f644f421b8415082214048ce871b114e07f450182bb0d62467a47ec6f7086a10fc38d88a9114e21b442794910bc21a2c47e507981f21ca4039806f004a006c72a814d02921bbc18381a50e72421c864843520f2423488b50c981f201bc83d9119211b073474150878052006c20286910801420e39480730052006c82b902521ca10d48715057a1d610d48764f0b8e5200a400d8f0b21de415c840c4fb1fe710147f98400a0af05f4873502589f61014200817d1fe71a443044f0b80e601bc012801b01f23c2c8cb9185210213ec0be81cd029a052418381a51d064482785c435086e03e403780250036466c8c69087235613ec0be81cd0f0e052489181a51d074e0c4474e5b822e25cc283c507144d28de1ce8940945b01cc0368a271dae05f42a28a2d0ca63bea516c63f146d141e3a28a2c83ff01cc0368029003607fc72f90351cba10fc81c88a10a0e045c47c811703fe01cc0368e5f206a10fc81c901d0e3e141c51388cd087603f472e8071200e018c741852f07f227f472d8a1c9d0701cc0368e5f087e40e472e802900363a0a283c1ff00e601b472f9035087e40e407e8e5d00de3f2c08b8fef039a3c2c29c87870a0e3fea785c07320724074732c71f1fbd396e37b871b1152229c436884f292214242f284d109a600fc0fb9467111d395e039806d1cbe10fc81c8e5d1ca300a400d88a18ca6100a0ffc1ff086a10dc81f81ff022e228421a901f1c9b0d6c47c48a183fe10c421a811700de3f3480f902b0e3e3fcc07c81cd1fbe14e43c38fff0a0f223c3b387af03e107fe0ff85070a6225ca283c1ff00da01c47298e65022e141c2998a271142399c3008a378c822884a218a1c9143045c0368e6503fe141c29988cd09fe01c4729806f1c96368c39480e301c2018c014801b140e398c72e84990a5e101428685151c9e17b437381cd02023c0c94094851cb60c44726837b0769) (ReplayFast.packedGroup 6 0x1340d68397087919be29c8fde887b033c46785390a6614f448b8919124e132437b850910a2215442288af0e3610f48f944f9859a247a1b9c4f906e6033c02680730cde4c64863437380e619ac1b98fb90cdf0b3472644f9809a04b4039806f00da460c0c082cd11f10dce02681ad0cd613e40e680cf01f200f4070807300e2009433782cd22860e5c0cd837706e645648c982b324a919be0e680f90b1513e6026807300de41fc79d82cd09f119ae07080d3004a006c0dc866f016513e6071807300de009c0d6891f07220e7413d894120ce0a2483543b7a5d64a0a067c07300da013476b80cf1d3213e477b85a900da01cc0378e79039a042c0ab878d0f5a36dc39480e101a6006c08081ed076e06940d681a71c863a3405a80b327aa472a27cc06d00e601bc73c804d019e3a640e6810b02ae1e343d68ef702020b340f681a5035a13e472142cd8b5a0b3227cc06d00e601bc73c81cd0216055c3c8927701a6006c059828500e201cc0368eb71d9e0ab41674413835a104a23ec08d03f61d42209c0f301410f8e014801b0aee1f1a067c3e300da01cc77b80cf0b5213fc76b804d1d3204041db84130aee013403680731dae033c2d48e991dee04041db8db70e521ce434688e51d3a521c774846d1de9104e03680731b6e1ca42a184130e3e15e448790870e710f8e0678539009a01b40398ed707c6033a1dbc06d00e601bc73c81cd021601c475b847d03da1eb43c684cd076e3b8a23ec07300da13e21f1c06d00e63a6423e868d07c61aea27cc1ad0ea6390a1f1c06d00e636dc394847d0d1a15e439c846b00de39e40e68ef70b52042c0388eb700c613e477484930ea60f8c0fb866a8ea70384069807300da009400d81a5034e1d5405943e3809604040f687ad0f621e14420813909860f8c063875289f311ac080806d00e601bc73c81cd0f0e3a9c02484f91c861b760d687aa89f311ac080806d00e601bc73c81cd00e23adc031847f1dea3b3c0478497100d11f603680730052006c2008ee9121e194c4d2441391d601cc03680290036239420083e71dd10c1602180f32131045e37084fc819f01b40398ed7019e01cc036835b1dad033e27f835d0a89013608b80cf00e601b43dd80cf022e243c23e86dd009a160c039807100de01b4031830502fa1c7c2a3854509f2104c27a89f90a521b4c38689b112023bf47748eb71dee12a415d81010b5a23345168a1d07d24d42480c0cf022e11f4487830502fa1c7c27c804d0b0601cc03786dd0a8a151c27a85290da61c344d889f900e201b4480842d0b5a3ad4779860714412406038806d1d763c2430389009363039407186af0d0626c24fcc07300da3a5c74d842d1d31243e039806d11423ba477b84391df5228631a8ef1085a3c1a403c2ad26a11b7608b80cf00e601b436e87bb9dae3b542168eda8dbb033c08b86dd009a160c2da46dd804a006c2bb857b08fa05f40a446db80de01b473b842d1cf918d6219902688fb01b472e8e62860b01b4012801b0dde1bb46d1817d0299045e0398071022e0c1421d914308fa0c1421e843b022e1ca40678073230640d44ed91a302fa1c7c27c89b08b270c6c44a458ba70601da27cc025003613e40a4857b0a8d11f6182843b022e162c23e86348b170c1421d80cf00e6284223ec305087a10ec08b807323461c7c0be83050876045c02687330b0601cc037806320fe45bc2da81db0a8a230c47c84ff13c2162c4874307851a028a182c117019e013403991792052465421f830500e645e48cc871f205205f42c1830709fe150c27c85b4860f160c012801b11e214ac4c78148860b01cc8ca817d20ae16b447c43018b8e17d210dc59110ce1e4a0adc3111181045e21a8431019e01cc815811702fa284208bc117086a10c40678e6522f9045e21b8431009a1294067807300e201bc0318fbb205e41f489f817d03b6141446189e122d9033e014801b02b6033c08b840109f6086c18084351f9d0c06014801b080213ec39484f703fa3a743dd8738843700a400d88a1022f056c026858300e601bc014802500360c1427d830102fa10140a68307022e17dc38f854304361b7436985288437056c10d8304882701bc03681d103b639aa08bc17d0db6045a182c305019e013403784130a0a3f32209c305009a033c252815b00e201bc23e8437207e3f3480481db08263c9423f903b202e023c03189e0882711ac80b80f1007601c4804806308263f8a23ec06d1cc50c1602680cf094a01b421a83050b5a393a182c06d08fa281c0378e4b03b611ac031830526a111f6044808f1c5e11fc73040cf809a01cc23e9035019e16b47f740cf80e601b472f843f2072201c0378fcb03b6126c07e80630052006c06785930f0221044fc840308d6130a4fcc5f31ff622cc7f740cf80e601b472f843f20723fbc72b807300de3f2c0368e5f100e076c07e858300c611ac2b980cf1e4211fc8198565290213643b08787111e3fea067c07300de3f2c40381db00c60224067901493db07dc11a480780e201cc80382ad2029164e07280730112023c7908fc7206511f6394815b09f605f4403430981c2009491a83910339086e0be8116836f21343f582fe82b701cc036815b09f6396480e8435203d056e036804d00e201bc031821b094a06dc76d9073226210dc0ed8505231e1e1c88990e5007e)) (q (ReplayFast.packedGroup 6 0x223c3b1876f0f6604ec10c93631e7d038e03180e30462033c026812d00de01b4014801b02aa38c40d682cd081a39f420084f909ee071a166c04d046201bc03681551c6206b403180e3025a07f427c8e7c83fb16040e3415580da08c40378da500c61ca4067840d1cfa0c749468e511d01018e11880cf00c60f8421886da80c70554071806f00da08c4067804d03fa39ac73b8e7d00da08c403780711cde0554067804d09323a04166810104ae39b402481f71ce60ab41ac8e310cd6018c734839d034e247a1acc2cd009a06b41468a3709f107f6037803d086a10dc844825720b2413c07c888f0ec21d8c3b7906d24c601bc038906103ee0ab411b840f02763cfc335904701160434a44413b835a04ea098c06f03fa379a071c06f00da08c40aa80cf009a00a400d840d082239f474081311ce60d642f88403090e1a5412b8e3101c639b21acc2310e52033c20681fd07c6478c1188411019e10340fe83e300de01b43948e7d02aa3a0402681311ce601c473782571cda07dc39c804902060ab424c80631c62038e14688d480c7038c069806f00da018c00d866b016e39a423f810d1cf639ac1e481cb24b9038e071806f00da009c0468089011639c47188e6905320ddc13d41319d0216a4037806d0052006c29c85331cd610043c3846b1cda39cc036806f00e239bc0fb804909320ab41ac9263099a04c21acc1010f9104c60319263046e17ec20a83cb11961d341ac813106e510460678231081a01bc0aa804d01c601c4014801b004e00f421a84372112418438f904f01f2104429c840508021e1c2ec846b20b207dc44787610ec620343b787b30826086479f8285288e41b48428287093e0f24225947d20d1104611880cf00de10d4485906d118608c403780cf086a01c483084372112013401e815500c60ab4941876104ae498c82c81f7277a08dc37c840f0c0a1c6c3a688a90222043c44d440d80de1b6c218843520f508c60678073046210442189057019e10442188435046201c489e804d00c610348b547518afa13f22e2c6cf0d9614a2208c23108220554067806d0b8a242c38f88a0846310440aa8e6504611b7626584ea8463104406786dd0ea214dc296823112e51d4684386ba8dbb104448585c5882225922c5c6450d75134602186dc899b103c11b44858f622104261447d8b5207c21b8c56103390a561b88294888f1434373443d8112023c7be441186b60552206c1cd01f2042c94182ad0ec24acc3c49263112e105420893f08797279420a89f086e7256c20a896082ab05540368edb019e1264026806f1cea04b403181811d2a230c0e68101059a496403680711d9a3ac20aac15501f203ec86e431d8052006c242875282ab013401e815500ed08c628288f082ab01b4026812d00de060446187610f121d8c0678435007a01c403190e520e644c40aa81cd0216055c206841104621d4218cc1db061314140ab4231846221a209dc28d013d033e039813b21be0134039806f02764134085807121aa033c070802525060ab43b087c30f1213348748309034a0c647b0907528fe066c86c836328c90c6602680cf027601cc18481a500e24354941876924ee0ab407d80d30036499a184c07300de4134085812d00e2435494187610f12133487487630f66493c3b7803d027213a4878807100e6435407d80e301a600a400d8027087610fc82b90f50f0e100420290cf08d617640fb80a104323d841428287090a02cc86c827b28aa0a6e1c881c282770134067807300e201bc07c813b0536073482f907f20d60b3494187670f5e07ca14dc0cf009a03e401e807300e201bc1849183228641fc8b7810b05364a0a184c0cf009a03e401e858b059b16a4166429b8b161d843b185a90f12493c44b813909fe13a42a083610a7d09ae07c80768277033c02680f901a601cc037801b034a06b40d3813b20fe3ee486381cd01660a1401280e103360d8c037807320fe01c48a1916f06e64a0c92a876123261f0ca3f826b22b104ee02681ad034a033c07c807301a601c4037801b08760c2409d905f1e7602cc142906b06e64c4c941413b804a0694070804d019e10ec184819d035a0a6c03980d300e2006c09d8f7b227602d4243807300e21ca43aa8e010e7104ee0e6804d0216069401280cf08760c240d381ad01f200f40398063087a3e4c1b99283112a49543b08763063a0c647d3878928fe225c7c2808d027611f443484d1088e17141e547558052006c2b9875389ee1002337c573091d10f614d80cf087a034c00d80b501661a540708025033a15cc039872908fe276c39c443d81a6006c05a80b30d2a0384012819d0ae61ca424481fd0e710dce0398025055a0ae4159916928fe452a184c1a7034a03e403980d300e201bc031801b20ea429c82290c3016a073423f90c5011e125c85b9283055a48f214dc0cf009a01cc069807100de006c39b83730b6a10f433781a5034e1d4c21d843f061241d485390c3016a02cc23f82990536431485890a3011e125c82282b311651d4e0398fb90cd6431a337c3730b52033c02680f9007a01cc037866f20fe07342c5466f819e01341b987370b6a10f42d480f9007a01cc037843b087e0c2403b87670f5e07b40e681cb20890c2639a80730052006c184866b0ac23e747d58fbd23a2100438f866e887b1cdc1b985b50b06) (q (ReplayFast.packedGroup 6 0x193421248cf811202340478f870d1e0c74205843d011e022433693d712061934318466d8d1e022c044808f1e9e02347c3873511e219b23e5c46508c613643d5c3cf09f902f634587c711aa1a3c06187cb08d61ccc05e8011001e000c044808d0f56233c47284af09563e247c78f85121e3d9449c8e3b086a01e43b0881724c651740318f8d049a3dd2487c089011a3e247c58f590b6a16b44a18217143d2396061808d01121ccc3e387cb08d6235434787ab119e1a2c231803500460f3c1ea822d1f063e147b28089011a243c7c448cf8116022418e88e501d612bc255827d04fe00d41088467032a159c7a18f551e9a1b5c46748e588ca118c01a83db28360a023d5c7ab0f8e030c46a8089011a3e2c3e5846b1f1224cc0118463095e12ac7c288e51c76014c0288f651e2e0bdc49b8f7e9267030c044808d1f121f1c46a868f01163d147c587cb08d624cc25784ab1f0a239471d89391eca24dc7bf82f71e2e046c0bd81469273096435c493784b61ae2472c0bd000610d44728078926702240468f890d161f1c2318035079e0f541168f831f0a3d94487c42d136e085c49b48e5817a0224046876b108222947ac47ab8f8e1a3c3e5846b0f5623360108023115f09f407584628f571f1c34787ab119a0b0c45748cd8f9611ac13e803508c612bc457c735253a1ae23d5c7c70d1e1f2c235873511ca09f401a84670e6623542da87c70d1e0c7406187cb08d6022401880350406118c25784ab0f563db47ab8f691c6e3dbc21a85ad13651eae34580c30f8e1f2c39987ab09b222bc27e8147118705f412e48af88d6100a3d5c46b017a031c0628089080e230c7bc8fb51c823ebc7d584350eb3181c3ac40c38f8e235445780c30e6616d4466868f011e0224046868b0f5645748ad90db0b5a250c42a8a1e8f57035c18e890e8187233434787cb0e6a1ccc345846b016e013c05c81a5017a000c061808f011a1eac8ae8ec721b601dc3b387af0b5e07b23d5c46b016e008413e828105820b0c23580b9016e013c02c80570f56524c35c893309fa1b9447883828f5706940478ea91ffa44543d590d09267023c044808d0c9a240c2df88c30812199a48bc1950ad122be3e388d50f9611ac399891701b21194231803500460f3c1ed85670d1e23ac05d81b509fa1f1c3e5846b01761a2c11688ae922f1f2c23587330d1e524c05c80b70042008c02c891708ce118c075827d115d24c639a8733124f065448fc5670dca4792457c7cb0e66023434588af1186441488185b5219a16b450f83ed13d5230e46189b707ce27ba461c217118522be045808f0112023423c90af105a20d40ca87f90fa6246445748cd8f96023c044808d11992466045808d2805245e01180572872119a475c0d701b209f401a846291ab1f1c3e5808f0112023446a88cd919a1a2c519821705221f44419847907d226ea46ac7c711aa23ac046808f01123e1c3e5868f08d602f400180c5229a245c082915b21b63b1c48c88db26be455248cc0030186069499e4917811202340478f870006030c05c80b7034a013c86d933d1d8d23ae46a868f063a23ac06b890f84fa09fc01a82030e6a022c0478089121e23c47a7490f81b21cd4045808f020a23c485482610c9a1ac44818425219523c61be83bc91d71f1c347831d11aa1a2c00780c5011e0224475843d1f2a243c10188f1045a09f47e0805300c20b0c7228fad1f864f842ff9250921f0224047808b1e9e078c04388f104c201b435c890b896a240616180ec91e30224047868b011a193435889031f8616fc34c866711161f4c45948eb8f9611ac39a80b7004209f4472c2c1077923563e387cb0d1e11ac39a80bd000603140458089011a12b42318465006a008c1e783dd07aa158446a8f45215e42c405b8105216642b4743842d0ec923560458089063a0a0413e80d705820b0c05b83831eaa3d347a186d9119f181c31b8902919b1a3c4a348cb852211e43e9883491870fb449d48b3811202344a788a1147922be044808d132a24cc450c217052122560ca840e8f971a2c3e5868d13a51f2e34687ca90ab4ffc10b8807a816222a3e5c68f0112023449c8683042e276414887cb27fd1f2617383368f8f1a0c4b1868b12be4ffc4448833011e0224346895708f21a3c498808d11161f4c3e385df05211f1e345895f0d06258c9ff888510de16ec34689570bc20fa44aa47bb8dc618ca3d9c5c90d0a17da3d5c03d0b811e1e170838d07051d669ec87588eab12d40f485a28ea707ec798471f87da26d236dc13507da3772335c7010dee1bf46ce460999e60fa469046059a820fb468f455f8252157a2f8c06d020a474a27cc177268113360fb82b90469121e08293d288232eec1f68ba6881f13642b3440d83c605421f1c5d3006d0f2e5538a9906862c0a1dbc3c708da11221b9c3b5071647921acc6171fcd0c7610491f8859b0ae418988c084631a1c2ea845b0cf108662bd839d0c11055601e946a8263080412340e384ea0a82069c05b0165033e02a808480c7181c855404d80de01b411880cf009a39ac21a806f209d0136031806f0462033c026807101c600f421a80d308d604c48308f3f08260edc836413181a604c418e840c826310c40988729251a1032069c0f9086e10d401e806f01a601c4014801b081a418484484030bb217cc82c906d03ee) (ReplayFast.packedGroup 6 0x34343a38d1c835f099c4f18f7b0d9e377c6ea8de51b7e4fec2b3806b094a0224445818306fa1e9c0d78ddb0b5e03cc0e8873f05721d2a7bdc38b0e4e4dd44f18bc51a363dd604e8dbe881310246188c2f26ea15bc96d4409888610249ba856f182e4fec444883317e20fb423c809d1ecb2df43a38b7497e32fec3a38bf0982f309c3a38c1688132dec612840917f10e9e336831d04ce3b7c2218f65026a0e9c3a48745179e34947ba8d8a91670e2c17383ab0705202638787c8874f04d413387490e8a3de49fd888511161f9443787a70fa6391c45983a70ade2f0468a82170e3d0e9e1b189e30d9e377c6ea8de51b7e159c03584a503060df40d78ddb03a203cc1d382b910113de65e38d811a3a3dd62b7809d1b7e278a7b2d2e11eca1d145fd8c27081302741f6840927f53d965bb8b7107da4fec442886f1ec326447acc6390d753d562dd83ed27f6085ca2485e6900f085c04e880727f5274e7a68463006a274c13e4f4d895e484a457c031006622ba76cc8cd1db23d0e1ee83cf0ca617d276cc463040e08441018ed5880217e2726c6390d7109c676c8e4d04e23b5279fd4b105f93b561c78ed49e7721cc43a87eb10961b1e36382fc9e6309143194ed59cb60a841528059016a035c76a46c78d8e13ba785c84b09e13c2638f88f192a211e2138ced904e2485c1c78e5b08c60f6c77f856f11e13bfe4f88ef78e8e1d246a44271a42e09c2744c7471b1109c613886db8ca61aea138ced91c9a09c472d84630066008c1e7814f0db6364c6cf8c2f1a462da41f68747026a377477b8d888db71d243a28d8b1b2a30c46928b6b0db63bda138c38f04e215bc77b86cf11e323c42b3427184e609c476c8e4d1cb6118c0198023079e053c77f8f051d1204d4783cb6d0e8e2d72744c463079e099c2218f071afe344c6c685bb27f60fb4442902d0e7e1cec811903106f24cc41be83db0e4e159c744872f18e20b5c37f888d099235543868f3c9e0f1d1c6cb8d2727f60fb4a1988849e0b30cc3a38c1c9dff09cc138826708861d243a28c1f1a2a2d7c6c083ed026a4fec6ee88851d9e1f942ad8e471d1231ca77dc5c70c8a17da77bc56f1d9d3bce27381990acd254e25c89529de3192c7414e818c963a0258ac4b908e92c465888b151ddb0fb48f949f996222c6458a83ed13f1395e5888b1907da395a775c72705ce518a76fc3d50956118a726c575032a393276dc9e51db63b664f28ed89dbb060c2a94edb871e1c9c15082a51cb6120498084690da200cc1c3838103c2067276cc57308aa0e3c39391e30da20e041d68ed5a57a1ada769c39f14191e7e3cf93f69d9f1c9ca084c39a5ae0bec16b8c389cfb1a6473e4ecd90de26d23d5c097006e051c3d54e5d80460f3c72e4e9d910a21bc4c84e5d89fa14ec08d81469cab18f42dc8e5493cb279472e8e9d0d6d3b2639d854e9d8b00cc011814c81cb221c9fd4029805203942344ebb8af24dd2754c4ef1d47212c4394e9d895e0b0c141803508d13a6e0ef812103393a5e45487e3108a0bec74ac6c709d93a468d7921127f93a261d591768603191c1804e7d8b1e39f2741c70727f13a06383862c9cfb10548d34e798fca0bfa73ac13514d524d626589349cdb138c3734e6589964fdc90884ea9caf16ec72b85e09cc7138c0b494369cc3040c984479f8f3e503272fd42f10b939761c782710e4e396c234802907b60f741e788f11cba0a9c249872f0d6e1aec72f83790dce18549984e5f8d760e3c9904e5d9cb61c9c04b80af090203b48f183af0da2459a72dc4af0d6d3966a01922725a5395ea2486669cab105430546698b7e1a643344e51826a4ff2727c3eb23e539362b386cf0e4a5042725c5bb1135391e1a18fd694c31fac7eb422b845617e2523c2d7146f22344424a33a5a230c2516c0672501289e09a8a60836f06dc2784a21980a1d146014a1184120afc1414a0d872a0ef2503c0310335280e08d814e93fb194c2fb49f98b76199c26494311109279622a89e493e334dc3a28d3893df1d145af49eb8e8a307a4f2c6b70d76276e161864d0d5d27663a28a9893a70b0c35b49d18de61be45eb49bb81fa42424dbc1d5238d26c60ea92b8827703fc09d44d181e613424d6c0fd2635254e1f48952934b076c9f24965894e4f324b1c1d9275117c604885f081c71a240714307808a0c1a31ac4370c6925860eb8f8092b71bb44d6495781ee4dea2abc4cf0aad251e07b93b2914b0404452494381fe4a9a451c49f1145227e035889e922f15d448b48958ae222521dbc497076d0e6e0f18370827f0e6c09f44138086104a4a0c5791fa924ee0f28fda9273048489c4937858e51ba499c57513a10c3e1aa830e912303c4448490f8e4a1c9c977819e91cb1a14a11455f83c6157a14ac2c1052923563399200919f0afc8de47c78d1e1a0c346866d0f8e036405c80b71262008c23347c78d1e1a0c346866d08ca118c4988023017519b647588cd016d02f634180bc8187016411640bd8186022c044808f017a3d3c0468f8711aa3efc3e3868f0d160c7421e866d01d609f413f820306fa3dac7d488cf011e022435886a909663f0448186011f6d19b646a80c3017a19b4345868f011602240478f4f011a3e1c7df87c7006a008c13e9455045a0b0c7d48f6b119f3f0c3a08a3d042e253a336c089011e233c7db866d0d72))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc2dd8de5042e372c9ba856f0ab631648f282d70db237e44428fb89bf31f9443782f90bc60d0431c87209b971c9c1c58de50e8e3c2404e89fb124e316c77f82d70ade1ce47d786610e76372c6fc8fbd80b202ea7d7c8850fca3e0691b82f89e1333fc7d78cfa9bcb2eac7d78e5698df34f47d78d3097fb104422182711dbe06bc50e8b071a022eb469f809d042e332c1f488f113692c1e6028c030e8e1ba47c18bfc943b1c9c38a8eff0e8a27ec1c5856f180a2eb469f8c5d0e7216ec10b82d70df20d0c36886cb0d9a0be41c087e70fc20e7c43888870fda0c7c2f18661045e17fc34b86371a8510460d78927082228745b5874516d21ba43a38f8316b528767c08271035e249c2088a1d0e4e110c6378b070716379478485bb042e1c7c7ddc86b11023ee63308f7b8d2e1ada784c9ef1f5e2d826f2c9f91f5e2cfa583c727161a2c3c3a38fb7160d31be493874513f62c3c5a08b631656085c16b8343173b0a7c38f4b1785ae0d0c17c4a1d963e1c9c3a28b1d0e8e3edc58b49278aea0e444934411882228743758f4308c612bc48f8b9d1b3e1d1c4f1856f1b112e7637587450e923e0c6c54a1d84e206bc2088f09026a1c9c2218f7b173a3ee404e8de50e8e27ec1c58fbb042e0fb441a84790ade20bc63787e514393eee6c98faf1af9379609a8de49f731c9c5e78bcd0e8e2ef47dbc38b1f5f15bc9ba4b9d9efa2e746914f3987b63ce27bdc1350e8a34946f2cd9513f60fb46f24f0998621d143a38c2f18362e763748f8288233e0420849d397a21d1c5df491f8ca21aca457c6450d7111de10a8efa882322bc09a81af1dbe09c4221891f082211dc3a389d30e6e15bc2ad838523ca0e7c16a86d90dc60b9c5ce809d1e1235fc63586ff1f5a0bec3f387e1110e1fb47aa831f1af608bc3258632973b1d1c3a58f7b042e1f9c43889b507d632ea4e9c271035e22bc23b84110886247c09a872713a60274784883507ce0e2c9ba8cea93a706bc76f872708862e742dd821713f60e2c4f193750d961b3462a82d705fa1f9c43888870bc63d54330863913a6347a5cec7271f3a346a23bc411088609c40d788af123e04d45ce87370ade156c8f282d50db20b9c7d3809d1e1236047c482fb0fce1fa441887a508ee16c40d94f8986823e227d3cd1d1ef2085c3f38871136a3e3e1f58cc2973b10442218271035e22bc48f8b9d013a3c247498d96973b3a4c6934411888609c40d788af123e04d45ce8fa70e6e15bc2ad91e505aa1b647c78747177e10445dd85bb1f5a0bec3f388710bc218e49fc4f8f97a22f1c1f68f8f1f5b0d0490f4fa784e206bc4578443123e2e7409a87271f4e0fb44fd838b26ea3ea65c282d7246e3e3e7c782fa9f4f1c9c5e28f9d87164dd2749c6e913c520d609a8479105e20d442387a709de503426381830acd2e765d28ba30e8e1ba47c18b9c923f04d43a487451f2a3a4c04e8f091b0215bc48f4f09842e0fb4784491f826a27ec1c58c77123e391c0c1940f0fd13a4e68e89fb0b76085c7bc87e710e2221c74985e29f2b1d1409a8bc7174a27ec1f68b871c8e3e3e78587e89f13487c6cb48af915e3e067a18f8108c53e0e2b789e29f0312bc7bac6530d653d562df86990cc122be1388443115e15bc60b8bf10b760fb47aa8f64915f22bc138872708860e2c9ba8c2517f22dec2dd83ed1eab027423c882f105a21bc44085e11d273a4c3304ed9813a11e259dc74913d5274e34b862c915f09c422188070b761d145be8bfb013a0fb423c882f10de261c5f648078e8a309a336c66d072206540e246318d9e1ce20d7c1af100e1c9c457863107162d245a3874726ea15bc5a148af8e8a18c45a44807835e09c44578ed904ce110c1d388071676274c6a24b578e8e34d259dc2670e4e110c59d93fb11161f4c1c58b5726ea15bc72b821705220274680874719f5395e5d68747174d2d5e5d58cff042e02741484b3b93a634f2403c44304e2099c4578ed9035e0e9c4e98c02874f0e9c40388cb8e8a351a403c7451a022eb44038d3e874f1d1460241af84e222bc76c82670e4e110c1c581af0c620e9c4658b6916d64dd42b788d58e8e2d6a465c63107161c9c46588d526ea15bc4f785bb27f6221443789f907da3d642f049f996821d1c59d49ef96c61d1c5ab48d5967e2d847aa8b0c91970e2c3938b1d163e4dd42b78747162d0e9e31881af04e222bc76c831d1dbe0e9c3a28b6a8c6315d4204c19513c61b3c2b343a784ce110c1d384090ade15d42d7c74913dd10264f186cf0ace06543a28b0f16823d545b143a784ce0e9c2ba89f91632395c31c863b163618c438688d50c650e9e4f186cf0d961b342b381951632395c31c863b0c662c6a0d7c38b04e222bc76c88cd0cda23ac18e82671dbe1c9c22181a5029e0e9c2048135035e3dd42b7855b0b5e22cc7be83ed1bca1d1c5de8217013a232a6f2cbcf1bca0274a1f87e69efb34443a38d249eeb0e2c393937513c62f347ba8d229bcb2f3c6f28c7e9ec31fac17e41af826a099c22181af0ade156c45985af27f622143f2886f1ef60fb47b04f7b9ef21d1c6268de517393de65d28c571bcb085c50ec2d705f91e8e68987471a4d16be04b84430e9616bc3a38a1d17760274793873f0e763c7479583ad075e12bc07645af9ef22f1c04e8f270b5e16ac3d181b29a1b365c3a38d7e8e97) (ReplayFast.packedGroup 6 0x2d0c29e8a5c874f156c0d780e508860e9c32185bb105a085c417809d124e0fa46648ccb0e8e331429e8aba90ff221c58848358a0a3c9a417c68d1a0233fc3a38cfb0a7a2b2a416c68f1cae2eac29e8a748c871a2c69f8d3d0e8e34c429e8ad4874f156c07281af0d1a1a2c347873508861d1469f8bad0b76085c1d389fb18ba0b5c1a18faf05f219843f3869710e239342f143a784ce0e9a2adc1af0d1e1a3433680e50d161f1c2218b7317de30045898c0517fe02742dd83ff17c20fa423c8fb1105a1cec489441184ce4fea072c1af0d1a1a3c221866d01ca10445b5874516d21d1c5ad853d14cd1046346873307ca1044321855b1a4a3df43a28d230a7a2b32321c68d0d161ccc68c809d106a0f9c67444118d1e2f3c3a28747179a2ef429e8a7e87cb30c43a28747185e306c29e8a9481cb06bc347868d0cda110c41780e508220f942dd821707da1c7c466886b10e621d4440883310961fac33084750d2e1b1c43f87471eaa190c4f4853d243629924f4cb591f72289c383835f0e4121fe73a86430a7a2d7c25c8b368c871ccc2da8f0687cb06bc347868d0cda1a2c1f28b6313de1d145b0853d14c50f96208882f01ca06bc347868d0cda3b7c3e38733088604d404e883507ca0f9c4f487450e8e27e45848a610bf6192c383872106be052c7908f271e52129420c864310fe207a530c68b14c2339c62285bf0df63d5416b88850a6222342648cd094c31a2c66f49f98d1633aa4f4c1af0e6620bc07284110886027441a83e70d1633b2498c7991e291046072882f035e1a3c346866d0d16104459e8b410b76085c3a289f9167e2c245988b2107d60b5c37f89b510d61d5c26485311671104641780e5035e1a3c346868b088604d449889e9042e23341f584111de21d146604a3789921d5a208c68d0d1e28dc5848c3f197e0b5c2088f54946f1d143468d1f1eaa39e444249e9826a110c3a587451a362c2462782d70dfe29ec4f4864b0e0e1c84276834114c221324f4c9e9146e345a53dc4c90a623412498c68d0d16347410b8f8f119b04d479d89b48ac721ac43a88810fd64fec6e58f7881cb20bc0d7868f0d1a19b446680e5161e1d147788b0c81cb24c453d83ed0b7606bc347868d0cda20bc46687331de6521c3968443026a03943a28563160a50cc44286610d2e486a582c1350d1e1cd47d440e5888606bc3998931105e1a3c346866d119a3bcc34594870e5a158c5c380e51de22f42072c1351f2a391c13380e50fcd29ee0d7868f0d1a19b441788cd174a1d147788ba2926306bc347868b178e1d143a38bc5177614f453d48cd8d1e110c46685bb12620fb45b78b0b161e3d54442886f0bc218f45824b6f87da110c09a8b0707da16ec2f0863928662214588c6610d2e1ae2584c2e713f60eac3858351063a0cda583cf0b10e524c6346868f17422e947aa888510de37945c648cd8d1a1a2c3478b9f178e2c245e181351eaa22144238b9507ce13c2417c1af0d1e1a3433687c7088624c4466882f163e1d147788b1c905f110c0d7868f0f8e1a2c346866d126223345838b1107da16ec04e8479105e20b443788810e3e4fec330828716321cd454c8b1b86b60f02588c4430f8e23343468bfb0e8a3bc45fc4b07984e1d147788c24919b1a3446685bb160e0fb45b78b1f16363d54442888910de211c41985e11f9e18e49fc870916212dbe1f685bb013a11e4417882d10de220438f93fb0cc20a1c6fc8b198e763e5a583c8cd0d1a2fec5fa8f55110a21bc6f28bde919b1a343458bf3184e308458c8f55013a22244198be68ac71c3c3938097116627ec2b188cd291e3bac01b4931835e1a3c346868b08862ddc5b88b7d07da24c47db87451d062dea498c68f0d162ddc2dd8b0716f21984442886f0bc218f45b7466d8e6619b44984fcf8b7e3f3c1f685e108f218ec04e8b1c9f9f1a347e6cbfb0e8a2fe25f3c47907ce2f9a7dbc64b0e8a2dea7cec5bb042e1984a248fb684e30b5c3818756835f09c40d785730b6a1c9c7ce8efe9f8f0b5c17c4fc3a9620bfa138c1af0ae609c4798c6eb13c528de51b8f5488131c3c7984271835e15cc13884090b6a3a4c783c5af1e0d3ee62dd86390c96178c5ac886b11023d527dbc5bb1f073d642f14271835e15cc1388f831d2615cc6cf87470b6a36227c1c7450e9216d46c54e95863a1f2273cc7e5108e3a5417e427184e206bc7c185731f6e3ee473c8fc3042e16d42b98e93026a3f1c3a38c7105ae0bf43f38871136a3f2e1f58ce29f8f320416b82fd0fce21c44da83eb19f13f0e2da8e9313a539e609a84431f86085c4f189fb07561b2c133831d27f61f2444283411cf13f0e5fe85b513a53ee62b98e930b6a34327dbc1350ae6110c3a287491f6e16ec7dc82170d6e1a5c33088850fca21bc17f8fc18e32178a7dcc5730b6a2f027dbc5b51b013e0e2b98f090ae61c9c1c593750b6a3c12784c7450e9216d460f4df9985a2fb46f2c63d1325372e13389fa98df0a2c9fd4bfd8e16195c8d24b07a4e62df250ecc1f0d323062493c47912a2179a2adc3ed013a20d2208c8850fca0bf20d7c1af124e1c9c208855b16921d143a38b471f6e2d0a2adc4110ab6351c39387450e8e35141c593750ade34d22adc4110ab61bac7a18463095e247c7c18efe8ab710440d78edf04e21c9c2218a1d160e2ff43a389fb0716)) (q (ReplayFast.packedGroup 6 0x1a2c59ccaf70a72343256ac88b11121e9c4198ad490f71bf42dd86991eaa105431e888510f6182a585c44317a2349c6cb8217013a16ec49383e919f123c60728895161623c4589c745163d23c658580e50ae21bb44f1868b0886201c3a285bb0d1a1a3c5fd8b7d013a2fb41f488f1130d2c2e0728b0b0e8a22542d7853914d52c2e07285710dda278c346868b0d1e110c3a28b0b0a722c4a2b1c5630bc52c4e57c8ad116262a0a598d1bb0e352c4e2dd8b11813a085c49383e915912c2e2b886ed13c61a34345868f0886190c2dd87491a2a2f0404e8217124e2c261f48ce4843f173410f85f6960b1a2c2e386450be92b667e189b495ab027423c81b1159b0f8409684fc94cf36347aa8d84874f15c426c81af80c2017427e40e581ca06bc533882d16ae351a072c0e508ce0e9c565c68b1e850e9e0d78a67074e039423383dd07b6008c01a8465095e03ac8f6822d159a351454a8e81048e2b2a566ca67035e232a533cacd2432299a566ca6701ca47b4232846701d612bc01a802307b60f747408a95048e247c530822d1597195c1ae825e923f1a2c48f4a958dd21c9c173870b0dcd299e0d780e514ce1bac34589e314f615e477f4a7b8d163d0c2334a67835e299c4168efe94cf06bc072846508ce03ac06c84af006a00cc0118a61045a09f405b8a2114ce352469e8cff1756085c77f898f168e02747b7873b1ee5299e25789fb1442036453080b7045a03a43a28eff1a5e34fc6808bad18ba263c2dd821705ae0d0c37c819d16920be404e87e11e823dbc2a5875694c31a3c35b4a5d943a2642523c4c907d6264c50ed4bb10e523561f688cc901f13246a643a781ca11943478e5a835f0e9c39985b5035d1c2629485428b5720c4443871f18de11e20d7c3a70d1e0394346846501d6119c01a80230d1608b41e783dd095e47b422188d51d0206bc53d8a950b563df43a38b0907da2ef46c18247042e43e488e8607222d16ae3a38d7c835f03941d3868d08ce0f7423284af23da2354740868f01d600d413e80230d1608b41e787c7088616ac0d787470e122c244078217143a0fb488e873b223528766878cbb0d320fac88e47098e8e35946bd8b09099616fc37d8f55148e31aa0d7c1af10d61d1c60b8f6517e228741f6871f22ae0a2c7da45ab8d1a119c1ee8465095e47b4740868f01d600d4011868b045a0f3c3e387350e66110c3ae87091612091c489821714ba0fb488b911b2232447487c85ab0c0e361a52ecfa7025a04d40e38b408e131c545848709025a04d40e38b6291ab19b41d3868f01ca1a3423280eb08ce00d413e868b14ba27943a2874713f634343d189d31ad231c42dd83ed042e132c16b86ff11a918b6326862c94bb11940758467006a09f4011822d079e279432189fb14ba36346938bd107da085c88d85ab223129762dd8749178235ac68a8c73042e132c1f682d70df2235692689b48c87365c2adc7491b010e9e07283a70c86299a1d3ca6701ca297407283a714ce1ba42ad8acb11aa27e45304acb8dd247b42218b6b13f2119423384af07ba3a0453d4a959846306c5fb8c2912a62fa253dcd951b1634946cd895319ed299e2ad83a714ce29ec3a2898f16d129ee4c78b6a94cf19b41d3d217074d298e1f584ea94c33d342324a5d9e8611a4257891e93f31c9c7d2491397822e645e58953174906be9078881035d1d7660f8c2717f630b44a98bec874f039448980e50eba0e9c4fc4a3399f2289e3a38ce293f327942218f7b13f2274c7ce8d0c93f31d143a48d811f3a2f024f4c5ab0e7636324f2cb3b1e091d760728e5b0eba119249ac061080920be1f6943a90130914404475d9db6279446f455b81ca244c2ad466da5921d14744455ba42e156a1d3c82d074d156e072855b0cda06945198135105e1d143a38bcd1b263624416846508ce1d74691482f8ab603943368a33026a06946ca8bcf1b3e1d246c5882d08ca119c692875d81b200cc01183cf07da027405c814f1e3d190e7a6882d08c9156e07289130c8619b4416882f0ab61d7490b8934901f1d1c5da8b831776132c16b86ff0b76203c446888710b63b2433049358e8e274c68682171f9623323aec0e5034a190c336882d105e156c09a8443126a2c244f487090b76085c46683eb0eba1a5c257866108d2221401a803300461f94116814f05fa40047ff82d70b5631ca3aec6b30c7233743ae85e28e13110c6c08d6f18ee3a4426582d71ab61c247c4920a93d3110c5dc8bc1178e2e1c2658e910b760b5c5d987091f5a13b435f94b8926b04d46bc89d31a1a085c2dd8f830ebb132c3ae8872905f156c072866d074e20b441789139e86396c234482f8e921d146c08bc1042e23341f58ce48cdb06940728edb074d156e0d280e50ab6190c76d86b70e4e110c34b84af08d20f6c1ee8f430cda16ec33088851112217c4168f050dd22c24417874717a6303437f84cb0a9e22342c782d5180e1c24373482f982a307c8d78c0b0a6a2a62416c5790b6919b61c587270cda3aec60b466d9e0a30942bc8f308c8703941d3455b81ca1d143a48c1f074e15e478443a79cb611920d7cf55181e24d460c40e581ca06bc346868b0f8e1a3c336855b074e2ea46a38cfd168a34ec04e87450e8e351469a853d07fe331c0a58ad907d23c7a1d3c1af0d1e1a3433680e5074e2d243a28747168e) (q (ReplayFast.packedGroup 6 0x30fc662c4111a4d2f7e61f8d1317062f7c38f4cbf8d1a124a637c2e10722065444e91ea98db2ea477f4b59a5c612fa2d5c85b10ba21bc2d5430d85c22d6c6c491e5113a099c1868667025a22144238b5898d720343b64c5f9d3a2fda627c103253d177e16b83430eae52f42ed88a705f2177c38d4c4585ae0d0c9a94c43842e2ec261fc68d13f130a69e084ee96df2dbc3f0492f925e070a611c21707da1c7c60d8872984352c44da4c1b90961b72606cc0d1b15305e75189b488eb501423a4a1d943a1c7a607d4b909dd218e3be88630b2130366b58d15082234e2578c39100622bc2603c2d70e0a2232600c3eb1a012ffe2c3858915bd2fde2dd866297eb15d40ca8391283e15ac3fb8b4297e7085ca6c82910fa621d25f8c21711892fbe256859e9417282c3304be989de3a8c4c84be78c7a513a5f0c2171f8d104622283ed0dba39944248183110e10448f24bdfa41e21aa5e1c3ed0dba2ef675185e888ef2ea423b82e124712eee6b5874516ad2d7e010803116bd2ed60e181c5175f015c0a64ba9872248125d0c701173f1324a5e4b9581b216925c9c575032a1c9c1d789e312ee036447587bf122d0d5e3a591ae827f0d5c09f4b8d895a1192270c4e10dcd2dce22183e109112dbe907855096bf05340e149ef8df6334a23bc4770aea27ba53cc4ad08c5254e1f391f28f8f0d3ca13458b8d163bea23bc9e50f8e2dbc23b874916ae162c26587470e9219b467c83e712a62ddc275458b8e921e8a23bcb6f0f8e2dcc53c847716b635a46c48d1319c60f9c345844509d62124443858b14cd11de3a28d6b09961d143368c7316be0b5c37c83430dba1a2c421884d0eae1fac2df82f908ee361a5bcc8a90e352dde418884896e71f1c5bb8a7916f219b45ab87a311662dcc2228183069e39941f38ac69707344c5ad8d69236a36225bccef71a6d2dde3e388b303062dbc3a2866d0e9235ac5af8d15088a39925b9c3ab07220eea5b8c4cb23692dbe53c8efe96bf34541f38ce496b735a42658d3696b313bc69b4b4b8c0e46423fbc0db0fed2d0e25685a491c301344704277804e084c13b80ec9683024c0168a7a96671bcc37c86f518f52c665a184fc962b0e7c1df4b1187060e1404a8aca95e3064453d4aef81b2167a56acbb725ce2ec2565c2ed05de00da54ac6f70df2317a53cc57f13df0e444f4c6eb0e4e52da4a9cd2719f2111458a491f8c8e25c23e4c3ab05ce0cfc3e4834f02d9244e319862f10f712cc21147f781ce07a490647c78dd61a444fc47ab875627ec388834d1d29193e32789708ebb0f3c233474b90a6216a316c6f30df231fa14fc6c1053d158e02b80b281cb1c54336402981ca158c29b80e50ac600a429c8b010e8a2bfa2b1c0e50052158c29d8af10e8e2c022b1c66d0053039431685370c5a03943a5802908ca12bc2b187332425158e3a580e50c5a00a4233846523da0f6c29683dd152a12bc740891f079e008c01a84431e9a1a3c29d822d0f561d742dd84fd025a158c3a387c70fee216c44286611eaa1cec6b391ad1aa51fde16b8b3f042e29e22b1c913042e2bd456485631a42182425c91188ac716ec4a9863d0ac51eae60b87ab0e8e337c6a88d7b1cfa35923d5cd6f1ab636446768c771b02161426785bf05ae4d62014c0290dda1a342be89f91e9a11a401a803300460f6c29d87aa8e9703942b888950c5a13642b38e5d1632118c257921b01ca13642b885670c5a2c6429688951cba118c257891f0a763d34347818308861d2c3fb875d8eba1d1c59947f78ae213643fb874713d22b2c5778f5515aa2e4c43d8bae8fef16ec48987f713de2d045b38953166d27be2dd8b1115a11fde68a8b1116bd1d2e3a589ef15f21d1c5dd8ad50fed2cce5f28c1910f6301a565cb4b16b221ec59949e99a06343c43d8cba8fef36047aa8d7a8f8f31b462f887b188518b607287f713ca1f1c58c8465095e298431646438d8a0bf2316c7c71632119c1e783dd07b600d423284af01d6190c8f680e508862b2c13e89e90afe13f40a08d0d0f46274c4fd82170c5a2d6c3a38d9d12a633e25adc5bb18e2299c16b8b3f11092d5e6b487471af127a63e38b1908ce008c5658035045a119406c80b7095e190c68687a31e0e274c04e82171ede3dcc4f48f6c968705042a245d38e1e174c3734b3d8b1e161c6aa46438c8603943fb89e48c5b18b4386854496332c2c0724ad994f61b643164a7ba3ca0e0c160827c8c871f1c07286430fef15dc2da46439616119c01a846501d612bc530827d13f60f3c1ed8a7b0fee15fc27e812d0e8a1d243218d15178231cc10b834316122b62551c34315451fde5858a7b08ca12bc5308467006a03ac13e83dd006603a41c591ed033a22cc8f282d50db218b43a287490c86361c5e08c730b7618ec10b87f696171bb4346857d13c51fde1a187f691e31b8c1c047c781ca1bb422184d90ae222542b3818313c61a3c3e3868b0d1a23c45858c25163a2fe45bd8c330b76027456a93fb0cc22c641f48bea9633249c1438b18961723c4072889516163c1c44a853914d12c2e47880e516161bb42b889e30d1e274c29c8a809617039447885710dda278c347868b0d1a2c2c59e82170b761bb42b889e30d1a110c5a1809d124e1d1c1f48ce3168b14e45634b438f4614e45674b3f8fca21bc17e8acd0bcd2cf62b886ed13c6) (ReplayFast.packedGroup 6 0xa6c09f88cb0c5a1d146188bcf18fe35dc10b82d70686132c2ed4277844e1c7c17782768537089c09f874505360b5436882ef05c20b9c61f8277113a10445c38c6917ae308c62b4411925e132c27585de853704fc3a287f711321c7c44e8411170e31a45eb821705360fac6244411872224bc20884cb09d62fec34686bb0c7229741f58bec925f2ee460a821706860b5c44083eb19b922766028c5d175a0d0c16b8bf10c82332a44cc39106a9177e26585bb17ae177c5fd47f78722286a38fc195125d177e37c94be8bb70be43f485db183513ae2dd85de86170b5c5f8413f844e0e4409f82d50da20bbc17082e7175230fc185827709d61c7c5e68d231aea085c1f686dd146e213238fc5bb0e3e132c3c3829b297a085c5e886ff17091e1e1f687868e3f2edc685821707da166e91b888089d72fe46178bd5182630cc1f685bb09961bfca5e430b844e15ec1c88bab1a8a33fc60182170b7609dc696844519920fa43d58927025a4b1a13bc57b0722065444e8bb4831f133c3ab413f827e063c185813f031e13ac1c885bb04ee0d561aa83c089d704fc0c782270a662b6a1ddc59512650ebe97184c28617089c2998afe84ef089c13b8af10af60e444c785830a2a14cc9498bb50616060c57584cb0aa2216c42386dd07d633e4623859b17d50c2e4fd83ab06150a6e60b86dc831f14c4113413f831e2ea43fb829b075e35846918d9f1aea13241f6858f09d6210c9078551030624bc09f8afe875f089c2bd83910b76287438f83bb08220fb45db8d4d075e304a1ddc3911a16341c5fc82ed0b1e1bf444c8c5507560eec1a78ace8e3f0e4409f8acf08220fb46a684c909d621244388b930e3d28766628d78925f089c2bd839114f62d7c44ed2f307810a6e11383910af6065414d47f7831e2ea46948d4519fe16ec3fb8183032a34b41768445236a216c42e888727f6099c4fd8c5b180e2b6c09f8c028fef089c2bd83910537227453d829b078205f48f58b5e875f132410b8a1c831f089c2bd83af0b6a063c2d384b52445063e1c8818f0fed226660382d710b622642a8884b030624ba48bc6fd0dfe31823e4c0d90b4d0ebe1c8819507060eb41d783911682089c0ca8a7b23fe009c07684550b2e245a3c3c3eb198111de16b83e911010bb626584cf1a51089e113847705da2ea46bf87451b010c365518a9085db1d241138ba908ee3432113cba90cda1f24176830d044e0b9c16a87870e8a2f046398b0b042e0d0c68a8b091103308417c47c9861a1f22176c78705da0c3411382e70da20b545d487451dfe2f046398c3f042e0d0c5ce8d148f0f089c1708ba913c90c363c3830c8f57085c79f89b48f0f1d245d482ed15b20bb42bf85bb044e0b9c16a86e517520e445fa87ab170a2ec45db8705099e223442d8ad50f0e2a023d5c3911752089c16a82e105ce16ec17686e517ea1eac2bf8217167e216c3a38b571ac646bc58584450f451eae2bf8bd518121c1460984cf111a216c9738a970f0f060c9144227844e0c365d4866c844f1eac18688810e8a089c2978af4844f22043a285bb061a1eac3c38a95044e2f0254acba913f622cc13381831aae2eec58584cf1a2a111472f91b4844f089c10b88810b760c343d5878717522a543a28d57177631cc2678c448e77216c44286670cc2099c39d8edd23c9220618687c997520e4458d8af2853f0a7c2f143e38ba20f8a3d5cba90cda16ec1768227061a2bc45d4839111021d1477f8bbb181a2f0461f84cb042e1b2c3e487ab18e6177e37c85de8f930bb46ab86f7188a31cc4fd88b3063a1f22440c5bb05da089c1868ba9032a09dc4598bf5152a131c3a28eff0bbe31ca113cb5b0e8a089a3c3c2771101089e3c3830d044e307a3c3c30d0722307c3778c3f0f0e30325c9c21523d52e0e1f984fc96b70c345d4839105da051460e430d8e920c323e4c18f0f910c365d482ed061a2b663a38a678a5e2c0a186c391061a286e1d592cc861b1d1c50d8ba9061a2bc41c88a671866060c6b192e710b6367c26785bb180e3202533c549113a0e0c8f2859d1ac630cc6cf8bd119020ebc18e8585099e16ec10b82d70e0a05cc87d86c920b61fac18b82f894372ea450d8b5704ef0e445a08195113a29ec8f2831d04ed286e3a38ba905da35e4440c4d917e90c36113830c86170c7419f4227872205160a283550615087610e8227006d0c363a482ed975211dc6868ba9072231b41868b831b1a36245df8c1d0b76085c50d86e50da21b8c17682e718e230fc6378d1316b61c7c0ca85750ad621ac2218edf1102299c330869715b1286e5d48b83177e0c3460e82171b1216ec6c68c6d07222bc450d8b5b18de31c44598183031e2f7c4fd831d172531be16b86ff0d9228de3f58f8094372ea45df82171b1216ec5158d8d0722065450d88b323ca227453d8d1318e20c7413b871f05ae1bfc6aa8a3710d5166e16b86ff111909de1c8819523ca084401a8383075e15d449984df0b3615ac13b923308c52e4e36587ab0f912e0e5d4874707222c6c5814a1b872206548f28a7b04220c741c183af113a2d049198c3f04ee1b3c50d8bf48b571c441a99230861b2ea463683910dde19b44e985bb18de30fc68983ed0f0e2eec222830d030616ac5c1478785c21bbc1c881950f0e2e4c8f24c6f85c22ea433686ef18da0e443a38c6f1af2)))) (q (q (ReplayFast.packedGroup 6 0x3d6c0d38f469fdf28ec4a6821712d13f8e01f80789fbf1ebc3ed4fdb8e8a2be27eac11302ad3f3ea47827a9f9712b42b08fc49deb3be42a68ef49f870d341df41f3a93a07ca7dcc4ad1f893ede14482ab05953ed61e984029f6302745404faf83363ea600f8fa89f5b0b6c1b44f4583c6066a0b8c1e702e10c9e1968327077d1f16046808b1e8907e60fc82870f893ea601984029f4f0734972924a9f4b02341559332902b20543ba4f9d8b8e191c2fb4c2f824230ba7cac051029905be0b8816f01aa4e4a7c7c4ab07aa10aa7c4d3f308323e0e0088f81802e22da7bfc3cf14f13dd63458f749efb12a43504f79872a0ee20e0c68f03813dce22e93ec9edb2be469f85391b013dae09a8fd6853f1af414f4f6581f64c4c03c4f5580c24cdc1164f4d872e2c6a7a1c49709813cfe030822c9e631aa431745d18ba2107c3194f0b895a1182784c73507813c161c583c09e07396c35286789def0ecc1df4229872608a477b4efb869248b277bc349277539b62dd8871110e39b42f14ef380c2305a775d2150aa13b7e08184c09dbb01949824edb8c3a168276ac31724813b2604a82bf01d93aee24f83c9082d3a7608681cb0315084613f827b042219e274ac12107353a460ed936e803701c4036801b004e4e3c12e440f8ae2103a130c22d04c1142e1a7833a89a7042c269850a938719d423141eb81f207ac95a8078935725cc4d5858913853a262bf91fc91f31cd41dc40e18e52038401289e30e720e5c0cd450791f2141a741c6e30daa0cea73ec2d90ead39e616f91ea91f323e432b807100da0d841314e6d97ee085413382a09cbf1a3c35a4e5d871e501a72bc6892811391e0f489e3076937e6161948f22ed37960fb92dd099904ee021813a935b12644d64dcb85624cd2630c68318c134ee3268d3a86ab0e4c1aa47f78aea1fda6cdc691285517c60f485f081c70e3c071430781ea0c1a663c56f198d36560348f029b17019c93d481d892e462a246c0671039122e2468733091536260e68c069b0710ec02080788f7b1ef43b38077000e08da44bc9ad086a477444b8015000a4ca26bec08b29bd35ee029922a998b33141134d77826a4b5a1ccc3990e7135a602f84009ac31a3435d49fd8d1627f26afc0ab054d124604880970921354e04980970ad535465788b5a9a9b057c19d4d3b8d561ae269bc6d70db204aa698c70f048a244a692c105016d3466134937c86731b8c36a83389a2f0e5c3304d0b82ee0cd238fc6f30e3d341631386e69a070e5c9ee4c0d899613ba49fc68b0b9224fc6064cfd8e1e18ca67dc68b0db533a6041810699cf071c0e2811b28e12b8602f814c8e772cf45708d6889c31c44270466b8cd61cea147c269051d331e2ca8a22998b1c9c1c8866098e310546b14c6f8fd622c438d4c6d87ee136c27e4c618d4619ea62ac70d1cd930364078c0c988b3dac8868289220130fe8a490fd051a3dfa60bc097182d0e0e0f483829343137c4d04c3184d20d9a617c1df02d9308e34586451fd1255e02389569843080c1404c1b83be04840b54c17879e00da606c8e50d1617245a08021006a3b52603c10b02ad2ffe160828297eb2e145bd4bdf86760cdc0f2816c977f1b842b547c981aa1f2238fc66b0e3d2d0e5a1856a976b0b243574ba989621092407c5c90d16239433f82031681064e2ba84e70326203c499ca790ad5203e2ba89330ace118c0c9820685db0bb44078d2c973b1c3c57886e6972700f403c4b8597b609a46174b5f8a1a14541024b5b8e2239b25a0c67f0d4e09ea0dcc1b90e710b9617182e5006d2bc61748af096133f2435b4af185d600da4f0c06913c12b862c48d4c95b334542228d6a95ab32cc34c8cae95471c4427182eb0dcd2a56267858f245d29763889230946f059c19a4a1d8dca0cda4fdcbff15ce163c57049bf95da161457249bb8a9a522a13bc277009a1d144e149b18af64dd24c3c11d023e1b9a49ec6890e461ce248bc6f3122d24ce2ba8564925f0b6416b8c36919707ec4d8487f8156071239dc6f51abd19862bd873888ef0eb49d244538d121c8c2bd91e2831f0e7405582a4828b47449f3845323ad04fe1c8813f028a11dc39d86611436063a330c52b044d063e330887f072248dc3a2818f1a4a31fc5e78cf707d20b5c10b8641112b24f417c418f8b76063c62b8c63125e31220c7c5bb0df20b5c4658bb9112a2ecc0c7886a91970b5c37c85bb042e2fc4622864119ae133c66e487f844e14e44ec4661844e15ec1c884d9032a19843fb81c305aa110c096814107820d044ec874515060bec43f87e71a4a33dc4388641119521fe2dd8bf105f618e443f87e68e7724cc09f44778722286c09f89871266089c1c885370a7248dc23b82d515fe2b1c4df8a8088ef0e443308aff0b7626ec23b8ac71502085c4df82d718aa11141f485e710de1cea4dfc21711020fa4567447797a2320467c84771a4d26ee6858bb718ce336c23bc21708ed261e113813f028a14dc29c8a9692671bb461f492f8dee1904598898691970fa4a6c489d8b76261a44cd45b038522565d2898717311fde0ca856a8cc3089c1c884d9032a29ec01a86608e3f1bec6ae46618af62254a26856a8c5b2f2410b8c2a8bbf11b44dd45db879a109a208c5bb0cc10a6e131924704bd051609f839105c2051213bc04d137d04fe3fb889904ee) (ReplayFast.packedGroup 6 0x214459ce9f01ba036c1da87bf87162c6a3ddc6d90f7514a636c85288c6b169426fc56f0ad505260bd814886df0c9451d809509be31841b744df949e295406f80dd003a025401680930c7222cc9f7899d129a09a41aa8fef045a3fec52286af0d3244221b7c7bf14890c9631c94c48137026c192836f17fa29121b7c09b06de18f45fe89c086df2ff451d409b864a137c31c836f013618049fc8a448137037406f80db012a024c04d86af11ae1b8c294c3731d3d026e06e802d048e025c75c849f012238e40498e85012a3abc03580db0c6a3afc2fe8a410cfa1a0434486870dc625144eb83730a52027404d89b71d6514a60498e8501b600ac08681131ca639bc0ba816a86df1b5436c80dd005a091c06d809501260dcc1c4836f11ae14a44bd48d7812e02549c24529948229444cc860107463aca1b7d49501ba00b412380df012a1964357836f0a5218d4300897914960e8c4cb46359d5e197475f45299d861974773436f81ba00b412380971dca39ec75c8fed063625e2192c0dd01b6025404988d7064a1b643878372864b2efc31a832502a6235c26f80dd01b60254049836f0dc21b8c294837317fa173c04b8a55142e293c50285051e0211144ef88d91d310dbe5df8635064a054c46b84df01ba036c00e802d0c7218cc1b786e5065214a41da93ef071a3bc47f7822d140a1414756436f8c72025431988d701ba036c049836e977f235c5df8ef129492efe06e80db012e025404986390ade15ac36b86e10dca18cc1b7c24506e50c962fd84df012e0244017801d064a0dbc7188e7b0c6a15247e98bbf080a39da5dfc3c9093e10bc2388e35083118d626f80df01b600bc00e85a30b4e3adc29584050c6a27021b7c8d70c72145c1b74753835207b21b7c0df01b6025c015809302e616942d3832d0ade2efc67e432591ae025c04a80930c720c947438ec71ce23b2c2a68e72864b235c04b8091012618e47348e73064a3914719854d1c910c9631c88d71ce6137c06d80970056024c1928e8f1e0212940eb836f02d605cc29a8a550b0e14cc515436f8bf6025c0438311065a3ae41598e8d11810c9631c88d71ce6137c06d802b0ea611141b781730e1e0c941968cfd0b9e1c84527436f86de39ce06e80db012e00ac04a80931ce60dcc0b581730a6a1b942b68a169ce7025c049870f064a0cb467e86e10ada1c8450b475389be0f2424f88d70bf6036c0158e731cfe1124414881b256e107420c84ff085e05cc188832d0ea63ad273fc3c9093e17ec06d802b01260dbc0b98e7f0f82208420c842f1d161534777436f8792127c2fd80dd01b600ac04a809309fe107440f92491cfe0dcc1da816b06de05e41e04e7389be17ec73988d70bf6137c06d802f0056007404984051d7a207c9248e7f02d614bc0b94ebd8792127c2fd80db005618e420e84ff02e60c949874e7f86220cb43a98e850a9a3af2739c3c9093e036c017802b003a1124414881b083a13fc0b684051fa614ec50b4e6989be39fc73482ab1ce539ae27d84049cd3025c73d83c9012639a4252854d012238c40438e6b1d821122735c1d7094a01ac415878101e639aa760c0971cf60244718802f003a11ac23884031ced3ade06f80db2406168a746c0f51da1235e46b8e8c9d3f38ec1a34e8d8c723a3274cc74714553a36746870f1c853a3671d8f79003138ee04a80931c75390e12286330dc60cda46bc09501260d3446b8e3b87160e121c6c09501260e34a1e489f913e4c9c4b0470b9c763a7c1468ec089bf1c2c77880931d1a024472184df213e24ac0d48e988e173b5c4c1835d0e15260e51d87bf8c7a270226fca5514761ca406f80db012e00bc00e80931456137c3df85a30ae63f4c4ef840713ea0fb477444df81263a3404b8ef91dea162450b8a0509be15b2385c6390e42037c06e802d13061c2c35782471dfa17fc75b4ed7948a0374016863917fa091c4bc8eb706ba037406d809501261c8476b86d906e60c4c771507fa896123a178c03500660bc26cdc6910be9045e2be83f9022e366a7a2c03309ca4fb47a28564a0fb00dc0cc8b108d2711542cb85648b9b025404b938884571a4c1fe822a844317341108d9aa0f71d145f65079868241d639883c091234bac448506da0da300a6fac22f04b92a7e21a8df4950b2a1454f813514b141ce22b8678a0e3042c0ed8156a0db0fb45fc506b81fa03ec70750698e8a34fa833c47b12a217a2830c6c505f1417e92685e0a0b711fc2034d8381fa360a82cc1351669415e39686ba95e72bcc3a38b0293f72a5c10b8af6937f27ec4df8af4a09f040c954504d85b2411e134836ca08b0e2c1dc503f8dda0e749e250398a2647621edc3db0aba11a2206d3ed081a159281ac39f06cd40ce0109376a063015c05d4225844a1a4c2fb4d519aa200da815c4b5095a4f7a1c1c1e3070540a607d928883df16b40f75027855e47ba812d313111d349637687250ae21ce2027c04f1a49408e1d182db06cd402626794a698c3173c6304f47a0123d1c0d59092a03f046c08f8566a02f15fc27e50158d464f7a804c1ad1e8d287636b8a1ca00f18047c44759894e1d62800c0f100f13ffe16182829ffb194c3d94ffb869a091412f4ff387d217827f6cfed228217f48a34fed8c0217fc8d04fdd9fba06ac0d38f5e9fbb3d2c0d690969eb73f740d48fec9e8f)) (q (ReplayFast.packedGroup 6 0x95478d4ea186220cb49328f0c9d3f06940cd4b3d8e8a2cf274cc1cf055e21a2747c08d056a1dea746d2411e2d3a2e1568f189ce701c46e08dbf111e01dc78980390402010401b83d11e3d39be0358497011e04047398e711e4e3c6471e8e6f1d0f07240e681cb1e1a3c3c0bb8517024205b2739c10100d6125c0478f191c7a39cc3bd8e8583a207340e58f271e1a3c3c73fc1211cf705dc9494e7783ce05b2739ce3d10363aec27f92b71ce6073c0e681cb1e3a3c34787945b06220cb478a89ed1ceb09647894e739c7a01ac0478497020239be4348e6e926351642fd861d126139c604784331e523c6471e8f110202126403581d110d239c271ec2ad1c7939c678884331e523c640808e6f8faa094c97d8f149cd30ab424c806b020612d42578f271e46023c78881d10b5a4962729c1731e1920d69d188349c8b3cac3038e3d84a63c5271dc0fd00f138e608184c487b712b41ed4e3780d21e0445b882b002e11424e4c08d139138d607f8f109c67005c0314e3188363ca43ac8dc784b238ba3acc103057610d43ac4a6d89323c92405c5ff11921f044058dc70cb219747918a6d23d9371e9c58d9b893a3c9213fc5ff055a29ec046808b001e3c5c78791e9046e0df416082850f8209fc4058c458cb21a6a53dc2ad00d222dc96c8799247e07d40fd88651e260a1478b869b052a51548fd865906f229ea536ca6d18373c3c5dfc1cb1e2129b62b08a579e4e164e0e88f1080f73c942fd82ad0266006403a807b0932127424d8f211e563c9c0398f11020e4e8c78e85931e1a148c8ec41338006003c0994965a0723c8a3efc08f092e01ea0fec1c9039a072c7868f0f0242158474a9235072207f220dcdcb0bfa10cc158810309321f643ea87df10362094420945d0836259434f8edf098a0f0c1e485890cb211ac7918a791e4d1d9678c82b1020610d43b28f290fba207c3b4931728b91d961588103086a1d6478a824d1e2600fc3b24a5183ca4da452881771c5d294621a8f2494973c440e58f0f02f2306a520c1fb1482018c7904a4183f60aec12c8f13050e08dc2fd944b1e46197413692990fae0b3c7884a3fa8524b52308c6150c2128d61ce80ab038d284e0a0815092ef1a344bb4a0b93ca04d478349ef9e8e3f624efc5190a1e1b9a4ebca830e8a2a024eac9d3138f1d144dec74917810e1e1c78386937326e414582871e6926e6797828920a5245648a8adc935f149c37349a794ea295c09a8a6c8137133c04d4999933240ec2388f24933311cc2368f22932f03f483b896c9307015c0a7497980b61bac376897892f7017c0a74979879e416a4b6c46d1e851a7697184c0856f0adc34e4945a4fe1234491c015082d0e1e1c381e10701245673a8a98920f1b8c3398372920b132ca0b854e91ef049c0cd48b38d061a9c35a43898dfa27ba1a5c53d0a6a1672192c0350809006619288b3071218e400c87450e920d2c51848e9a4120bf2471c3e11b350e2600c874511ee28fa1c2c097012a024c1c283890e6e1b942b546338d2218ca192c355064a00643a2896c864b0bcc00c802b003a0c947e98915034a051c49188e90d1a18cc47f864111c523de00c8641138d23a600c809511ee23a422289070b9a2412491c0970122024c7b18979213606b47a74915803202440498915037e425248ac32505e60244015801d012649f40a3432585e60064048802b003a024c0a681bf128a0c9449186411229241647f8c610c762412192c945003202544bd8c61064925ee4a280190e2a151c179801d005605340488093037e23bc4bc897b00321c5446c8093137a150c4d38cc7088a26ba4bdc0190e2a024c32085470a8628d446c8cc713aa11145094945803a006438a802f0c72151c2a188d928a62c144a24979812e02440498f631fc1251634585cd01be037435786b48c6715f41fc8490871b1d243a28a3086971a2c2e688d901be0374017801d0d6a1abc2e38b05080214ac6984325864a0064320863b13710c963a28a3e84c3024404a9314845315cc2b4409b888a282c2a740198136529400c802f005600740168ef12091088e14582891fed026e00c80df005e026c2988422813723644ef93ef129a025404d8c61149e006404b8091003a00b484f892b013a088c50b84451f0e371c134899d071a08a42bb89e30d163fbc1168c44845325a44958097012200ac00e89f5029e04d4791422381be00bc0498cc70845026e00c802f003a00b401590488033098400c83250452026c4c18a4480330064130409b8c72026c03a8261069600661c68091012a088c00c434b869614a6122826284c3026c03a86390a524fbc130809b27de14a41a6807501be037400e802d0c72099411685cd0c65098600e802d0e1e09149e8826088f7027423d45299166243431c80dd01b6025404994c50a524fe23ddd4af1fa10dbe7ab908b03563f9204dc09b0b9a0dbc385c0df01ba18ce3578f748813025404982e7070d0dbe1b7809b0c72171c204436f8136173406f897906de2ed47ba436f92f2026c31c87bb06de00644a2863307162534385824907811eee06e80db012a024c3dd83728e17024404a870b12f638dc1438e3c92f70a241458ea092f325e404d46338d16171c38386332022092439049798122025471d94ab00312516125858a86df024404a94aa8137034400e809b06de) (q (ReplayFast.packedGroup 6 0x39bc7918499046601ac036817f02de3c5c72286751f9105fe2568097093208cc035802701da05fc78a86071e560b0c7d28f1682ff009c76482c71e2e3cac0468287189d05be046933282cb123420b40c5a6fe03147948f1907aa3c8c0478f25092e3c4407f8e87126239d2062d37f07aa3c8c04783cd1e3e00bc7888f250916266424b843915723a1c4d18f25046618e40368f1926463c7435c80832745009e0e480271e2a3c9411980c51e22059479381e703d2078c7868f1d1e1e51a415c831b0116362c25b8fa682cb3c9478885ad093608cc0138f1500d207240b28f0d03ca077c78e8f0f0572022c92c41659e4a126c788823302de3c840138f1501d205940f08f1d05720c6c4dd85fb0852512c27f8f23011e28b20b2c0271e2a3a2c787808b28d23c9424d81651c5e08cc0b78f21004e3c540e480e901aa35f46c584ff062e108c78d802326e105960628f25046605bc79080271e2a03a421d843f1e3e3ca42d093eb270217ec30b84ff0a363c9c7958f0d07520aec0098d7d1e3a078478740c59e4a031424b8f2309363c9c0b790391e41031679282331e220b3c7178d951e3a079478681e91e4e16b40f09469004e3c54062817f1e360c5c7d340c5859e38bc792823302ca03140138f15039203549238f130f323c626cacf25046605940628f11004e3c5403481c905721df43d789bb1e1a079c79385ad03e132e601180849377009c78a8f25046603140e482b9265d0316792823302de3c840138f1501d2023c04580c51e463c3c1ea81df03c23c3478e8013111f13fc21142cf9e223c9411982cf1e4e4bd43dac76b0d3f210445243a5908212fa119c1011e2105962fd82331c5e3c440b78f211e4a009c78a80e901aa1094214944b00460f341eb84ff1e46122c042808f28ee05947868d951e3a07840f48f0f0ada3c9c2a68cb8846717ec0b78f21039203a4119842528960f347918f1f011e1a7a119c0271e2a0ae41198f1d074a3b9234fc0411db905be792869f1e1a3c4408081df1e1e022c0e480271e2a01a40f28f1d0572079c793816f1c5e10d43c1416f804e3c540348f250d3e3c3478881010932077c787808b0392079478e82b90ef64adc40d80d502ee1ed4042831100aa05bc78f84ff106b10b49d0469f9e4a12640138f1503923c44080869f0a0a3c9c0f481e31e3a3c3ca3482b90636022c6c547b5804e3c5406a924710691a7e7928f11020212643da8f1d03c23c3c34f8d7c8f6b3c9478884990202225c71780271e2a0ae400986011e523b0c3da43a9894a0ea47904835899a3c4a3dac25b1e350ea625484a11e560ea4791469f804e189e7458f1487530f541ac43a5a4a64bd2184d48f05050b3e0138f150392079c0f48f0d0f6a3c7203bd44b1e45009e78c83a51e36093c41a82cf0f1201dc0e481e503c20c2478694691e420ea40ab8f2b004e24da1d2c2cf0f12189c1d28f208c4f0d0418483be874b0b3c4128077074a17ec3148f2b07523c340f281e71e3a3c9c3a084a905621a7a1d2c0e901ce091c01a8424861307240f281e103d23c34a3483091e4d0b3e03b87610faa0e94717824b1e223c64789862723623c5c1558287059d189e1298f191e2203fc9358f2b01ce17ec11f86290c4e3c844a182d325123c741428f1703ca07840f4827d23aa3c347878f270cb23c8c28289ba874b0e94794824d1e323c4c402c0fb111d0e9678c807701d2039c07d93e125ea223c78f84371e263c84098862927d63cac28d83a91e1901de03b82491ded01de7898f191dd238bc01f8311039203ec03b8761100a1e2477283a51e393b960f281e11dce3c321d2c0fb055e40941d28285050e3b92774c24f1ded3b9678b8363119d25962bb84fc8fbb259479343a987521f7478843a983923c7415e8835049e3c4478c8f1b01fe0c5416887d90faa1e34402926507523c3c3a08ee4906b20d478847dd83c207a47878f27011612a478c82b101fe1f747a44ee7a4ca3c3a772c1e31e4d20d671780f91e3a3c644a187d9106a4acc4478f129cc70b4478c483584920efa405c2b11e310a8e039801901da51b41628f171e2a3c6404681fb054603ec4059190804f082478b82011e2600b40138ee50c52398c41a8f209dcb13fc01a802d004e3b8c79085051e4e041c9d14ee3896610aa768ced11e2d3b5e0f281729da30aac78c4ecb892e0f1c2254ec784a63c6420d8f289d870e7c760c341077d3afe1278f1a8f1f12cc72642a3803218042ff8f2105463caa19ec365031908ee795849d020617ec15480eb09fe0cf4786806703b2004c78a82bf1e2e5234432869f0e823af2009c1d900ce0c6c006877b25624adc009823a801b0034007878e883f040c15482c505823c5478b8e311e2623248f392fc867b107c19e4ebd8a263c9a75cc1cd039e3a16786832d1e39398e04686291e4201ac0778e631c5e3c947888f1909320aac1438e85247d398e3148f210c323ca4077803f086e01e43b492771e32394e15592fc93431d94717479189fe14147294159858a37046df8031024e05643738b5b0e1a091a0acc109006600c404984ff058a01c46e08dbf0c42091c18889a11e2e05643c892771fce398c9d180ef25123c624d0c1e106520b14104837d050619cc4d08b5b24693ade21b8f288f07126c3c14eb583d219d4759c6350b4d3abe32c82829d5b) (ReplayFast.packedGroup 6 0x118c71f855908d6391c7928311093210cc260934f04710dce0158025004e033407680ef02b63c740648f1502423c3c05f8109093e0c847938bbf067b022c4608f8906222942190c0690116075c460877d062249a41da836312c10c3e32c85cf08a23b8c1e48f20857319c43d9417186620dca066c0c91e2a0ccc0668f1703f612540ad806902423c3c045812502a602fc084833d1e4212c425584b31e4e15b47918f2b03ae153432e92d90f0222dc15c879b249220ac2ff924102e23ca4187865518220c846ba433d9e4a032478a8333019a3c5c24a815b1e3a01a40908f0f011602fc0848027067a3cac25a84af1e4e3c8c0eb877d25b249a4924896124820d8c18883b4867b07ec24a81211e1e02fc00f80630c0e1f044e4882103ae12dc79383c9095a3c8a066c1211e1e2efc24a80c91e2a01a40908f0f011602fc00f877d25b21dec3c092692492206c41580cd1e560cf42558f211e4a181c71984b781b2224c9cc8e2e867b0484787808b017e12540648f1500d21df4934878110560334795877b103603640ad8f1d0212007c0188f2305720a0c1b189611e4e12c47908f250c0e0f2498584191c5e29440af808485733c8c7958495011602fc034878110564b64432865911ca05c42a68f2709624efc7904171892a00cc00f8451089a0f1c23584031e3d033624a8109006212cc25a84af1e423c9c791854d12c20f24066415b81923c5403481211e1e022c09180bf021200c41cf81d502b60ccc25b92690572125425984b5095e1e047908f271e4620ac2a6896107920d940b88450857312dc934815b0666048478781d5073e032478a808b024a048c05f8031004e37046df833d0bf64f1c790862b1e2e0ae429386590cea3c9c79184a50a9a38da315c1d5017e042401981fb06ca2724464818d093e1ee42a48f23253211a432c826e8a4f0ae433986750dce1c3431a87da867b12dc934815b0666048478781d5073e032478a81250246042401980310c4e149c3158f230f060ae48eb8f170a920cf2315c03302b6149c3118f2106660484787808b017e07540648f1500d2048c09286270f0220ac1e486af00d2009c6e08dbf0cb211442a487db0dce19cc31547db8a4a169a293c15b06660484787808b017e07540648f1500d200cc09181250c4e1e0441584b724d20e7c08480311b8236fc79387db1e4615344b083651e2e0ae433986590dce11441e48f210a4e3b8a3edcf0f0f061ece23484630ae6159a3c1c0690cb219d4315c8cb1e2d189e6e08dbf0c4e3c9c25284a11e423c8c1d4cee3075226ba313c62314da3c82311c5231dc512de05f83330fb6398a0adc15b066708cc79241718cb20ae478b415b9e56048478781d501923c54034808b017e12dc311877b1036056c27f851b1e42181c7c0841c82b70484787808b017e07540648f1500d2188c96c88650066056c79381710c0e109c79041718e8202fc7be86590665056e0648f1502423c3c04581d50c4600cc9dc8f210c0e056c1668f1a82b7056c0bc817082b7032478a860702423c3c04580bf03aa056a311c123024212a425384a31e4e3c84791851f1f1d12de79580c91e2a01a409085fb096e1b5438683331b3619642fd8f2b1e1e07541cf808b017e00cc00f802500624b643be88650f5e1a843a08f270c4612b481586810e6a1a24588827a8c47075401385a50b5207c4788433382423c3c0ea839f01923c5409180bf00620cca25bc5fb1e56048478781d5073e032478a8125024602fc0188dc11b7e1b9c2e7833385723c5c6cd89c885730a0c8b3827c81930c9c06442b59d8e2682064c125024600c46e08dbf048e032479081598c4618ac37340c9824a048c018824702423c3c05f80c8819b11441b18eae819336fc6e086211e56129c035808b1e223c640e5926c817f0aa415c880b1e5600c431380bf0d46091a05fc2eb0622202c79581591e420ae432c8627019a032405f81090066007c012802b006237046df8f1905560abc78b8f1d0ce619d4196832f0dce3c8c78684dd02520f2478782b51c5e094c12587b31d421e2c4138405089651dc79242b5a4964a5c8ee803f0ece3c4c97a824d1d6d056631384b705d60ad478e832d06663c3401986291dc6138c0ac812a856b0bac15c8627006637046df82bd056a3cac78b86290ce62d6c77144b78c4e00c449b833285730ae4199c80b1e550576199815c8573189c1548109006212dc25984b5095e3c947908f271e461e0c1238311113e0ae478685051d220cce8ef8eba857300c431382a90f06091c6e08dbf02420494199832d1e3a37e415c489f886a39c47174783896e12cc79084af1e460f2425a8f271e4a189c06681090066007c012802b1b8236fc2fd86191e5210cc20c88190f2e1e0c1b18acb12c218840948f0e8f0712dc2fd84af1e4612d479384b31e42189c15481090062009c1418f17056a3c741da893b0622269478644b7855200c425b82831da112de01582a9004a189c019801f1b8236fc56584b70d5e18863108d04896f00cc1b1862705520424013812509ce04a42718f0d08d23c3c79186af0bf618a4790889f0b4e3c9a246ceb509ce169a1d4c4af0ce2520a106c3a91b8236fc105820d13bd0ea601a8426859f07443c142bb839a042400294691d3e4cf215cc2b51e2d05fe78c8f111d0e39d471e85fb1e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2340ac41f983f23c540b082c5002e3c340ed800f1e4214140608f0f0252049c05f8109006237046df8e910f26208419992b1011a023c0088f171e4610741be85fb1422091c33b832f0dcd05861998f1d04aa003c7908109002e3c340b08e910f2620843c681f91e2a076c28280c11e1e049c03380bf00624ac474780111e2e107415f85fb02e2091c79594350e82282212ac161001e3c8408480171e1a3a443c9882103f23c540ed8505017e095478c84171c6a0044958416183f23c5400b8f0d03b6003c7908505017e0c4418a8f191e3638d4127824904aa38bc789803f00f21dac0b08edd104217ec25e425584a2093c79484371c5d07e60fc8f1882e303047878033006202340478f1702e23c8a11bc6751ffd07e671a80171e1a076c0078f210a0a030478780bf006600c409286071e560564046808f1e2e3c8c1618171895e19d4141819908d1056600b8f0d017e076c0078f210a0a042493f4125a7e63e0c20e40cd801e3c8415a8f2481833c9478c8333002e3c340e9808b001e3c8403380bf09324a8a007c0171e1a019c05f8dc11b7e0494060800f1e2a18a479580cd1e1e022c0e9833325b249dc9358f18819b049c0948158801f005c786800f018b0734788400f9e32005c78680c51c5e04942fd80bf021200cc71a800f09661ef48ee8170801f02fc06081250bf6005c78680cd06363c747958e3514f60b4400785eb0fb1031606680171e1a031400b8f0d1e2207340608125019a0c4403380bf1e4a08cc0fc8f150c52092c7958f131e3205bc8278f1701164fd478741f9824a030400b8f0d1e22073479282330bf603346e08dbf062e3c6c12a825b1e323c4c794879904fe022c7958f0f0c4a187c91040c59e3a0c6c18a8ebf1e2903060608e2f018a075e792849b1e4d030606080cb092a04942fd80171e1a02fc0848033084613fc0ab91dd0f7a3c543148d9b1e5505c64478156824b00cc092842482c302fc8d88f17011a3b72092c0171e1a02fc0848495096212ac7938f231e4a076c047823324fe00cc27f8426819b03342588f27002e3c3424a81db1e4a08cc08480bf09563c8c0478d8a819b3c9401984231d7a08cc01984250bf6108c27184ff002e3c3405f81091b8236fc0ed849b2562022c0068f0f1e2a049c0ac40c980f2001c11a4017817e04240198dc11b7e048409181251e1e022c00b817101923cac16482c3058e3c6478e8f171e2a38d41b2806902c2033479086231e4e0ea4791896109424982066c01701923cac1638f15019a0b0c78b81fb017e3c6411b86011e520b2478e924106263c6c0908f0f06ca38d412b81f91e25033600b80c91e560b1c78a806902423c3c1648f1d05863c5c1b281fb1e3238d40b880eb011602fc08480330f724adc94c87970ef609bc0c6849f0cb203320b0c01701923cac1638f1505863c5c0fd8f191c6a0b2478e80eb02423c3c0928123017e37046df85fb278e3c84315879d046d03260648f18819b15242348f228193033479080c91e2a005c07580330486146c21540cd819a38bc03281211e1e38d40b8808b017e129c96c927702b738d493540cd82423c3c00b80c91e2a0b1478e82bf1e2e0d9471a81f904963c4a064ce3502e2005c07581211e1e022c05f803301923c9c25480cd1c5e0584790815b1c6a1e644e48f131e2e0b0478e82cd1d59058671a86070f323c4c7188f24819b05c403481211e1e022c05f92d9249203347908063000e49ba066c01701d6009c9cb803302c2108a064cd9b00d238d40b8801702423c3c0458125024602fc01992d92492033478e817102423c3c04580bf002e03ac019802701923c8430388c1059a0c4478d817926d1033671a80eb01ae0b0413f8f171e5207ec52080631c5e033479041718242306a066c0271b8236fc15185231e52476c21540c98a46108a00bcf1102e23cac6cd81211e1e072c06680171e4200cc064815b8bf61092064c0c91e2a01a40908f0f011602fc0158025004e033407680ef25b221943be926903ae3c8c0b88f2b02b63c74084803311820c441da8363031a15246228468802f075c79181711e5600ac0128027019a03b4077815b1e3a032478a806902423c3c0458125017e04240198607094e3c440e5877d25b20cf446093f3116e49a44328f270f660c4400b8659083a1a842c793610319075e0b88f2b094600ac0128027019a03b4077815b1e3a032478a806902423c3c0458123017e04241878f21064205a428f83b51e4e0d8c0eb926112c10c861878f2102e23cac25184430056009401380cd01da03bc0ad8f1d01923c540908f0f024a02fc0848033085617ec1908eb31e4d0c3e0b88f2b01923c54303837282e300ac0128027019a03b4077815b1e3a032478a806902423c3c0458125024602fc0198dc11b7e114432c84b71e46149c0b886270dce19cc4838f17062205a40fd92410f724adc94c88270ef609bc0c3830e82e303346df8dc1004e0484091812502b63c7422884b71e4600ac01280ed01de3c3c05f8109066205c41da83631e320b443eb879712c23c9c292848c8a4f36fc6e080270242048c092815b1e3a114425b8f230bf64f1c1b98f20896f19c433a81710dcd11460158025004e033407680ef02b63c740648f15024a048c09080bf006637046df8bb50bf64f1c3088f211e520dcc79187b308d2) (ReplayFast.packedGroup 6 0x3c54156800d1c5e38d4013875900c610d424c8f2b017e3c5c04a82c301da01bc78680c5118e01f205fc00f1e2a00347178f190eb23cac2058063017e3c7416480c9018a3c349da8093183503260078f15011a12640068e2f086a3c641568e3500fb019403e40bf801e3c540fd808d0932003471784351e320ab471a806500fa003471784351e32003c78a82ad1c6a02fc11a9263019102fe0ec8f0d001e3c54188831302fd003e0068e2f017e0b1c7958f2502c23c9405f82bf1e2e0aa40758f19001a38bc0078edb1e3e010421d80cc801f02fc78c8f25057e3c5c71a800d1c5e3ca421f812504863c4ca25800e824b00fc03c876924ee394a007c2011e32003471780bf057e3c5c1638f2b01d6037403880091e46197400793e11e3e018401b83cd07a63c8434084370bfa090c67740cd9c6a0034717824d00f23c4c3b4828724f102fe05f8f2481931d8497a40bf80e23c6471a800d1c5e019401380bf1e52006421f80ed092a03243c78f2108363cac0ad84b5095e091c7938f230622056404780cd1e1a0cb49918f1c819b14140ae8ebb000a20843b58170819300347178f291e3238d4004802701923c8431484b1095610847958f271e46091411f817303fa0492064c5fb001a38bc78c8e3508363cac25786ad1e464c2c40f927720520b4c78b8285063902fe0068e2f01923c8405f861903f102fe0648f211e320934789800d1c5e00fc0b8876924ee38d41288e531e2e46c40068e2f017e3c42064cf191c6a003471780650c3a09340668f131e4e00fc24d80c91e560834158824702b2512c791808f24dd032630e8027096603220fec1db1e1907de020816e82ff292c78d4171886a38ea0b7c43b132d032603980ed005e1092063c2b10ef5003678c8f25001a3c5412780c900274dcc1e0400d81923ca40048027001a3c340b7801321823c82009c2ad093210cc3008e391076206c95b9390801b0ab471a80c91e523c440e6800d1e4212642199006801b3c440e682ad00d238d400692a3092e126c3ee400d811e3c8c0458f0f011a3c5c0638f11039a0ab471a91d9289613fc2fd800d00260c449fa8f1c819303247868f250466094c12c825b1e323c547898f1b1c7a0c5c3a789ec81933c940b88f110012009c6e08dbf019207440e781cb1e4e3c7478785230a4a3c847378f23095a07f42b08461246a0dec79e41718012009c85e40c99e32032479081770012009c28d816c81933c447378f230012032478f806d00aa305c24c806b0466009c6e08dbf02ee09640b68f130a3a14447d2948f1e2d05be78880090b5a39ec79340c9893238f40048027085a0f140bb825902da05ac78984ff0622105c40f924913da0c9c78a40639e423c540648f1303ee39a47958063256e1f646e540c9855a01ac11984950012009c7188f2b095e12d47918f27011e0f2444f85931f124b64434877b0c0249243b0881b1e52105c3c883110192371a0adcf2b096a3c9c0358233092a08041048f131e2e0aac2c9816e824b10fc092415983b60774742412580ca023c15884951cc23b74a3b8039079a081a066d381019a144c78f8f8f0082265c79140cd887e3ca430e945881830d4c1df40bf9e323ae41888e350012009c04a8b151e3a0cb419783291e1a39cc3b083ab0f120aec925407b855a38d403285fb0fbe04cc791886900f6127479486171e5500962e485f8802f0f341ac400f804e01c43b49277003203b41638f1902b63caa004c00f1e4229b406080091e5605c41998025002e3c3405f81091e22073493f4009801e3c840048f150c0e0ccc01280171e1a02fc0628124818300940048f15001e3c8400b8f0d017e0ccc0608f2b0c0e004c78e8f19083e3c92060c02500123c5400b8f0d017e042416482c31e3a3c5c0ec831b2655009619980171e1a03140048f15001e3c840668f1d004a0b041648f191e2e3cac04681fb1695009627f8025002e3c340048f15019a3c740078f2102b23c9c03380bf0ef64acc0bf80091e2a030478780171e1a019c05f803113923c5ca2a8285247e3c620bfc601082a4bd47948e2f02fe3c92066c00f1e42005c78684ff00123c5403380bf0636033412a8f2b02e21dec95992b704de180420a8f29099a03246e38f1284df02fc00488c11e29095606680091e2a003c79080bf0c0e2304012c1591e4e030478780250056009c0478f23095a15843e480ec819b056479380c11e1e009c07580cd011e3c8c094c5610b4d03360048f15002e3c3403380bf0ef64adc0668f2b05863a32066c00f1e4202fc3038238801305647938009057e3c5c1638f2b011a02fc78c8e35002e3c3403382c51e3a07643c0882b019a03ac084802711fa49fa066c0c11e1e003c79085490ac2228c791400981823c3c0948127002e3c3405f8109006237046df833300120334795862102e2091c18880c5256105863b28f2080133c9419980c11e1e04a409380171e1a02fc08480311b8236fc0048e2f1e2207340b08f2b0c4205c412383111b1505860078ec71e4100260078f21002e3c3427f8f25066602fc084803102c2031400441f98eca3caa0b0c00f1e4210d40ac8f2701823c3c0198027011e000c7918079095a1584230876b0b3e11ac42085a9097d00260338d8b0f024cb418888210012091c2fd889282b30ccc0608f0f02c207e418893f51e2e)) (q (ReplayFast.packedGroup 6 0x14bc8ec8423096218ac29c853b0e8e35e43a48d6a8e9f1cec6bc45fd827a050c01b455f839617f2223c4470abd0ade25182b68e9711647a2474181ea3eda386c0fb25e91b6e24e8ede8da71a0c78141938062064a358c3971abd1ab624f94e28d4311b4765426f8af209ba349c499106904ce34a81328d0305ec45a46778afa2e0a339c56f0d2519ae34693c28cbb00ec80045d18e1a1742328c1a71d39190e1a78ef68c3b1c5430e46358d1e07fa315c571282518a634293aa8c4f1a0c80a41df81121f120d1c1df034501b60368d7a8c471a0c5a04621892a20720c9c01f03251876379866a8ba70ba42e946158d1a396a303cccd19ba162466c421b8436301a300d1d9091d17fe33c867f096624020fcc56103f117f607987528bf34d0429794468bd7074c7ea41d980ce076496c45ab83ba1d043bf45018b7218ec28045938d1e40fa2afc2270d2a27e22acc70727a2092480845018a0247ca293c1830ad514968ec87768a471a54767451f8d1e478a28ec3972409142e3768a428a03423c42444d78b7218f430544cd8ca21aea25ec13509e112de1ff840500b64742246c5e3296211d2245c05f1cd50dce1b989b91e6511d616c82fc88a316e411a44478d0e27e221bc3ab05ce509a012c6850049107e16d889a883b12642604323808e0fbc40a80a082fb085c43687e30c86178a08ac21710da1f8c83085e281c301f43708f7280e34cec9c2406f883e49c41cb81c7023601bc20e80710dde1bb41e0810702fa3e52038c06f083a0b240f4841f24e20e5c0e3811b24ae024c25a8071076a06541bd85a708ea1c3421b844680e301bc20e841f24e20e5c0e3811b24ae024c1d5855f08ea1c3c21b86e706460f02037c2c903d2107c9388397038e12d4246806f257e16940ca83b500e21ac4070407180e21b442d5811480df107c1cb81c700de11d408a817d078101be16481e9083e49c41cb81c7091a01c403784b50c2a122c368811508a2169c0ca850b0769122e20f9271072e071c2469257091512360f482c9096a160c24694c512e60ed429881950b4d12361cb83c1068209da245c6b10cc111d625a823b176911462998114886f0f8c02881068857126444b4421839a07b220fc5750af61d5220ec1e92746024c938909f0aea4afa20dc5b90e021b22206c2d911290f6626c845d081a13f21e9c63b29590ea6380884f10ee14021ccc19b0342078c2b24373813226e4828828d20c50d961ec842286af299456b8135152506de09a81b6867b016c9ca4333892615cc234848a86431284a39431b82e21264a644317838a015c0e1424186a609041d88a36862b198ca50836686274cc45da8380861f0e543478d2485a7046c0ce42bf80ae02d215ac2b5057e0b4c5338d6285a70afc29d852d15c90afe15a857d057e349c29d8ad0857f0ad415f8cf90a762b2215fc2bf056a15c42bb82d3059a0c3c29d8d791b3a11142c284cf06ae48ba187c4ff15da26fc57e84cf20121d2c91742d389fe0afc15a84f70ae215dc39982cd09720b4c29d830115da26fc57c83e902c10b4e25c8d790b0a05841f48b051b2d0b366c6853b15e90afe15a8d9f0a762c0215ac5770e2a19b42b8857d0aee0ad43a48ad8856b15dc974857d0aee0ad415dc7491a290ad63a485770e660ad46c085bb0c823eec7f942b58e661b6a151c73b1b1909fe34394e484df1b2c369894884af00d413d8281058608c212ac5d700f9094e02380f303521dcc0c5424f8d1e25da104c74904121c6a121c68d236d08fe26b84db1a6108ee39193ac84731a9c9cf423587da1782119c3fb0ea108361ce81c284131bdc3798d6b1a9e14cc576420786920ee2100c68f0d7507f60198023028d018e0318f991ee20a1c7c641f983c62fba0ebc6eb298505fe1cb838b033505be04482ab051248fa0b0c44508ea40220aec68311ca3ed433c415b85b2085c8268269114206ac17e4159826a511427841338e4a15cc092c6ef073103363c28138819715fc58c40c991320602063c6410bd103160f485a4817f1a2413a867e80fb11749d7407b81fe031a03bc3970779018e031914f0516443a031c28d0512441a013c101276d003e1c98efa801b016c60b400986fa51fca2a92350aea28d2003c007001a041a003c0631e4201dc00384b114ad001e0318f21001a38bc78c800f1e2a01dc0038f0d03b23c7403d802703a63c3c049807303b63c9c9d18f2b05463ca4a368f17055a38d405f87610ed2498c93b8ed525fa3c6c12b8f12800f01f479280631e423c640078f15055a00347178009004e05cc18880bf0ec2498c11a8239000e17ec7c793651e4605bc78f40bf80fa3c940318f21001a38bc6c193eb1e3d01f603b80631e4201f478681db1d7901f6031851b1e4101de792807b00c63c8478c800f1e2a0ab40068e2f1c6a01f478f804108763b74099808f0bf601da03ec0631e420f3403e8f17012a3c940318f2100e63c6401380bf084a51b407684231e3a0b0c11d40bf801a38bc0328f191c6a003c78a82ad00c63c842558f2309623c9ca4092a080fb3c9403d80631e423c640078f15055a00347178e3500ca02344e4877b0bf64acc6c18f1f079a3f9c8278f2a80f7075c0318f212702144c78f8f25001a38bc02080cb00c63c8478c800f1e2a125c21d8e3b1e461d8403d8f8e80c73c942058f19001e) (q (ReplayFast.packedGroup 6 0x160c22182150992106c3a1897319e21a5c31b8cf4824b223466d856f0e4a0b6c1d186ef0726090c092823b19822e5c67a82690b76408c18a87fd0d2e21bc7268234911b0b6c37f818509964b0c3fe8801111a217c2dc85bb27ee33c44a48cf495731fe49be484589d60e5c58d8ac68fdf132c61492d689d713ac55c83430e8a1fba275c74515722b6464484eb15e24ba23f7c35517d913ae9748ced09d60e7c1c88ac889d7332c16d8b370df221143f788a9063e1c6c11786390c7633cc2758533159113ae6658cd70a86132458d835b077e0d5412f829517da31842758cf6908b1f8c3fd88451ed63eb45f6818516321bbc1c98cdd19ae1c94776824319852c660c18185198e3372588c74525d12c063a28af18a722b2256cc7451e9a2b2256bc39f00ed2b2e30385870b1e333a55cc745189129ee3a28cec8c6f18dc9ef47998f3229e2536d48f050125ce17c88c50fce18e444389731cbd299e2dd87fd0ffe21bc3e788870bce228423886668a4f110c2934a6586b6533252bc6ed1d110e461ad83be809b164c376857f07220132528c18516dd292e13493fa825704ac119803694873cdc82a828b20c92906520846f08da3e6a520d17b08e63e7a51bc2ab224928b676687fc9447288c5f5423f8dc208fa511c217172d268e0f081c2903f268c52d46c59636150a16ac5e70d8a0b5200dc01b103d1f6e00d87da89c3006c27045d78036175a2ffc01b0bfd01c600d807087c7006c1f14239803608e2006c01b0019282600d8ef293db006c5ce49c9803641f24e1c01b282926fe00d8c1688ef006c23b42e580360b924ddc01b15e1087600d821c9373006c56549af803651b24d5c01b274503b600d80ec806f006c01b44dd803613724d2c57b0722086411d813e934704d454349a187da0b524ccc4c90e0216e4a5e499786b6150a31bd1d90c6d1e6e6608cd519e22cd438085b90f35262e10b848c92ef4f242b449738d2e1042417c82f16f1258610b8135244a212442688710fd60bf417f86c51f8125262218626928b0e7c1b4493b80363dcc0cc942108ba1a0c1be80710cfa4e8c054866e91e309d447880be926f02ec46d805709f924c625b91f4922f33243c38cea9217110c76c490791c21b9a480c2ef05c2051a470c01b267520a695988289197416466448c98ae64be2463c57308ba1a1ca1085692386139c0cd48c18d1a473245bc37d033d22be08c816c8a0f0f141f742778d1a1f12026c23b044d006e0268341299a0d5400d404d84ee2604470853d009a26ac283489b8ae250e2089c1131135228e24c8416913f1524230489b8a92062a44cc5951315225e1ce80b1112b1a54153488f83a207b2092c68f02491e762dc879c8f770fac5cf415b90d621d43fc87d30fd6056a1bfc6e706fe3f3a15ac2c10569156e3a2855a86df0dbc3dd4859890e49d42bc877686df0dbc0d681a71e8120d624e904e90431014200869120210b5625e813505a905963a28cd680232514008816487030e3c1c041618dee0582051c49708de12fc97180a2903f137427e44e189c2354240ec1131f4d20567b0841a84db02fc2578e5683f707ec159826c9017202c0e581d32095202e77090428fbf233c92283368fbb12bc4e147db812a242a3ebc08b25e10dee0f0837b11ed17f62c3858519ad175e2ea85d70bf91f16376935c8f830e2c1c0433f867e0d3c73b462b805218aa3dec49d1cc1088e111800684d700f413547b9811a0aac3bd47b38d5a4c7c75d479d87da2c1c11a462f8db21b8c31740d3891e034c244479b826a13241f68c0e8f3307f43e547918f1e16e4926478f8c7a16e47f94785810609723c1c4cf0b0a4d6226bc4150e021cd443588771ef6135a3bfc5d704251dce3268fe88eb70c1c94292908eb300cc011814e82d305a40954753830a132c7758fac8de72f74597813519250b2e07f82cb1fbe07c236fcb370c822d8a32fd4452449196e1cf8a3e8cab2b6c5348135152d102e32a8224861313c49e0847485ab4f0417e415987ce0562166c517279e288a15ac6d90da21b7c37283088457048c76b420b873215aa039c52f084e01cc37186d90416193448940738a5e4764213862700e5058637c86f318c501ce3a980730a5e108c06f85fd096203ac43d91d90a7614e416a840b02c219b416686f7099e0ad41158ce50eb2163c8fb850919be392c428422b899e1b8c16a86e5081601cc2c2865b0a121d6c141827d10a22b2c44d8233045616ec65e42b58ea614e4297853b00e6108c06f85fd02c20b3437b866d096203ac43d82d508160ad432d8a6104f90ad63a985390a5e14ec039842301be17f40b082cd099e1bdc336842710f60b5437284e90e8a0ad427e83e1115e3db42dd864120bd0b363a487451aad058633691d9084612c431582d508161dcc267816105460b3437e875b0a12344c42891f71c9635fa0b0c07323b2108c06f84b10ee603ac43d840b0b0a05843ad877f23ee1e8a0b0c6e50dfa197c15a8cf915e213f411983e102c2349a3bfc585099e0b54372840b00e61d6c32d850905062144565889b046616ec68d47739aaa1d963a38d628cbf245c3828c808cb7133c2c2850910a2216444d91af0cb6197c8b0475b899e1d6a3accce3199e33946708cbb0de6133c2c7875a82c3161425c81608ea714bc21191d9096218ac29d85391776) (ReplayFast.packedGroup 6 0x16946f2c4b50d6d22662b788989b970d3c1e04327869a097419381809a170d3c68541c7872e3122064c1c70191288e09a86bf8d7e3a5c38d41fd83fa288a6e3c135165531ce60f834318e50f2e38a83ca912322449d34dc181d2066c2b64dbf85420afc06b82828437076c10d49078e46241a577c0d515dd07ee920929b03f5366e5758445159d36567c78ee30cf9362e0c28aea9a1f1d246874c47842a2f0a00dcc470035341e5d8809d1a0d3536380875c98e331c467c475d882a178a317c75d1f5218ba48bcd4d122d360604e90669aff18f46c24cff975633fc04e8b469afb3f747ad80069af7179c4da85b91b3135ae2dc82349aa71c542a3403f807e05c2111c2231fe9124600e84908cf708e433d4491805e10142484d0d91c2343401b4d519aa2235a038c03708be01c23c2c78501d931b62db8c6c8c1b16e43064d518dc2354a417c6f9105d08d61f68ea904692e7625a85a68d6751ec3594ad5806a35423e5c8b504c9137626e84fc8ebb1d747bf8b9d0f95182e56a8cb68bc716e430592a50bc518ce6a286331921357e2ea8d0d84ae34320e3c04f038d35462ea86229a9b35346a88d3c98db1a1c9d78c6d0cf135461f383eb1a3535361f483eb19fd349e12c86ba89bb1b8446b84dc939b235c11c8bbc8c7f1c9431f49bf8a8227342a346238d06188c33c415d937e188c0ae4d13806615c422f820a9a1b116c9d74b438f461d1415d474f8e8e361239dcb430acd0a8e39d82a30e9e16146b14b9b87d20fac5cd4d0584d22cb267ec1e9076933de218911e989b1d2462649df8c26277a679c9ab0d6d2396a258fe711c933be019840499c315fc2c083fe94f729ec6754cdb84ee100a65dccbb1d6133669608bd0997b15dc8f14cbba25a10d48984c6d858609ea5dec67b0cfa025c4704b7380be1012583c6570a7d28ce5888a32959743dc7bb828b2249264ea3d83de9323186c1b246079d4e3aac2168ea48bfb2b2c30385fd19c9247648e949e92b70fac58389928c6709a45d5449381d64aaa110c3eb177a393a08bc9c31376256a00dc1170c660fe42be869118da124c02c801b044202cc06c846923ed1046436888313222dcc2084c9389b224cc1e7856a852308541484c4f87d61402361c6c309dd31263929450988f0fe444d493389b224cc2074c4584ce408a614c2f90d821c6a60dd1d700510c6e1e2831a982f01d46fa44eb8e2a13aa464c725119121fe1ca887e85731b8415c4bef82022fba215c0f9085523c62ad8d0c916f078445b474b871e23c22e5c5730e95064e019819287eb172c1fa42b586f20ad2115c32b045519de26d867686a30d441dc49c980d237920b7c0f502dd00260f080088f7b12d475a45c185621ef20f9c0f903e515663238558863710d418d43dd807e17021ecc57307b103fe07f8e98804f074401342b987ba0ae21c2c3851391304607d902497df07440f74bbf8d1e142a5cfc695015e0a9a511c8e908c603a40a88a22880f017c2034b9d81d225220a0c1410afe0832064c39706b603225cac2db208d0136393804c97070ab47b248f9832e23e42b486e5070523e60cb856a858b00d4233413184ca098c09882c7058a23e22d5c0d701aa0ed403b44a9895216aa5bbc05d006d2dbe36185e6964f1d245934b4b96ee11e2580c6391ac10d4e3478f5882b30d4c5a58b0102b12d2e1a98b108f8b1a543e24af58e8a19063a48af486a733ec3a281590c8214e41a946418c82156a0dbc3e7036d2b6659586df85b20c7a317c56f0415056656c815889671d143a48c7282b32d1453d835516961efc5a28f4d0c721d1438c8d6109661b7c3178d1d02b232b25a2cb4516952d6e39a8b1a96971d141a94b45801e1c5432087bf09d52d0608c8e76867f02bc2474337867e0cda065c53901952cbe37587230b922a8a58cc107047129e653c802887eb0fd4a694af19f9226aa007c00f15b318e4a0e49a58e4e269231fc56f0e7118ee1c58a1a801f003c31d87450c7d294631c9372944f1c542a1463f99da18fc6c8463b8c7619043a28cf29447103c25688e891f323e435a4211842219f24b9c6390025252644d8faf081d23a626c85710416046c2b548cb96c62f1c04e8d1c911b035406c85a2908b03545ca45d18dda1c9426c86e68a431cd435a433d879a21ea19ac5a503c615aa0b1c489067a123a00cc68d0d65003e38780190c7209140b185d1069a003ca66825f0a52014c4dd833b066a490c83a935a866b1b842908cfc82c709143878639069a53347fd852900a6058c19a880986aa08b20b1c34d0c7214a47fd8053048a1c3c00c863702c6190c04183e307623cc4076462f97da190461344b39996190469f435395f21904564433580620ba45ef416386a6091438780190c724c9472183350c5e12cc0b186ab01da020c29447ed94a24b5a3cdc3ab208918de1758d4c85bf0eac1a68808843b1d145b1400f85be003c10e811906750c7e264813511d1087610e8e78824b13ac67c8c47108a289c6438cf919d62d1459a82db074633244468cdb024a2fac465831f172e288c17e87e10ff24b0c9be818304ce09a46638cf501c231843cd431f863e0e4e1a094cc863f223466d856f072a1c9434787390d9a1b2c367812517d60b6c1d186ff1ed61f843f591b30fda1fe418f92c326fa08bc0c18267198e159c2b581c119aa)))) (q (q (ReplayFast.packedGroup 6 0x1824063825f042a0b04306834104ca0d0ca6687bf1642314c5bf8c3502b7056ca4f460d8c12031c12f82150cf61d1462b42c1856e1824063825f042a183413283430f7e314461a85b9091a14e4160460d8c12031c12f82150cf6314437a86be8c13031c72344bd8df21c6a063cb450e8a1834304871906860f2c259825f042a0d0c38a87bf024a0fa40638873109612f429c8c5c8e331c6459d405d80ba4db40a3471984be08545eb83cb14ca1efc1c88fbd17ba0e7c16d8bed07d2031c43588730ff2212c29c8369180a3d540c18fdd09e118263a2860d04be1c6430482150de71d2438a84b305ae0f4c4628d87056e19b2304c6f30c12142e1ca868f0e52142a304c25f042a1d64304864d1f7a19ec5c3809d1f460d6c553460998f63f1c3f388710c1217a23acc3d305b20b5c61e87bf154d1bce12f82150de6317416b83d3118a350c15b8d468e331d145f6825f042a0fa40638871115a274438d46bf9662513a306c15916261d1430686bf0686296429c8b268d7f2c4c3a2825f042a2cac33dc2d70df231bc17c460d84be085433d834316462c9c52c83ed0a6617a4592860d10e519ee12f821516563f1c3f388711c7617a2306c84b1dd912ee6df82a68137163c04d447987da13ba160cb21026a312a073c68301ce0b0433d426586862a7212fc25f19f6156c0ac826485770d5461682b78d061dca132c265072a1d1412f8b1b0c81099612f874505761d1412f82650e2a1d247838bc1042e027467283e929b22fcc833886b10e621d425d887710661f4c3f5847905262c5c94484b30fb21f5427592b7104a361c92082b70dea1832332c749183d110638a87491e0e3bfc6398a2284cb1c541aa89e504bf099412f8e7914ca003c67d8b1b09d614e41ff853308821afc33287451ab62d8c68e88cb1b2233b469f8415026a0f9c7d580070eb2109a332ccfb07fe1d143328d011a12330c6278d208ccb38ec332871917962ecc2808bac8e33085c04e8f668d7f29948188487064d19965a78b0f166e2d9c26b94d888831afc403426584be09941a094cd001e39e467d84eb0cca1c6446d8fdb068211043a28ac9150629ac5688afd15ca105410b83e9013a3d9c2ed8f68888318743a28bed17f6302c7258c2d07d2105443588730b7221dc411860f182e110238cc665144d1afe3a2882e8ccb097c73c8cfb0a4213ac31d852b1fb6003c16686650e8a2a0c5358add12c22bb2332c745122a30145fd879d1859099612f8e7919f6148427582650a7219943a28e3c8ccb003c299861d1cbd099667d8fdb04be39e4132852b09d6148430e800f1cbd18ae4418b7889d719347fd426599f63f6c12f8521069a003c73c84eb04c914861a694cc89d733ec1ff814b0e8a24547fc901b0d7e085c5cd8b8e84cb097c73c89d884bf099412f871909d509961c984ea84bf199429086a309d60d041aa8cfb0c9a099412f9275063a018c35187150c561efc09285330a721d145d68bb3178e291c5e745218cca13ac1a0864d0a420f02332c6650a7233ec3df835509d61d1444c8c770686309a44cc3550a6620bc1a187998f322e1a417cc0b17f630b46028e3b0a011e661a18217187a317456c8c628ccb0d54275862b8e8a0f2a275c15909d6193410084eb0c9a1e6444c84eb0c9a18ac3518cfb0d2e0d54417852b11b6058438d88a90e8a199457c4899992613aa417c745105d13ae67d84eb0382298434b8b3314ca0e5438d8ed311521fec3f1886d115a099c34783550e8a2be47268e6d26fa32d42858915113209d463f8b6b1ed6351a44ccfd7187918ae0ac862b1132227632682008c5713ac326862b0f334dcc58d462b99f613ac3268d130d461d141aa856f105e136429588db03fa18ac0b0838b0f321c6c1de856b11520df4436806315f22e945cc889d179d20be67d814b122a2be41ff9003205e20bc10b8e3b17f518ae31581fc9a2713ac649c64d0d71300626c8d12970715c464949338ae224ca065c52f01950ae625782b8825719dc0954799895a1e623dbc35526b50dfe3db837e89530af425442cf82020b3a065c53b0195299e10b8a6684a7072c129489989d607048d88635090e09741ad868f072a0a141aa8cfb061e18fc0a583ff0e8a2be448a8da31bb237746ea80411c7630045c1488390da395a275c89919f613aa332ca83110604540318bfb182a0f94133866489d72ccc38d88a910da0d5473187bf1c6e13aa731cfdb1cc32ccc72fc71b115221b43a28e579c9604545e58e57173138de29c87451c6e39344bf81151759395e3c78ba49c9b0d54725ce4b185938de3a28e371a7d13767d484dc91330d5467d88989c970d545fd878f17d9391e3a28bfa9c5f1d1448a4dc7822a22a2379c2f307da17a443a87eb1f8e1bcc6e382fe8c5f02fc136846083fb15dc26c81fd0c5e38ba722ca610d2e39b2721c6ed0e461a2465e46f3a5a60bfc48a86f30f370d3c3cd48db91b640c405c889b1c6138f65b18c27001e288c69f482f970e2e944178bac9c770fb41f48cca9c730ac49a84e3796c6288c61342f185e23ce271ac093012e15a244ccb330e2a1c6c45487e30e8a1d2425989e511e22f845e040a381ee028a166c7110ade0b3444c4e33872e372a1fec34d1ef1045e1fe83f7022d25be2bd839712dd38c62bb85b50a561f22717c1fd113537e628685b49beb) (ReplayFast.packedGroup 6 0x1f6a1d3cc711b390e3610b85dd17f23fcc5f5436989b21cea199cd7f19c50aee64e8c131a3235d2119c6ed04661eda120cc3307ca30ac5c28368833709041c9819b0bb200740168355045a427c0d04241871a066a0d0c8d904bd066e1aa83930336068423b89d90e8a2a0c48a8add042e18ec55b8ac907d60c220d0c7450c760e4c0cd824115062a6410b800f0bb20d0455b82d90e2e53042958ae503420aec57684cf14922bf438784eb061608b215dca99042e15dc00784d9088221e456484d90e4a1bb400785d9057608b401880350ba6051c57e889b289e100c26b82768577097c275922315fa1a5c72a41a194d62adc010801f00460aec0d08aed030a2a6410b85d915920ccc79f80c311822b4404e83e91e950cce5648ae509d62bf4213841521450aee01184d9074e097c339868d07f60f641198057066509063a2864103370d543a282bb072611dc0cd8539001e09046028c15067e097c6238bfa8483090419fc533105a1a343e48cf301810906007825f042a09045d68bb917862e92120c79b001e2c6c299824085771d140cd8533072611dc29c800f067e30146058bed07d6291c28082bb07c90cfe299879b067e2ecc5878b8b175a1bdc264813505b213b418f8843042a39f427585b917950cfe299879b001e176458d80c1048220b49118d610b96165c1c3833e8483085c2ec825f1f7a3d54120841b19322d3c68482d91341106e1108c890dbe2cda120cd2b1692332c680809d1c763ecca6c84d70c9a350a0cdc745033611dc1c982410e2a1d245dd89e51dfe16bc4b08bc08483066c23b8393001e1c541a0841b086e0fcc120827b0e92279477f85af178232a409a8217061212341f685b70b76345403e866c8837066c23b83930c761d2438a89e51dfe16bc5e08d571952085c36f43698d32317a0cdc7450e2a279431d84770726066c4de847706820e4c297800f0e2a1c5c3a48bbb0b5e355c6548185099e0b64321819f09260efc346839f06d2200c35d841b0c9a361a249c59d04be3ef468a809d1ea63d4432685fd0f22361a0cdc52f0e2a27944de84d90ae21c9400785d90e92355c31d86430e76066c0a88b110062007c44d822d07c23ea427594d904ee135c6c34477872e48da0a2c68d015a0512220c86d02fa2b34a6c43f385d208f452e43cb84d2299c826424b8622406480980070e821f6495992b72482402c12593a71ccd05a6271816884630fcc118845b13250c2e01882e9047a2f7a063c22d04064d9a026c35502b201341a094c1018d0136063804d0616031c026818f0c110c2e058858124e228349fa88de85831a1c2d192bf20e5063e416868d213e1adc03b89ab015a01ba0b0c18f08ed03968198fa9001901360b086ed018e0e5c2bf823b0582013407285932596124c962928b113a1aba160c0c702c20b04113c7290b2505860b080c71e9a354a0b0c0c702c20e5c072904100ee0804530898f0c9a2bc20b0c0c7072e039482087151e9a2bd415b8f4d0e461a3c1cb857b00ee086436786cb0d9a1b4c0b086b10156339a0b0c57b01ce03b49da89a303d23b14212870881cb058406382c1044e1d1433289bd08820392160c161018e427c03b8745027e16ac249896f03c203b469d8b330c55058615b8e60818f0d540b0874507961efc063816105820d0c3a28715079614e44f240c782c20b041a18745018e1c541e5830b13ca1a3435b85790b6a1aec1c884b5067f19345da430b82c21d14185874918e50c2e063868702c21d141a383cb0bb229946af83870d6e20b41c885330f9226aa160c4b302c20d0478282c10a721d141e5816085831d140b083cb14ca14cc0b0879917ad0a7e1ca833e82c305641aa80c70582058434a8395018e15f437687290e71058616080c716160584185829f0882271a185c7450cca0a7e06382c10dda0a7c34a872919790a7e16085e10a560c2c37b86f9053e2e02185c2c102c2031c2be868d09790b06160871506163bfc51185ae86172cec160c30b0bc205843a280c718ba0b5c5f882c117590c2e2f080c702c21d145118b2b05822c3c1858b2a8bc3031c0b089d10d1a15e425ec71b1152488c208c69708210b0653289151fae0b043f3444197e21d244974161818e058434a84410afa1bb439491e28883058425e84410e8a351c5118b6a84db1c8c34a85791282478c36886cd04d911063a280c7083e110219fc6950ae6117446486cf0d9a15949f6827f03c60cfc11c44bd82c20f94063871513ca107e9f783950af208ec53086d10d9a1a9c1368a0d19fa20b21e9c57d09b211741ec820b07c200c463685e082c3107c1e984bd0a72107c3a2852b02c21c6c454811515050a7e10b829e883f12f41f28b3b018e1d144e88bd716f22c2c5ee82db163e21b43fd860d182a0614295836d1816099c2678c61083e16e4616460d9616488c1ec86a307c25344616460987a62cea25ec6090e8a12f45878a23175912f63a281151152183425e8a2318b9183608a88a9097a2caa304c74513a2301438d88a912fe2fb21e9c745137a085c37943878d1a117449842c1872a1a5472240bf88ba02fc3a586e1127509b613a8e5d04da518423b40c78bb20d54063426585c209d4a12862f070e00cc0ce40c782b2099430480c704be085416082d706860f4c68782b70e92231468842c184ca031c6264265968a)) (q (ReplayFast.packedGroup 6 0x1a2c329821f1ffa2cbc4078a090c510cfe122864d0e1e13ac063814305360c2c03f822c86672ff417342f597fa33ec173c00711e10a2e145914a858b12ac2ff42bb8c8e1c82149c2e70bea17dc03084e084c32d8c61381351a7d092e79d85e884832da409a8d448447350409a8b6484432eac09a8b0c833702bc083417d8a224e32029c091003a02540168fef129a08b411140078336014c5fe8007121903061ca826080a70d04a668341000e0884a608bfd06aa066c0608655025a04f4760824105ee2a040be8bfd06aa19542ec805315f62b1c31e8aff02b629a209ec52b0aee1bb477b863b17fa0d5415b83bf04760ec452882051c62226c1f08afb15022b8c56384d729b22a5a060c341299a0d0411094c10c762ff40038355033603045bd813d07ca2e141df92450482052c60185d917d60fac806895b16020ffa120cef7298215dc1d8835517fa2dec31d85d917d6014c61582330c7a2fe41f48240827b0d545fe8b7b18663bdca60863b056e1a0c1df8c2b17d60e7c1d886fb0c7a08141e086b70e6e1a5c2da85830e8622f4436897f17ce5344601838d07a638c2060c3410442530431d8bfd033603045c48b2d042e04f4659817d192223341f58c8682fb18ec5fe852b192e2ff431d8cb70dfa176464380530c16024c657413d97fa18ec5c48cb7056e1a0c1df8caf190e0e7c37d863d02fa0f0435b88bd0e6e1a5c2da85830e8503061a082211dee530431d8bfd000e0d540cd80c1077e0e7c1d89245027a052c16284750fce1f8443887f926fa18cc149864d09d635847de897304950a4ea608d7b0f0e15e4119413d87620e7c16c8ef70c762ff42ec813d08ea1f9c3f088710ff24b54029857729820d542ec8233052607f40c282bb176d04f6a60852b0aee2ff431d8ef706aa176410a84eb046607f409e42c597fa085410b84eb172e0ccc5d5895b17990a4e5b28be7166904f610b862d172e2ec466c8bb70b72133c9ac40c197fa066c1a08007044218eca608355056e1a0c1df839f07821adc39b8a510b6a1a5c2c182a30a860b3409e80c108ea0a4c24687e10d7a1d7a060c2170c5a2f445cb8bab0b721bec1f580c0854718ec1df83c10e6e16d42c186830d6e1a5c528839f056e2ff429582a308ea0a4c3f0871f0ebd0a8e5fe821715010a4e65b82a31b3908fe06c845701a508865fe8220847b0eac1c5835080a7490c376870f299a19342758143047e014c3db4221800e066c57942058d0603b411c8e5b0421054603f80a9020d053e39182e9047a0814a47877e827b304c6b88c9d176e16e44c540db842e024a060c4cb297a1b7417a884910e21792049c63d0eb9001e003809100560074016809306aa066c2ec80c10a7a427c532892b1fde08b41b78539029d03065fe80db03360c441a287f10f12001c048802f0056007404a802d06aa176452293ef1fde08b44a6909d1382412493280c102ce0dca06dc007005a1764040c341010103065028a2b12d2037c06d801d005a176420a80c108123fbc11685a514aa162489040c18e0216e44ce82d90f06285c7e987bb13e9001e09e853d000e066c2ec834114ca1e6c1b485331e9a2c6c39a87370182190c1d88a5102a2088419f8293046508861aa85d9122e08845f58cd519e2330459a8135099235aa110c22129a221cc43a884b0fd647cc6048b4d026a0b120a8c35519923dec0a843698bb214cc063415b842e056a110cd5d0c5a08820a8cd4118062eac0a88d2886672e5c31e8bc8858b13bc36384c918850a4e6af8386827b066c00383550bb20d045fe8f4d0c7604f41f9808102aa53344f28f0713a604d410b82c50e8e33e41f58292858b36146538333054716e424642938e8e0c2465b415597fa3bfa040c355299a13ac0a180810459031e1aa870f299a0914275864d018d054610b8d4c82871934294413d800e2ff429f40b3a22e446421a8606800f14e40cd834106223d341a287f30fb2001ca6686430bb20554059857d05261a342ec81550c86050c297863b027a14ec2eb8d0d0da608f40a880831a1626bc4e641518c76343411e868d0e4605441b4835504c6097431c83bf04060e7c5de8697054604b42ec89d313ca2d5c0be8851117a1bb427a87b70de21d0c6b18d9d099e31c428440b382860d54321863b02a214ec05980bb0bb214bc1b482a30b3a274c4f28f070f4619b45ab8217013a11147b78fbf058a08b21b4c57106d102ce321863b02a2050c2eb86d30d06176405d83550c8614ec29783bf1bea0ec420780ed054603bc4e989e51e0e1e8c10b809d1ede3e5c116820325123e2a003c19b06220d143fa87671e9a17641a080b3000e53342be864302aa0a4e11983b1077d08ce3468b090d1a03b430a80d2800f53345ad800682ab0d54387824509d6193429780c78c6e098c040822d07c600d469840b383360c441a287f50ece1fcc3ec8f4d068253343218683000e02cc04182390d6d02ce39186830c8618ec2978df5118e0c9c10a853b05460d542ec83bf03020554198809900b208cc06380b3098e110c0778b5713a627942a7885d0f9e0a4c94488a082ab190c3418b190d6d001e2ec83550c8618ec29d852f1bea252415189d313ca3c1c3d18217013a001c93a8d271edd001e1938fbd1f2e001c0aa8e488463136c11843d98e9e367213fd42104fe01f47b9884503c6) (q (ReplayFast.packedGroup 6 0xe546e58afa84232514108407d86aa087c391863b195e001c615807d072a08a46b882771a82088c32f422980fa087c522829e80fb18ec6578c2b05b233ec6c7821f16ca001c6af862d25a61f843fc807d04ce233c72c8367030606141cf8d710ae611747b992870ad21b5c37284e7066d01f610f863b195e001c1148d7101c201f40c193cf255e0e7c1a68338845318ec657800725a61f84907821f0d0e2d940c292af045219fc22185530e7e3672114c0070c7632bc5b28185255e0e7c96987e1241e1fac16c821f0d0e16dc3718afb069e1f1c19c8d5d1b2a4f3c26790bb0aa2140c364421f800e18ec6578d9906aa087c615822904ba09bc166ccfb1b1d09be5e48269185618b45fb8a0125a5097610f8a0c8453366411483fd179108a634b8d9d0c7632bc003826904524b4c3f0873d157108a610b8f751b1d087e1d9821f0c761a3412e86b7195e36645e482691b3a2d945228fc9176a26ac25780d3045215cc2bc8d71033e36142c390b484bb0ecc52283b1073e2d9431d8caf000e51840e08a6101da08544d584af04524abc1024229830606141148d70843f366431d8caf000e099c10f8c2b04ba0e7c922937d0ffa1ffc53087e5110e1a5c96b8bf7025a088c00d8d8e84bb18ec12e8d9d0e8e361413791bf2445097631d8a11069a0ee450e8f790e561cc4536421f869239e41018bff077d08460d8809d141a2f22102c3551855060616c826902d32b5c1b3416781f2496a0afc34d2981057638186fb19010546594813518b5053e09a824a8187158478540c18356010c086808b00d6129c158877d0ef249a43b7818b01421524235846080b30f1c238832118d60282029c17b09f62b82017c5f100dd00b64d5809100dd00ae2a4859c803b0d5402c801d00d20d34a66821f06aa01641a694c1003a01a4295814b0c763f0c1d982b7059a067c0b487110a620ec42d4820507821cc439b85b526e637e4949814f00560964061810680570d54003802b02a2097c1ff8917066500ae0a588e11a1a057412f89170caa406a00ec05906aa00b400e802b005e427c2e68147018208b45fe88d911ae100c12f86e112ca23bc02940599f860e7c1a683550c76001c29e8a6500b21734016801d045a427ca4b88d91aa2097c4ce8fef1256285c95d896880b329947e183b307620d3431d80591c663c24a4b82110a7216d429984b50b4e26ac041810719f62b541c38fbd20620c9a02ccfc307660ec41a6949720ea06041958331065a057c0b385b502ee12b42d3855d04ba03b44838059020d06067e183b3069a525c7198a65076216d429984ad0b4e03b422e8083020e40c40c04333800e0c448be90b921c241bc080881c844308845bd432f8cde474444642498b8e191c3838249122505960b2835517c505960b28cfb19a10ca61d1831482cb335c19792050666059464182d90652335c1c48cd30b721cd439b83951722085c96987e70fc221c48d987f90eae513c263863917fa1ad4620869707464b0c3a181830a96160c2b38ccc866705942ec8cd7000e049455e853d06650d461ae94cc82cb05949038cd4867f173c31391d91d010ca6778832886671d1c667432f8e8a3352194c16519a90c2e101827b1166308217ac20310110bae8ec85db09110b9e2bc868d1ac21adc31c8410827b1bac09e42d1950209a455a42b38c2e51ea151c49708da22aa14dc42d08390a56081923f26120a14235804e848b1e2440b8505094a248c18c4213808201e46c180f921ad077e00f8cee827b1a448db412f8852109c06c8cb880d333ec03440819f7a04ba03fc9fb150101a61a68069299a0cfa034cfc301022ff41229341027a0d34a6683ab07663c241e094c10e6e0da406c80ef161201fc35b84290b6a4dcc2a187c904b2136414a806923f6281c3de4069869a530460089bb06763a0c003831104264e1403e80710ac2097c69b81df025a0a6c5658c3f148601a492082b321424adc0e987d90ef60b448b2849922c50a6e1a68bc516f60a8c5c4429589b230bc198816d115e3dcc18584dc848b04f41a694cd1e120f04a60825d0e6e0a541b48b090b6a041c2a187c911b60954061413d8a8615dc1d5834d299a0cbc19480071e120f04a60836914a22c2471886b70ba219c447489d7027a18743a2871b15f2371c54c413d869a04f457b41a18062007c11640c7a25a1294899408197fa1512003c355053606842998245018e001c0168080834333ec0d04245800e0914387864927a20dbc06341a1800e3bc41734007818e0bd41758a65018e427c5fe801d005a001c51d822d03410bae06382f506650a6e1a880c705d603441a082450c920a6a1b7c0df005e108a1a8c0c705d60bd62e6870a85d7001c47f80c786aa0e4c17582f50a6633ec17a82eb06a2003c00383410a72031ca6083c11e121cdc35b85b50d2e160c3a28d3f16c633b46ad8c271b22394420a83a910850bae1a8800719f63f6a0b4c2eb02d10da667985b486a333ec17a83510a62001c2998af686a333ec31d8bfd000e32ac1a082f529822d846ac8bc5184a3bdc675833f1b1e1c041a88d3d099204d42768849108620c44278e7d299e16fc2c18d931b2e2a546b6856f118e25dc68d891712150d465fe800705ea14e457b43458e461a1468b429399e235746a089531a3d087e3458653043e1bac39185c90526) (ReplayFast.packedGroup 6 0x7e4852808b039603fc03d87b9225244dc13b9124814b041413140a392da44ba005c0011bfa37ec06c800b0a26515c1b286250d71002e289899128ad000689891330002000e2d690d2800344cc000912d00063ddc869808900d644c409d82cf001644c424d813b224e0abc1559129224a028c41d88391036209c3b780a5225e0f242378ebb0642112428290a50a9241741be81a2814b44c407780d70cea00fc18390f70406500411b828506fa0844052403f88d611cc3ee83cf2255009e09d92b30cb9002e89b9127011201ac898813b05620b3c8694003800244b48998003225e04147589131226604ec013800b2255009e24d80410bbd002e897808f21a6449c03591310276002c89282ab059d002e02d81052262002c013829726aa0bd2013ceb1007e43da001c00300171dac420800a800744c424d813b01de000c262400b827644c424d800a8007434c0828eb1226204ec077883b1036000c89381051d6244c406c82b1055644dc8928675004e118c475803507860a6411b88930bf60c4a013c1051d62009c8984001a26244cc24d8001040a44bc1ea826f1eee0414758912705620aac0519137224a20ec3ee92b3004f11fc013426fa26644c424d826f0eea2104051426fa2660004102912f07aa034489390d305620aac89b91250fba19d423591ed060e104c2b990f7200a407c1018b76842306a48524205a262126c051883b10724acc413876f224e44c46fd8dfd055e0ac41559129226e44941028f7708de0c1c87b8203052644ac030826f0422434a149c3b712ae15242a681a5116e4292137c0d901a20f3401b842523c2187c4c34205827604143868eb0804f360c8954001a26244cc24d80011eee04140518eb121a644c409d80ef0007019441d88372566009c0018078814704ec898800b81de1312000d1312266126c09d80ef01b20224000905d00ce076c4348781106e219c25f846b08e611bc895912f238a15242c884ff27d500068698089226244cc24d813b01ae081427f826f101a009c000800b224e4764897846f0146112c142828d0512196487b9401224909be09d913101de036441b84bf08e64fac8954205a26607440449131093604ec077820510d2218c41b8549097e11ac237826e840b04ec28d89a882df4014114912e827744c406c80d11bf637f409d816f226a10fc21c8eb12256041402a83cd27d64e048938f7721a6109427f851b0a1e44cc2d681d120ba019c14982af05620aac8949137224a187c9e3837913da0812149d13109360224077935110c611ac237854904df47148974205855e48ec894416f827644c406c816f002e0acc30b912b0a36144c102944b20ba44cc082912f148210f403391271eee434c12e876d101a009c35082ab0cb24cc4892416f827603646fd8dfd226e09bc149912b0b420f349f585fb13be146c82e912701aa035c068816f1eee016c4dc89bb1fd505be8989137056244cc0ed8067093a03bc0448f4909522194894869b0cb20ad40b79124852709bc8999131093a03bc21d8eb1020a449c7bb90d308e609742d683ae84df44c424e813b01de036406a93812072144c895912f084610ec047846d00663ac408290c121a6449c7bb905d04ba0ac403381cd24bd04ee89880ef197644b4082806b093210b421991271eee434c8959135011204ec3b6876f008a44dc1588779004e072c0e691330477429473f905c808b449c03591310932434c0828f77011204ec3b680ff22521dd4420880d0f860154077826f052644cc022912f0d5a15243aa85a9239d011689390d3020a3ddc04480ff225237ec6fe83cf04ee4494022823a853f05dc82e4293a24e04147bb80552262434c09d876d0f8609bc3ba8841093203bc2d684c284ef19d415a83db0c223f22022c0450f86022489880d90556517c45d80270cb24294899856108d109be89880d908d611bc89783cf0fba118c20191250cb217cca2f90f68277015412e846b08de44bc1e7813b080213ec802425d860e08ee12c90f68277088c09d85f321ed08a60d281a9214a046c1b842238806122c235821188264012102ceb1226232ec21d85a12255063e16c8217293e09a4462886b06821fe481a83b883033bc469940c9903e2aea038c19900e101f603e8a6515f501f61ec80c916ca0d546158cfb1b1e18b403e8d9904ba350446683eb19e101f61aa8cfb1b1e18b403e8c7918560b5c064818f1a3e09740c0418f84ba0d546158cfb1b1e18b40648b6500fa31e416b822305fa1f843fc818f1abe32bc1c38d9d1ae20614961418f87162c6c57d418188d63504111860505fa3cec3f485e710961b0a064c20507b2063c1ec80c915f614e410840c9845209bc6ae8181047635041798d8f0c5a347c03e8c7905ae0f642bd83971dda21343f582fd15f604b4064423b87b215ec1cb86ed047506063fe82291b1e2f246cc8181027e32ba137c3d90a662bea114c3d90452350412ec53915f508a61ec84e90452084457d422987b2087c6cc8bc90af60e5c3fe818113d232ba10fc6eb068908464238533052501f60af863b195e2d9403e8d1f06aa30ac16c8229043e1f843fc87e90f4a08440c28d710306212c5228d9d0e8e36146638069198e14e4149422986aa30ac1118afb1b3a1d1c29c8d84843f087c5e4863b195e0d5461582d9000e0be410b82cc843f))))) (q (q (q (ReplayFast.packedGroup 6 0x14e28c8426808b44c4029846b0089014e89884fb2256014427480530a5e05ec75880411b061d8c408850707de44b41e3800a80a744c427d912b00a213a40008abf116a3ac40208d830ec21d8c3c488110a0e0fbc8968015078e44bc8ec9039159213fc28d91330b1a055c82e4051800210ec023c6811d61011627d912b000211cc7bb8057299a02da01fc28d112100be07b869d014100360009393252644cc8028001019e44ac02590a5034e37ec6fe9247268243dc7bb80f300b244bc8939027267244a43b681e502d605b4860817d225a031c15c806b0fae0ac489b400ba3b244ba004c2af224d00060008f77020a3ac4004913321a644c409d80058f6a4bda000c0092266434c89885ad093604ec077800b097e20f43d78bef001a4014869800101aa06940d48004801744c4239800b2255003689880092266434c2d6849b027603bc02181ad005e44ac0058b590141002e000913101b211ac2378fc5225d0006006800b214a00047bb81a921a5000600480010dca002c2b385730e6e1ccc207856d214a00340d280d121a6069c802811d00ae40c44c1830305c20b94171845f0975002e000800d034a0dec89480092266077489880ef21a616b400581f0801b0034869402f88e62d644ab400d801244cc8988bef00170024899913102761a7c3d84009800204ec00590d3004e0024895803f1d6201040f58009225604ec01f8eb104261d9c3d780010016434c01380ef001a11f4577400d801a3ddc8698045214a069c802805700020474004912b007e029409d8eb104261d84406802f226203442a483b7225e0f54172898300e6051a022c009225604ec01f8eb104261d84406802f000244c406a8127033a0e6c022400d801244ac09d803f1d62084c3b0880d005e434c000913101aa06a400690a5225e049c0ce8549076d00fe01790d3000203540828f77007e06a40d690a5200a23dc028817b120100fe004912b226204147bb802f0002002c869802712ae1db43ca83bf04560dec3e4905d02264292017c009225604ec89881a5007e04148938f7708e6255c3ba88410db644dc01783be807f0694004912b0002002c869802702763ac402081ea8013000400590d3004e44c407780091d62041402a91271eee02249c0912d00d6126401f80c500a640140df8043008e027c3b68b1510d244a4158806f226d031686980091d6201540828f77007e04ec0418a5a807f000406a81a5035206b48529005262213ec5014027839e0734894822b20b900360d6803e8013434c091905d039a01d40328001226203bc9c0912d0932009c89380c525661ee4892820f0012023c045912f214a049c0064009800201d48699381225a009c8938065024641740e69131093203bc06292b30f724494107800b0dca0354095912900f644dc15a83790f7a049c7968008825701d48699381225a449c898849900ca03fc3b0812a824701d403290d30016000409d913101de0354115812302e644a41748149200a00f49c08079225a1d8424c8027001a449c897808f01fd0526000800b024605d473b40458a920112023c0010dc61b6437280d71bf60a141448148808b0edc897400b82de002c289912c8017011489581051eee011c898847309fe1a4c40c88270ede002a0b7c4ff008a44ac8988eb10a2644b4020831a808b44c40228499270244b20a4c37f224904ae75880c582764bda022c4ff22620314289851720ba011475880c121a501168968001027603bc06b912721a6073400882b1055644dc8928045041e0de4100827a818b434c89484ff027603bc0e79127055e144c28b912d00224172029c355023a014a060c513034644b201fc2292009002e0828f7721a6104c80280ef01aa02840b781a503521524002c2d321490006000800b225a03147bb8205007e44ac8988473224e04ec00291370db620e435c876f04b900160359131093211cc0609129027603bc00287550f9216a427f84bf23921a4a060d0d3224e022409d913101de0abc036c1cf261100168988473078a1264035813b0a9201b48528561225e1ecc27f800480db011c898847321a6449c09d80ef035222ec1298323055e042408684e9225240140178051029100fe10290d3224e03147bb80892262002c896849900d6000407780d900aa01b4235846f225e0f3c7dc80c30802152485284fb0396401432880c124d244dc3be803f146d01b689380c51eee44c4005912d093204ec077806d21ee1a74183406d840a03147bb800b225a000409d80d901aa03446fd8dfd00da00168699131093204ec07780d5108a1f242d48549097e20e43cb88270ede05bc3568413000a44bc8028561045205ec5a090a51016062a036c0550a2a145c2868b5f07a20cec03686e70bde4e54201848b0a5604ac29685a303320492102c001018a002c89690d3004f3ddc7589131093204ec07780270f5a20ec101912b040a12fc2af846b08de08468528fcb225d08162d8913082df03bc06a841301421ab40b74203893211cc26040c58276041475890d325ee44c4000800b225a041475890d30346449c24c813b01de03643b4876b24ee210426285a91286031489441a389fe145c215905c814b0414758912d027603bc02080a500f21d843b592b3108244c440b869309fe434c893849900d604ec0778dfb1bfa25b4262912f0b52) (ReplayFast.packedGroup 6 0x1bc0f681a5090e3ac421d800480df1ea401d802f0f5200ec021801522561eb49598d831d62206c89990d300821a4c02f8057048a0036006905c80870054895842d005d00ee27f80152256205c3c48693225a144c03a9132805f476489640158082401401d8f77000606b48694003a26203dc020900500860004037800309fe01cc896802f2256033c00a90d302ee44bc82e846f1b124f8c050402f893200ba039c0f70082401402185130a3644cc82e807502161e2c3b7924f12ae028409c912b08d613a402a9378800744c407b8041200a010c039912d23b244bc237849701421db43ba880d1082130c0429381000502162d491d9225e44c489583b70a921674001c003226501ce8988041200a010c24c8073225600be239842d005d01ce898849900de010480280430002033c869817720ba042c0e68073225e11bc01784d1060a10cc2d484e9160e44d2039c041200a01bc00080cf02ee417408590d300aa44c402183cf00e610cc89a8653044610143b884e9019901ce1e79131093201048028043005e11ac67d840280df44c407b8041200a010c7588947225601bc32e80c70ec21dac235846f0f2a2104897801523b244b424c84c50b5201cc89981f91f7242942a4865121a501ce45290d280df44c47588947225603dc6fd8dfd197610fc03783cd270244d48978621226651d423787710eea1e3442084c30b5201d42ed861b0c26192c1e6853f0a8a13cc03986e680eb010480284ff0a3641c482e403b88fe33ec072401580de44c400080151d62021429780ce802b03dc03a912d093201048028043079e13fc03c87610ed6205c4208417002a027c82e85172266434c0209005035a16b401d409f935a477424c85eb06324294899931d01850216a238f7700ea0f3c896849909fe000402a8085080211ac020900502ee434c82e8413039a02943b64075879e13fc0209005000232ec02a85f9019e14bc2008f7721a605dc235841320ba1dc43c68d8880df40e489991d900de47142a4913109fe0104802849b0a364174001821a80df476427f846b08fe3ddc037851b20b901be020900503b6301c3c5876f0826434a02fc4ff0a0a015c617905c80b341740858318803344c400c800104b20154042800b225a059402b913300b216a424c90f7224e040c00084c5107e20f493b87af1ca6011c3ed912480b3194c35b868d07fd015e282829e803350746b083fe8017002c1e6805700aa101420085db10f6192400c4057a262002c1e691d9225e014c75880fd0082401401e85a9239e4d1441d405388d611bc200805b1eed011e020900503ce078c82e90d3214a069c210400ba25616a489890d3008e3ac4022800a808f01048ec804720ba24e40bb800c808f44ac898912f08da125c08085a9008240140e684d11eee21640d28485084101166c192ff0545010602380411bf637f402c8053008a44ac02f84fb079a01bc9a18d69023a15e4348860120fe171c62a4045a262016400086811d62011424d8497226640e48974053a26201040008047057e15e42b1805900a614ac27d852480a701040008047057e15e42b180590d023ac4029912b0eee011424d90392265014e03a8001008e0afc235805700b20f3403784050062042408c811b20ba429404f8053104101d60208001008e0afc2bc85631bf637f49804059800201043408eb10b5244b48988cbb093203f4022912b09f601d423584bf00b220ea03ac045225603f402380410b5200049f48d691eee0f3c32e912f0ed611bc1d24045808e01042d480451b064bfc4554047808216a400081a501a23ddc0da90d3214a072c03a912b226204040f687ad2566360c0234075800201d40608eb080eb03447bb90d3036a42940e580410b520694898810103da1eb495981bb000237ec6fe80751fc643dc981866080eb01d4075804081a301040d285a901a244ac06a8eb121a644c4075803b81e2197401d876722661ebc44740eb931e4e0465d40d581a244ac00080c081a3069400086811d62251c89840c78cba03c49d840a5902e1e2420b801502ad00ee080803b0cba1d8c3b3876f0f5e0284a3a855f08d60842051c101268e20ea03dd127000201ec1579137135644a202cd3471d61014689b82b1224d0116000846b08e60afc7bb4041a1a60d5402280c7029605d482e81cd014a14d400086811d6203e402c912b00820194096913100a2360c0b287610ec61dac3c488111082028c02b82bf1306280c2358109214a492c045870501a244bc8ec829b2259034640683c70d420edc1f883ef0e9a16ec265922505ba52e2051d12b2262360c3b5884101f23ddc101912d23b2028a063c0010d023ac405280592256069489880c7128e3dda063c0011bfa06ec0da81bd049e4dd2052ca3300b244ac028913080b3031c2358045014a1504869817520ba00040608eb101f214fc02c912d226232ec24c842b0a0a44cc0688b73079e0d2c89785490d5a203498340d1818a14fa063c045014a14fc1ff80c58d161332052c001014a03060bd80ce814b3ac489884ff00b244b421a90d3018210ac899905d0b5a05d455f409f83a60f34a258427084a2ea49ab88e5225e13fc0758495226617ac2a6878b0f2e209c0c6844d06c60a0c4694053823e04741e68dfb1bfa17b48ed8053130d01be1aa897a80b3011402f8cfb2685)) (q (ReplayFast.packedGroup 6 0x1941358dd91bc2376c6f18ddf086a0abc047849700d901666dd8daf1b6636e46db808f092e01ac00a40578ec21da44069277089e38344a18e1a807b37446d38df11be637bc01e81711052113a02ac6ed064a09f201dc68d0ae60e3c02b803b11f2015415382a1015e1f6c35b405580761a342b9838f0e4a1ce402b8055052e19ba02ac6d1071e410434682a5070202bc679403b80ae0e3c34685730e4a158422a803b0e720e3c368838322ce47944d780af00a900ee02b845908aa15842b9838f0d1a00c400f82ef070a0e0c8f289af015e0a9c65f801f0ae61c94807803a80af15cc71a80570ae61c941c7868d0c62159202bc0bf026600a202ac38f0d1a0a941538cbf04e62822029c6fd0992303a001c397054a49c4139800280a3001c026830c809f001c0268aa4808f0d0400940458e8e2a3a021c7471531010601a8023045900ee66d8934804f1c1c1808f9d057615640309378801b27c40068351174d00360068eff191e009c69a802f8cae3fc2013c15518b234e477f8181003316fc34c800a801b0e2c9028efe801709a416d832880131bd40ae4005896a2ed2001c37d17fd00068698041200a000400181d12262002408085ad1eee0034895801908d64fa40d281ed0f5a1e34002912d00160162002d13100123ddc006912b0002006423593e900b602dc1ce8005225e37f41e68053080615fc0eb401980123ddc00c806700ca417427c8eb08033000c89885ad0202001489784a103a2023c9a8800d2256006482e8027001600bc028400b80123ddc896800b09f232ea005c005225e0f24959881b2262040402090051146002c5c98eb0805f0f3428d887a804f000c89885ad02020014897883b239d00668938041200a042c006912b000644c42d68101000a44bc25081d1011e38e489b84c310761e346c4831909fe0cf4896400d80123ddc00191310b5a0404002912f094207440478041200a0f1c23680451d624d040068439085a44d4896817720ba449c0338e39226e0acc03a87931082473a006c35500960f8408084bf107620f440987af07de07b409a81a510b22f92005c0030082017c28280570019000e8998005225e023c001912d00d6127c0059131001232ec7bb803b224e006489485f1106a44da00cc005225e023c00ac94301fe1f52005c041200a44cc00c8eb1007a03e403c87612566000c89680091eee002c82e81cd005d002e899801500123ddc02d809100160594001912d000a44bc24f83c90082401400c8eb1007a03e403c8761102e106438092b300d6023c0008dfb1bfa00bc0e58027039e4294894812128b626ac198913707a2180c01b81f50e9a043c088934909a500be0488005225e127c035808f00f621a200cc015001600bc00080cf0a720062017c0091eee44c400a803b001600148978003225a127c035808f005e42940f18043096a44dc89382b10529010e0488005225e127c035808f000203b41548295224d00be0488001019e01540208183005e4fa405b820d028233848f8853f1386102a017d13108d600bc2f883be805f0014897806b011e44dc2e09126802b0014897800b225600bc00a8839226204044b6403b8396073411d402fa25600148978003225a127c02090050b5244c4080846d008a12fc7588839107a1dbc3d784131eee21649a081a502ee108482e4015800a44bc898882700560eda005c003225a00148978041200a13fc28b8ebb008e4172001c0410a264e04258842307ae000c4b2800a80075164327800280230cd42ce40038022144c258842307ae008c0008041270214fc44d90170b3e02d40f18f7713de000a008d4590a2612c421180410cee002c327853e800b434c0028f770013010480281ad0005001686980432266074400291310086120c2408015225637ec6fe8011034a002401d87611b063ac48f19274801300240174043801240e48964011a1a60404899806f03dd00268698005226211ac00a912b0022429404581cb00e6013c021809700020aa407681e9001244a2039c42d093201ac08093088023001424184811bf637f40dc80430002025c02781e301da0aa42b09131002a44ac216849921a6040474a905d039a23f4008404f800a44c400a912b085a1264869810108d60104802913300de07442d681ed097e069c41d80a3214a206c758805f0d25010e0029131002a44ac216849921a604042358041200a12b422a913300de07442d681ed097e06940d38837214a091474d905c800b434c00a912b2262040402184ab095a44b4899806f085a07442d681ed034a121c0028eb0808744c48698015225601048028073008613fc2898517225a417424c842d2742011e8ef8d88808700bc03980411bf6010c7588487009e0e7402385b3041a24f42b08b8c808f010c758804f050a121c0d29131093201ac03990d30202010480281f9214a0834045810d039615d42cf846503d244a44db91250cea44dc89382bd247d010e8988499002a44ac1e2806b008601cc2c190d302020104802804b0886360c9ed8761102e1e543498701008e16a40fc90a5011604340e581a7026e062c0c4874d235a133c16c85c31171011e89880152256360c3b387af093201ac03990d30202025c02090050002011c07682a9010a04a485240858116072c0d3816680e7434c8988101002a44ac89981d10b5a) (q (ReplayFast.packedGroup 6 0x249a042c3950116023448c836b06da259c1cf82db040e25f2016c0031252009c045808f01121e9442f940d27ee259c50a86ef0c7d000e04280270006293422986cd06aa259c03b839f0af60e5c04394cd06821b4c016899b01e6028409680b5134603b2016c68904ea0582001c35512ce021403b80270af6196467d8a3927fe222c401891913361a3c00180ab131e00b435b408592960214526835512ce035407cccfb14710356044808d10a902164a58027072e0224046821f14720d5400e896712fa22843e687e5246e2f82037c35512cd009e042802701fa0d54045806f01f20354476852d11e601d4267858525ce216c429922f1de2240a06ac043011e022c9fb886110063994a0c86e9026a246446e88d1088e035207cc06f11e903cea14891880df01bc3a38a1880df14ec05e835f0a6a1ba4045808f011203cc43087a7100603e448c81050212279c732940d00de27e448d41098b0a133c1af85350a7603cc42d88530c9e240c9178747138903e6079885b10a6211c4ae895512b2133c2c28a63299e03e44af410581e6216c4298847131226344c284cb0b0a298ca67899501f3247c48140f38116023c9fb91af13cd0216013808b011e28a450780f913fe133c0798355015202f42aa8e9310c20214401891881e703e44ff84cf0116023c1aa8555015221844018919010a28bc11e897501e627fc07cc53511f503ce37f87330116023c267858f0aae216c47d884710a614ec28489b3001a10548f98e4f12060f841808a1e804f022c04480f90dd2009c1aa80f3015223ec29a853b13fe26cc00680bd1d26071c2b98921139e503442b895281e7009c1aa86e901e604040e38747125903ce1c580bd1d2634942b9810901e61d1c4fb40f38116022409a940d0f42211c27893fd00df01bc29a80d581aa239a037c06f1395009e01780f306aa022c0478089011a04140548a2f010a289449089190ffe200444387a50cd24ffca068903143e00342968026820b04143a3899e82131d1c4b54105811602243a3896b125a246440089110f4a14eca0689f682030d5405e40fd8e8e294a07cca530e8e28a207bc3e1011e022404688a114723b641fc89dc81e71ba41aa8397017a3122052c74906aa030c0528217009a003c08a88a901e3003c003871b18521af4a5940ef868e1a0c35b9497077e16d491d89aa81d716e402940e7809a23c2059c0b30c0e10ec67b40e587fe101402d889481c30d5403440dda93e0d5410b804281ab0f9c03a40c981aa33ec5588ef101922acc55580750c7a0faca688873109647cc4c08aac8193032406acab50e8a2ada064cab70e8e14dc04240c780ea0d44063868d0d0629cc53f85bb17fa29bc29882d714ee1c1406a89530191035642187570992032629b8a74818f195c03a8351008e14c453b8ef114fa1acc31e841506ba461a03ac0d5158e01d41a88a7080eb33ec564835500861d1c55f80cd01aa2b1c10b8531159203545638747157e14dc06e8ac501aa2b1c67d8ac900ea2b0c0b283550086031c54d82d70d061c8c3748747157e345c0668abb0192132440a40c79592037456286830e46035456386e90e8e2afc68b8a5b06aa010c11e8537155214c455d82d9018d037606e835114e22b2406e8ef115860d745fe8a9b00323c1455440dd958e03563a28ac8808b011453c40d19c8609b205ac0dd01cd02563768cbc80771bd401d40278c8e1a2c05a8b05012a0fdc01340cd94f633b43a38cdf0a7a2b02063c31f02c9030e05489eb18390306290804c81530d4405440bf89ee0ffa05ac7070c961c842c583f5049102a659d8c1d0cae3fc40548c1916763bc460e40a99676307460f80a917fa2f4a054c3e50d3216fc59d8c1d16ea002c9038084814b001c026404b842e16ec16c826925a6396444087e70fc2012c3e788870ff2228414786630cce4df407a81ab08e20af425181d52529028e16c821725a61f9c3f088870ff252a439e8c30814328d443f812d030628fa04fc74518ed02461ca8a1a810b02140488ca6810b02145574095923e092480840918e8a32a2042c53506be021438e921e810b325429d800d06aa2f64642835f298a25c43908c3719461b5c36a80851086393c4a991f31942238c64540859952325400684c9190a213c1388a950b7216fc64d8ca1194a09fc112893e80f7341c5a6407985fe0bf4003807385ae2a92022c0291835010e02189d924322a5a021c04315162a645448cfb152201cc5498045151a2a1c7278ea30f1d01d6351833e8087010c54789d90a6e2a5a039c9d91de22a5a022c04513b214c454b40718c760132037c3e702c901b656d80618a562b8a02fcd9b15fd01665ce86b680af0f9434c8c32807b05445ea403b8df61c046b14037959e3ec4534402999f600dc014868d0ae611746a880e104aa4ebc33e8071032e1b8411c856501520cba014cd610d1a00ec01b803d005215cc326838b1616278c47c84910da21f041d68232807b065402a8cc4805300dc39285730d1a00f4014856113c6015639886d123c900de01b845d08aa35844ed9222807b1bbca4c40378d1a00dc2b987250e720ddc9f684d90dae0dd40b140378d1a19bc36787f70dda1bbc9f68199130600ec93a837d0ae60254346854908d6034c24480d701de02a435b86bb002e015432c8279006e0f0c01e805700b2) (ReplayFast.packedGroup 6 0xe667d8af70ade0d54021802514d2006c567800915fe235456d86ed03fa0e2c4f180751e120ef41f48341075601cc440402599f6006c5678af7005a00e4012812d072e0d54021804b1a4a01140c1819501923c2403b83410cb501160258397007213642bd801b008a00241aa81c512662e0c26f83d500ea4d04059830f00fd012e01c800915fe2bdc2dd857b072e006c567835500be012c0e28099124e089c03f404b801200e40128af7008a2bfc1aa8183036a012c42d886f136a18d403f404b8012006c5758acf15fe46d42678060807300940968af70af6006c567800915fe2b6c1f68039013249c40c1804b15d630349088b70809715ec01c809924e22bdc00d8acf15b60fb41aa8025025a002457f85bb0086065458180c905b2014c0388ae28073009400d83551d8a101c57b8acf15b60fb409681a50b5200240258193175e3e540a68f5f1c8200e40f9404b959e0024575805f16963032012c00915fe2bdc2dd857b072e006c5678d03038602640c1802500aa089c56d83ed00de2bac02f804a80df0324581806f00e316544c7406f95b60d5402182d915c6132437e94bc80ab0e5c2bd81c30306340c04c801b159e002457f872729362bac02f804b0b262b6a025c3ed28822dc2012c3970af6070c0c1800915fe2bdc00d8acf06aa010c54083cb0049006e001804500122bfc1aa80431212006c1cb8897150233ec57b806f06aa010c00480450036225c57f8af700fe04fc03c80c905a21f8416c87f902d1006e2bc80450b52002457f8355008629a400d804b01921c9c1c5813d15ee015414286950a461f140a581ff01220a846ec8099154a099c16b807107260bea038c7e70fd2221c3d28bf7036206cc15881cb059501560048aff00960324393838b027a2bdc00d835500862a0403f80790fce21c458080dc8097012c5408a6916060154036ccfb15ed01560048aff06aa010c0ad8639008e028a025c363003615e4022800906aa0a141ca869500aa052c025863f1ba607fc1508dd9142237541568c112682368a025c39506c629a457581850096478c6e6819f03c20ef2027c4cb17d201b43f7404b921e373a00dca6900122bfc1aa8043121204b432a801b15ee013c064804b150201561ca87290f89013e1aa8b0b0ca901161aa8045010a04b40388695010e195402786ed00aa0322043c0b11a05013e1aa804305b201141ca807123721a542bc8085025a002457f8cfb15ee16ec10a8a690caa1d446928b3f07c22c0c57587fd11020614961804e80e302140228cfb042a00241aa804300e221ac43a87f90fd6021c06492d306823de4a60839f14d2195496a81fd1b15021e0428045072a0d543938087177e1952043c72700e221ac9078acf010a04b4022800915fe15ec681820d29360a740c18aeb207e2dc456d4085842a0d54021808500e221d43f58078810b02140648727008a0e543e28adb0af233ec57b821500122bfc0148d6124462bac31c8697099624745f4844307c21dda042c04500122bfc67d8af70b7608541aa804306a61232038ccfb15ee002457f8215010a26d2022c00915fe33ec57b85bb042a0d540218a81008a032416882d900e201e43d5848d0fce18e43e788871ac222849fd8471159d01c602280c9150233ec57b800915fe0d54021890900e2012c534404586aa010c5408cfb00122bfc57b821512120e2c31d8aa505ae0114038865516162b3c016859a808b0d540218cfb0c762a9416b8041001201145408af715fe1eac1f0866b010b00b4567404b8006012c0ad407180060e5c037c13f0192063c025c04b00db18e402340558e4e0d544f18d170aee1952004caf300da015467d8af70d060d5402182b71ac2007435b807500fa18e4552841f00121a5c16b8a8101b62924571852b27962b6c2658aea80db015467d835500fe007420f405599f62bdc1aa8acf16060adc03e801d00ea2a943c7886b0ff2015410a807f01c6070462280c880ab33ec57b8acf06aa015457582b700fa01d43c788750fd62c0c37d85b90086007455282d70c7a0fa482f868300da0324969834101dd01b61aa80430716349456d84c9029e2b8c1dd8a6880ab00745818cfb06aa010c55286ff05ae0adc03e8acf15ee01d43c884cb099e01b2016c3e9158d009609f80c880070094001808b011a01540268071000e1d144cf8e5906aa25aa012ccfb0006009410a80030e8a39e402a802d12d50156001874519f628f2016c0030e8a085c4888a65129d009602680250005009e00e83e4804b1d1451e4003804e000c29b853d11da14f42988355004a23441cb8729017a26c2012c0250f42211c021813509da1324479402581160224a068042800703e40808003149a009c9ff888b1112200c012894b072a0214016899b13e61c9c04a402581aa01ba001c06f000624a402a894b0116022404682f3017a021c1c5899b12321ffc40087cf10621e94450940d147227cc07b82910049021e02a894b010e1c8c0018929004e022c04780890e7218fc2bb8a150f3e27ca043c089011a1bbc39686ed0e621bac4b389f3147200b43e888a080ab000c4948027011202341ca8e430d1227cc0168801010a266c0688275010e18fc37780551b86259c0cc8983026a375a043c9dd1252022c0478089142a4fdc43087a7281a259c13280e30b6e172410a8a3907da)))) (q (q (ReplayFast.packedGroup 6 0x5e00685370a7a2b4a006c045002e14ec29a804f06aa02a45a88c65001a352c16b81351de2359c0628d6507d603ac0164017806e1d1c57340058e8a00da001d07500061cb412d86ba8007000c01f8db7009e00146da842d1b75001600180170dd61bb40ef80051b4a079c28b929302e605e406640058dd61bb41ff8003007e36dc0358daf0e5a014c82b805900b625e435b8dbb080a02ac0328005055a0aac6d58dad04a203348d840059b5236e424b8daf002e1b34396806d006a36b433f8e53000a49dc0428db2806b00d400b846b0d9a1b443988257058600a41c1827d0582369c2d481cd00e101b600b87310e5a0a145cf82a100da07243ed40658dda1bac02d84050e5a0ffc35b872f0922077c00b86ef0082093405780b1052e36ac4d5897b1b5a36cc4b18da280b3000c39686b71b421bac37683ff08d636bc39787310e5a123c1e78935011636a43ad82ad055636ac04a8dac80a7193482b4003800600fe00b872d20ae1adc28982b28007013c0018053009e1bac37683ff00dd000e0278003007e014e21d84311c4d00fe037804e8007000c70586ed0dd61cb43978491002e1ba482b86b71c4e00fc29f84ff0a2e37a4029848f1c4a016c24b8405006a01647008073039a37ba02cc2c70c32094412380071c25014e376872d0d6e013c00b86eb079e25e45b989351b8a377c04c8def020e014a01fc72d0d6e1bb4375872f0922013c00b8def007e38941e7897916e624d40838dc51bbe0264029c9ab035a024201fc0171bde16a4713872d0d6e382c07d86eb0dda077c397849108d601942218497239e12dc41d8839106e0f0c3c6882700fe11242258e190a9219644d581e900b205140ce84ff0a2e37b42f58de880071bac376872d0e5e1244032804f086a00fc9118053096e38a401a83c3093e000c0568df6800700d46f98e0f002e1bac3778f3f0336000c4d58e1c815b37cc707906b08d6019400b880500061d843b48e1d101a49dc4d582c90896394c0cd865904fa3812029cdf3002e1bac37683cf12f22dcc49a8dc9020e378c6fb89ab035a0f7470e403f8dda1bac027843508d6005c374853f0a2e383c6f580531c520f3c4bc89351b9200fc6fb4053809e10d4707872d0d6e415c27f86eb0dda077c39784910886127c247805b080a00d4056861900a6380c0e48072815b383c27f80b51c0601cc0e68df280a7005c25a872f0d9e1aac2d180ed005202b41054017802e014c83c8db080cf10b40274053802e019c6d2817900a5005e00b80538e5e1ba437685b50a8d005e82b872d0d6e019c05980170a3605e4027907900a5005e6f585c5009e005c21d8de681671cbc37486ed0b6a14fa037ce1f1c4210d46da406780ce1cc437486ed0d89019e82b864d02a61714a2580b300de019c0ed8e2d1b7a07dc715406f9c1e36bc0fb8e0c80cf1bb4396872f20ae19340a985c528961adc00b84890dd61ba4059891706b20f0c01a84ff009e019c05e8dbb1b7a36e4055846d00de0aa41568dab04a2091c066c0071b6101be24d806d00de01c441585a9089202942c38d1c817b10ec7168e29094202d40398e02816b09441638247000e385a059c72d0d6e415c0a985c506b200d400b84ff0c9a38846da8e091c46126c0ed80731bfe09441638247000e3842055d06b020636ba050c74504c1026654f8df6812b19d418e40919c1638648138dc480eb38bc32a405180a20022029ce17086a384a019d44b084e1394019404f80a6485c02740538e6a4814027ccfb019a013c0268cfb009e014c3a28b99072a372c03a4053802a22a40078355000e033408a907a809f013c3df8ac6809f013c0298521172d014e643835517d6014c0278cfb019a33e451980a3003a33d2047c7bf001102367a68008811724d4072408987221512019c42728ae10a40198dc0810f2c6c2a2401b89b64cfa00ac521002a006c1aa853319f61d140218a8301122be200dc7150e92003c00387450a422f0405288f10dd628c400a863b010e1c6c37a8d870c8a171c582858b18460c2c33682691c0e454c551834f00350056003800f002a1d1438d86f70c3a0d5460580f1042a13aa044c21701e1005667d8745002a356a043c745010e0d545ee40878e8a33ec656800f000e1d1438d80f10dea08542758cb0802b1bdc38d400380060052042c00303b101fe00180fe80f3000c4e4407380062782038c00326a101be001878080db000c91f40619a462e8c1348c8c80bf20b44d5922280ab14e40044053800e013e67d8124808b1d1c01b403994ca002201bccdd005b2bb40168d79007200dc6b7403995da00b46bc836106aa305429d8bfd0a6a193c6978c691a9e35cc1f582d7133100de29a8d4f06c20d5460a853b17fa487c6978c690daa0b5c4fe8215063e3d345aa402d86aa305401b8aed02b200b201bc007068631a2016c20911521f8c1aa8c15005a3f1c9698c690c76327a016c355182a33ec6b7821714ca2ee2012c289051a43fa00dc1170a8d00265798cfb06aa002400d80250072011401b805f159e2bfc57b807f0b7600b449340458a160112025c72901290116036803915d62b6c265802506aa195400d8acf14d2002457f80430b760fb423c8235009e213431c80c90fd6011c0488f6b154900e6012801b06aa1c942b78cfb007201fc187851f0caa052c1ff89171bb9) (q (ReplayFast.packedGroup 6 0xfc07980e7132d01261cb812d1a06016c2bd81c3131e0f0403b80ff00d602dc06c804903c633ec01f80e5006e14c407b401f931e04b42bd839703860f04681805b00ee03fc035801f0322013207fc1e3255903f629c85370011022e071808a81a3034405240fb8a5e002206ec35d0261003e03e800f006d023e59e808d0b0a023a060c0d300a201144168fcd19f600dc2da80dd0aee288406086dd109221c44188ed9088611141f2862700fa003c228404f8872013a07cc42f009d03de2a485a681eb152423340f38a9248d2002c56b000903c622e800481df117c00240eb8b320012073c595000903960ca800481c715c400240dd8ade001205ac687047d02b62ea823080370fdc00d409386a2034a01ccf4d0011009604980251f0a0a1c7c94025804a0a2a016c03702b602b401c8037042e16fc05a800501ba21bc01640dd842e09a416c87cd0ffa2214450828f172a30c45fb8a4b01ea061c1d08f5c816b085c16c84d90ae22cfc3fe8885172a149c525409589fa05ec461407385b20b5c0394093a1fe3da4144910a80f310540274033842e1c04019804f01261a5c9114033842e1c0427f85b90bf6176416c8363009e02f41ff8be70c7a10545d0886b1492103424687f9016a001c23b8095006a00cc03c92c3034e43aa06dc4b9009d03563a380a481a7299400440718c9a01f2000c00100e100de000803681a300043b2406180020182066c00119fd00f6000803c80130004004407b800201ea02bc00100ad031e000822080fb000403e40c580020e9a060c00120d902f60008916816b000417640b38002182a058c0011fdd02be0008968815b000449240ab800227d2054c0011a5102960008d548147000460440a180022d7204fc00117b502660008bd4812b000462d409180022eaa047c0011ac502360008d8c80f300046a44073800230ea037c001192101a60008c3280b30004596405580022db2028c00116f501160008b1c808700045a6403980022ca201ac001168d00560008039000219b402a8001002a32cc5e6835507ca33ec01b82170086011496987e910961f9c4388b691a8a090401a8d231ac218e402c4045800233ec01b8355002a32cc5e683e5042e010c3368051009e293c1a083bf000e48ec02f8d2307d214e46a282410611010e336800100860e5c1aa83e5179a33ec01b8217002a32cc527857b08ee4abc0c181c5062e530403b8045009b02dc024c34d2475011603b923300bd010e0008397002a0e7c966806e802b0004047400f8c7a013a006c4d900090006000863b00890006006800119f6156a006c045001a0d5429c852b00d2427c0068355008a14ac29c806911b2003429c8045002a22a43f1835504be0854021400d99f60004834800d02be003402680010092003c511821c809b00040264043809203249698042809b33ec026404999f601241a18001009b1d140394049800e000467d809e8003030400040278d6e190c11c40018e8a012402680151152003c00383550002029408a802680030d54026834d0c76012400a88ad10fa22a43fd87e3114e003c0038b7d17162f3c54192d725a60adc7a6821517962c3c12f86f50b7235dc000804f175a08bc297860f082a2eca024c745009202944de4049809a0d340078015115221b4a4f821505ce530412f40018092001c188800103f6500c9be8183021a0e7c03c8a1d0b7a3dcc73e84d50009022e2b28004810b103c002407386aa309a038c2210c662fd409a8d05048101b65168c30806f023403980911956365c5b08b391a7a04d40368005030a132c01b80710e7e1fb201bc8f100e60bcc028808b072a00dc2998d5880db23c42b7872500da00dc0428d58806f2f145b08073167234f409a88f1012232ac16c82f31b2e28ec01b800700a231d41c893fd24760c7c421805f0ff2346c48b83ff0172408c04e82871f2100de5b08073167234f409a8091006e32aa048c38b01172c6c57b404b8d1a012a042c533001101fe7a6854480e70d546124071826a28fa037cc7d19660e8c6cf400380060bc2036c0030a3d01ae001824280cb000c4f1404b80061ce2022ccfb001900a600181af0f6d00360268fdb00da012c1aa804d1e9a0114006806b0df20d0c01480650fd622c4580871a80cb0d0c0508c388097019429980451e9a01340368355009602842bc8005009a1a3441685830f92034c221890520d101b629c8064808b3d34006804f00ca097c10a804d0e8a14e4022406b809a027a025c04d0e2a012c47840658e2a039a025c04b00b7000c394821880970034026804f0e8a1a3c02d825f042a012c022405b80060e543948242808b31dc5b18d3f1a3a0d0c0db400d86aa01344034005800a14740064005800a0234006403f8006269200bc3e9009d00360068005002d00dea518d76801b2ff40064017801a005c1ca8dcb001100b65f3804e802f2edc1aa8c13001a001c31d8037193a2d5c67d8d6d003a028c6ba400d99f6005c006802d000a35b40068b531a5a319c16b803f008a2edc10b8059829e014e1f5804e808b003401c403f96a634b409a804f0c7a0fac03e82b71aea1eac01c8bb6806b0fb45b78478805b0014016800d00a900b60068b56802f0d540068005182500361aa800d0a7a010c00685310a7a2b7c006853d002e297c55082d7018a0c7c5748217018d) (ReplayFast.packedGroup 5 0x40698a57008a24dc0088029003a014200dc00101a6003c01b835b0e46295c022807d0076000c213835511ae1b4c33c867f0d4e525c032862328f2233c0109033012a1e1405d84c7001a13d4321808f0056279400f805300e60bdc52440038002011426d85d5000602b4011801b07be02fc34180d300ca2b52011c001008a10a43418034800b038c002401d86aa00dc0008045011e00ac023801d1edd000e000804501fa151406983cf0002136c065835b01fa011422d80ef0056023c7c780230e4601f41aa80bb00a6001c389800306b61a0ca4b806480af031403c80d480a7000402291851f4201e403d403f802a000402280f5011e00ac8d4803f22bd0146006808a806701e42f1401d93aa3c1c04e8b4280030d540698cfb001200dc02c801d14420244054821700a600043df839100de0e7c16c84750fc21fe4618803300a1014e77f801d80ae002467d805916360e4439a873700be16d402d8735000233ec01b805306aa03ac00e86b726e626ac31c824b015d017e0048b1b0e6e1cd41c8835501a602c402f85b501d60074679405f8b6a016e0f48de501ed016600480590a663bfa02cc0090a66015e0048cfb006e014c7a6835514160d544f280471e0e3cec16a400587320012028c07d056e0052026c9d51686011c78380171b0101264f280731189011e4f282170079002e00a809900a201a404f80570015011629680fa80871f7c1078280807f1114030403d81a6275201ac0e901b2037c162401d805e2c6c1c5835b1e12020c06b83b5003a050c584402f8032002200fd037205a019c81e40198a6214dc778835d06aa000467d94c117fa195c0a580471ac204c481083ff025e406c07c901c800300041ae853d07820e2c064801f06aa03f4000853d11de0d74a6685311de200640708a8480330d544d3891506ae006401792de800300d407e801f06aa01d4532835b009200fc021809f007a00540008cfb006e0e4478485bb073e03042c1804517ee0c5444386c1117e1d0a022c3550d2e015c03886b4807b007c1aa804501fa007401e83a305b603042c1875301ce33ec15b80a3006e01f402989988087007c1aa8035007e03f403a8a65018e04d402c82d919f600dc1c88053042e0e7c0368015056e01f4019853300850126034813500a900fe1aa80fd003e1efc03a403586aa03f400f807516360e2c1ad8f09072200d491d86b7010600740a18fc8806b007c1aa80fd00ea29940638a2119f600dc10b8391163600d4055812d00be033405c83ff017a35f47b381e1034205fa00fc57b19f60e5c0968d030386263c1e0807703c6427c07e801f0092029c4d5921d006e))) (q (ReplayFast.packedGroup 4 0xc32686b9000a0e2c0008045010d001601e8cfb0006002435482b70c9a0d5400080d3008a46fc002923b0111001600080b90d76018c0d080411c7e00fc006800480130004022807e800733ec00e8001008a01fc1aa807d000600740008021006e011401d8015008e002434c803700fa003c0194009803a0234004801d168600dc0698355001e036c02640098002007402280d100123d3400080d30006011467d800f06aa00dc585801d00fa00ec00a85bf00f2006c003800b13aa085c01680b30bc5006e03e807900120d6c000804519f615f434682eb161600741aa800301a63854025801b0c8637d48c2808f001a02140288a1302fe1d4401881a108fe0a0401289d4803700040018cfb001e0d5401b8b0b003a0054023804880071a0c00080fd00360004069857d0e46295c05a80450006109c03e801f011e00ac0118007069a015c8c2402386aa2794000801b01a615f4585872314ae02d400f8021099e01f403c8045011e33ec01b85b9007601cc9a5402180020114068401f8afa011400680f1002203c4028401d81fa000200dc001008a006c01785448037000467d85390006006c000872314ae034c04b8e5b113e038c0068065126e1adc3538ce901da009c1c892cf03d2021200dc01b0d4a1ada00dc01b0daa1b841ad8723292e) (q (ReplayFast.packedGroup 3 0x26fc000835f0cae004a002c0010a7a0062001c00117fa000477880030a76195c35c8ff1000a3f24067400580023bc432b80dc8007000432b800100060d5429d94c506ba4fe436b86d501263c241df94971d2617d427e923b00ba1f2a001c51d0003007400080030c9a3582000c039000600143878007007a034c15b864d09d60b7c1a6804300020202002c003056e19340028039000300541aa8cfb006e00f40018009009e1aec35c87330d2e1aa45a185bb0002011406d80c3011a02940508217013602740068927088600440284009802a2d0c00b800b0e8e01a400480548017030c0508009842e11ec4a889b4800b) (ReplayFast.packedGroup 0 0x41ae8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36325 : (runProg 6 (evenMask 217) (s36325,get4 s36325 0) p36325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h96 h100 h104 h108 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7092,(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),Z5378,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩⟩,⟨⟨(R u84 Z181 84),Z3801,Z7275,(R u84 Z181 84)⟩,⟨Z1074,(R Z4782 u12 12),Z1074,Z1074⟩,⟨Z1959,(R Z5508 u127 127),Z1959,Z1959⟩,⟨Z2771,Z6762,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z343 7),(R Z4030 u12 12),Z7506,(R u7 Z343 7)⟩,⟨Z1317,(R (R Z4900 u12 12) u127 127),Z1317,Z1317⟩,⟨Z2204,(R Z5716 u127 127),Z2204,Z2204⟩,⟨(R u57 Z3032 57),Z6871,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4366 u127 127),Z7748,(R Z593 u80 80)⟩,⟨Z1495,Z5213,Z1495,Z1495⟩,⟨(R u126 Z2394 126),(R Z5842 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3651,Z7135,(R u65 Z22 65)⟩,⟨Z897,Z4654,Z897,Z897⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨Z2652,(R Z6610 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z269,Z3840,Z7310,Z269⟩,⟨(R Z1124 u88 88),(R Z4805 u12 12),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,(R Z6795 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z424 65),Z4095,Z7549,(R u65 Z424 65)⟩,⟨Z1364,Z4955,Z1364,Z1364⟩,⟨Z2230,(R Z5746 u127 127),Z2230,Z2230⟩,⟨(R Z3119 u128 128),Z6894,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z650,(R Z4420 u127 127),Z7822,Z650⟩,⟨Z1564,Z5263,Z1564,Z1564⟩,⟨(R Z2450 u127 127),Z5954,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3454,Z6998,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R Z7173 u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z4696,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1842 u44 44),(R Z5445 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2680,Z6723,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),Z3887,Z7359,(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z4843 u12 12) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5661 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),(R Z6818 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z479,Z4226,Z7612,Z479⟩,⟨Z1394,(R Z5011 u127 127),Z1394,Z1394⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5781,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨(R Z700 u80 80),(R Z4508 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R Z5297 u127 127),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨(R u57 Z2521 57),Z6032,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z7025,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R Z7222 u104 104),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4744 u12 12),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1919,Z5479,Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z6742,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4002 u12 12) u100 100),(R Z7445 u80 80),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R Z4869 u12 12),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z5689 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6848,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z523,Z4294,Z7686,Z523⟩,⟨(R u84 Z1440 84),Z5045,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,Z5812,Z2336,Z2336⟩,⟨Z3351,(R Z6939 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R Z4550 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5353 u100 100),Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z6146,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3563,Z7062,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7102 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4619 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z5388,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2633,(R Z6502 u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,(R Z7285 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z4788 u12 12),Z1079,Z1079⟩,⟨(R Z1971 u104 104),(R (R Z5531 u100 100) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2807 126),Z6769,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,(R Z4041 u12 12),Z7511,Z387⟩,⟨Z1336,Z4931,Z1336,Z1336⟩,⟨(R Z2210 u44 44),(R Z5724 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3047 121),(R Z6877 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z620,Z4383,(R Z7754 u104 104),Z620⟩,⟨Z1499,Z5233,Z1499,Z1499⟩,⟨Z2407,Z5848,Z2407,Z2407⟩,⟨Z3422,(R Z6977 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7145,(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z4667,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u100 100),Z5408,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,(R Z6654 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z286,Z3859,Z7326,Z286⟩,⟨Z1129,(R (R Z4814 u12 12) u100 100),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5571 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2857 120),Z6800,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4115,Z7588,(R u65 Z431 65)⟩,⟨Z1378,Z4964,Z1378,Z1378⟩,⟨Z2241,Z5759,Z2241,Z2241⟩,⟨(R u126 Z3197 126),Z6899,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,(R Z4477 u100 100),Z7840,Z654⟩,⟨(R Z1578 u32 32),Z5273,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3469,Z7003,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7185,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z4707 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,(R (R Z5453 u100 100) u127 127),Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z6728,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z314 7),Z3931,Z7380,(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4848 u12 12) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5670 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6824 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z488,Z4246,(R Z7633 u88 88),Z488⟩,⟨(R u96 Z1421 96),(R Z5020 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2295,(R Z5788 u127 127),Z2295,Z2295⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6923,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z705,Z4514,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6082 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3522,(R Z7042 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R Z7233 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4749 u12 12),Z1032,Z1032⟩,⟨Z1923,(R Z5487 u127 127),Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z6748,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4008 u12 12),(R Z7454 u80 80),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z4877 u12 12),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5694 u100 100),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6856,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z535,Z4308,(R Z7698 u88 88),Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5052,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨Z3357,Z6952,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),Z4556,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5359 u100 100),Z1724,Z1724⟩,⟨(R (R Z2586 u54 54) u58 58),Z6206,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3569,(R Z7072 u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7113 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4624,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨Z2640,Z6538,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R (R Z7296 u80 80) u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4793 u12 12),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,Z5549,Z1975,Z1975⟩,⟨(R u126 Z2815 126),(R Z6774 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4047 u12 12) u127 127),Z7524,(R u1 Z396 1)⟩,⟨Z1341,Z4941,Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z5734,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3060 121),(R Z6886 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z631,Z4392,Z7767,Z631⟩,⟨(R u126 Z1536 126),(R Z5249 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,(R Z5856 u127 127),Z2423,Z2423⟩,⟨Z3428,(R Z6984 u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7151,(R u65 Z31 65)⟩,⟨Z928,(R Z4672 u127 127),Z928,Z928⟩,⟨Z1822,(R Z5414 u127 127),Z1822,Z1822⟩,⟨Z2662,Z6714,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3864,Z7336,Z293⟩,⟨(R u7 Z1139 7),(R Z4820 u12 12),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z5580 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2905 120),Z6808,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z450,Z4191,(R Z7592 u104 104),Z450⟩,⟨Z1386,(R Z4991 u100 100),Z1386,Z1386⟩,⟨(R u108 Z2274 108),Z5768,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3206 126),Z6904,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4486 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1584 96),Z5283,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u64 Z2474 64),Z5990,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3475,Z7013,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7203,(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),(R Z4720 u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1897,Z5459,Z1897,Z1897⟩,⟨(R u120 Z2703 120),Z6734,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3975 u12 12),(R Z7405 u80 80),(R u71 Z318 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z4858 u12 12) u127 127),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u57 Z2097 57),(R Z5674 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),(R Z6833 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z492,(R Z4252 u127 127),Z7645,Z492⟩,⟨(R u96 Z1427 96),Z5029,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5796,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z6929,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4530,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5312 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6110 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,Z7054,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,Z7250,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z4772 u12 12) u100 100),Z1051,Z1051⟩,⟨Z1931,Z5492,Z1931,Z1931⟩,⟨Z2757,Z6752,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),(R Z4014 u12 12),(R (R Z7469 u80 80) u104 104),(R u7 Z335 7)⟩,⟨Z1282,(R Z4885 u12 12),Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5700 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨Z544,Z4340,(R Z7715 u88 88),Z544⟩,⟨Z1475,Z5197,Z1475,Z1475⟩,⟨(R u126 Z2380 126),Z5830,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6957,Z3375,Z3375⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4570,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1735,Z5366,Z1735,Z1735⟩,⟨Z2598,(R Z6326 u80 80),Z2598,Z2598⟩,⟨Z3581,(R Z7076 u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7126 u88 88),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z4647 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z5398,Z1788,Z1788⟩,⟨Z2646,Z6574,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3833,(R Z7300 u80 80),Z247⟩,⟨Z1110,(R (R Z4798 u12 12) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z5558 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,(R Z6786 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),Z4086,(R Z7541 u104 104),(R u65 Z415 65)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨(R u108 Z2223 108),Z5739,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 Z3089 64),(R Z6890 u88 88),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z644,Z4408,Z7801,Z644⟩,⟨(R u126 Z1544 126),(R (R Z5257 u100 100) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2431,Z5864,Z2431,Z2431⟩,⟨Z3445,(R Z6990 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7156,Z35⟩,⟨(R Z942 u20 20),Z4687,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,Z5425,Z1830,Z1830⟩,⟨Z2666,Z6718,Z2666,Z2666⟩⟩,⟨⟨Z297,Z3880,Z7354,Z297⟩,⟨(R u7 Z1146 7),(R (R Z4838 u12 12) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z5655 u100 100),Z2041,Z2041⟩,⟨(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),Z6812,(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4211,Z7602,(R Z462 u12 12)⟩,⟨Z1390,Z5003,Z1390,Z1390⟩,⟨(R u108 Z2281 108),(R Z5773 u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6909,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z686,(R Z4496 u100 100),Z686,Z686⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5291 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u57 Z2509 57),Z6006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7017 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7210 u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z1012 84),(R Z4736 u12 12),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1902,Z5466,Z1902,Z1902⟩,⟨Z2719,Z6738,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R Z3988 u12 12),(R Z7427 u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z4864 u12 12),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5680 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6842,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4275,(R Z7668 u104 104),(R Z517 u12 12)⟩,⟨(R u84 Z1434 84),Z5037,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2323,Z5805,Z2323,Z2323⟩,⟨Z3326,(R Z6934 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4539,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5333,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6126 u88 88),Z2560,Z2560⟩,⟨Z3547,Z7058,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3786,Z7265,(R Z163 u12 12)⟩,⟨Z1067,(R Z4777 u12 12),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z5501,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2766,Z6757,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z339 7),(R Z4022 u12 12),Z7493,(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4893 u12 12) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2175 108),(R (R Z5707 u100 100) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3022 57),Z6866,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z582 108),Z4352,Z7741,(R u108 Z582 108)⟩,⟨Z1484,Z5203,Z1484,Z1484⟩,⟨(R u126 Z2388 126),(R Z5837 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z6963,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4590,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5371,Z1755,Z1755⟩,⟨Z2611,Z6390,Z2611,Z2611⟩,⟨Z3589,Z7085,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7093,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z5380,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2625,(R Z6430 u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u84 Z184 84),Z3803,Z7276,(R u84 Z184 84)⟩,⟨Z1075,(R (R Z4783 u12 12) u127 127),Z1075,Z1075⟩,⟨Z1960,(R Z5523 u100 100),Z1960,Z1960⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6764 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4031 u12 12),(R Z7507 u104 104),(R u7 Z344 7)⟩,⟨Z1322,(R (R Z4903 u12 12) u127 127),Z1322,Z1322⟩,⟨Z2206,Z5718,Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z6872,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R Z4368 u127 127),(R Z7749 u104 104),Z599⟩,⟨Z1496,Z5215,Z1496,Z1496⟩,⟨Z2401,Z5843,Z2401,Z2401⟩,⟨Z3413,Z6974,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3658,Z7137,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),Z4655,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),Z5404,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,Z6618,Z2655,Z2655⟩⟩,⟨⟨Z270,Z3841,Z7313,Z270⟩,⟨(R Z1125 u88 88),(R Z4807 u12 12),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1993 7),Z5567,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2852 120),Z6796,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4100,(R Z7558 u104 104),(R u65 Z427 65)⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨Z2233,Z5748,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6895,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z651,(R Z4469 u100 100),(R Z7825 u104 104),Z651⟩,⟨Z1566,Z5266,Z1566,Z1566⟩,⟨(R Z2451 u127 127),Z5958,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3455,Z6999,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7175,(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4703,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R Z5447 u100 100),Z1871,Z1871⟩,⟨(R Z2687 u56 56),Z6724,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3895 u12 12),Z7370,(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z4844 u12 12) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R (R Z5662 u100 100) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),Z6820,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z481,Z4227,(R Z7613 u104 104),Z481⟩,⟨Z1398,Z5014,Z1398,Z1398⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5782 u127 127),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3237 u61 61),Z6919,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4510 u100 100) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z6054,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3754,(R Z7227 u88 88),Z88⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4745 u12 12),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1920,(R Z5480 u127 127),Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6743 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4004 u12 12) u100 100),(R Z7446 u80 80),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z4874 u12 12),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z5691 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z525,Z4299,(R Z7690 u88 88),Z525⟩,⟨Z1447,(R Z5046 u127 127),Z1447,Z1447⟩,⟨Z2339,(R Z5816 u127 127),Z2339,Z2339⟩,⟨Z3352,(R Z6940 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R Z4552 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R Z5354 u100 100),Z1714,Z1714⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6150 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3564,(R Z7063 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7105,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4620 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5389 u127 127),Z1765,Z1765⟩,⟨Z2634,(R Z6506 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,(R Z7293 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z4789 u12 12),Z1082,Z1082⟩,⟨(R Z1972 u104 104),Z5535,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6771,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4042 u12 12),(R Z7515 u88 88),(R u1 Z389 1)⟩,⟨Z1337,Z4932,Z1337,Z1337⟩,⟨(R Z2212 u44 44),Z5730,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3048 121),Z6881,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,Z4384,Z7758,Z621⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5234 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2409,(R Z5849 u127 127),Z2409,Z2409⟩,⟨Z3424,Z6979,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7147 u104 104),(R u65 Z28 65)⟩,⟨Z909,Z4668,Z909,Z909⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2659,Z6662,Z2659,Z2659⟩⟩,⟨⟨Z287,Z3861,Z7329,Z287⟩,⟨(R u7 Z1132 7),(R Z4816 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5575,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R Z6801 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z436,Z4116,Z7589,Z436⟩,⟨Z1379,(R Z4965 u127 127),Z1379,Z1379⟩,⟨(R u108 Z2269 108),(R Z5760 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3199 126),Z6900,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z657,(R Z4478 u100 100),(R Z7846 u104 104),Z657⟩,⟨(R u96 Z1580 96),Z5275,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2462 64),Z5978,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3470,Z7009,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7189 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z4708 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R u120 Z2697 120),Z6731,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z315 7),Z3939,Z7387,(R u7 Z315 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4849 u12 12),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2089 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6826,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z489,Z4247,(R Z7636 u88 88),Z489⟩,⟨(R u84 Z1422 84),Z5022,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2308,Z5789,Z2308,Z2308⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6924,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4519,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1680,(R Z5306 u127 127),Z1680,Z1680⟩,⟨(R u121 Z2541 121),Z6090,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7046,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R Z7241 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z4750 u12 12) u127 127),Z1044,Z1044⟩,⟨Z1924,Z5488,Z1924,Z1924⟩,⟨Z2748,(R Z6749 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z4010 u12 12),(R Z7461 u80 80),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z4881 u12 12),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5696 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z540,(R Z4311 u127 127),(R (R Z7707 u88 88) u104 104),Z540⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5053 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,(R Z5822 u127 127),Z2346,Z2346⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4563,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1726,(R Z5361 u100 100),Z1726,Z1726⟩,⟨Z2587,(R Z6214 u104 104),Z2587,Z2587⟩,⟨Z3570,(R Z7073 u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7116,(R u1 Z15 1)⟩,⟨Z859,Z4628,Z859,Z859⟩,⟨Z1771,Z5395,Z1771,Z1771⟩,⟨Z2642,Z6542,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R Z7297 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4794 u12 12),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),(R Z5550 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2816 126),Z6777,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4068,(R Z7526 u104 104),(R u1 Z398 1)⟩,⟨Z1346,Z4942,Z1346,Z1346⟩,⟨(R u108 Z2220 108),Z5736,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3069 u127 127),Z6887,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z632,Z4396,(R Z7777 u104 104),Z632⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5251 u100 100),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2426,Z5858,Z2426,Z2426⟩,⟨Z3430,(R Z6985 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7152,(R u65 Z32 65)⟩,⟨Z935,Z4679,Z935,Z935⟩,⟨Z1824,(R Z5417 u127 127),Z1824,Z1824⟩,⟨Z2663,Z6715,Z2663,Z2663⟩⟩,⟨⟨Z294,Z3866,(R Z7338 u104 104),Z294⟩,⟨(R u7 Z1141 7),(R Z4821 u12 12),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5582,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R Z2925 u104 104) 120) u128 128),Z6809,(R (R u120 (R Z2925 u104 104) 120) u128 128),(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩⟩,⟨⟨Z458,Z4199,Z7594,Z458⟩,⟨Z1387,(R Z4995 u100 100),Z1387,Z1387⟩,⟨(R u108 Z2275 108),Z5769,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 Z3207 126),Z6905,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4487 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1585 96),(R Z5284 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u108 Z2481 108),Z5994,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3489,Z7014,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7204 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z1006 84),(R Z4731 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1898,Z5460,Z1898,Z1898⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6735,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3976 u12 12),(R Z7413 u80 80),(R u71 Z319 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z4860 u12 12),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u57 Z2099 57),(R Z5675 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),(R (R Z6834 u88 88) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4260,Z7650,Z493⟩,⟨(R u84 Z1428 84),Z5034,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5797,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,Z6930,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5320,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6114,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7055,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R Z7252 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z4773 u12 12),Z1054,Z1054⟩,⟨Z1937,(R Z5493 u127 127),Z1937,Z1937⟩,⟨Z2758,(R Z6753 u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R Z4015 u12 12),(R Z7471 u80 80),(R u7 Z336 7)⟩,⟨Z1288,(R Z4887 u12 12),Z1288,Z1288⟩,⟨(R u108 Z2164 108),(R (R Z5701 u100 100) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3019 57),Z6862,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,Z4342,Z7734,Z545⟩,⟨Z1476,Z5198,Z1476,Z1476⟩,⟨(R u126 Z2382 126),(R Z5831 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,Z6958,Z3376,Z3376⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4583,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1743,Z5367,Z1743,Z1743⟩,⟨Z2602,(R (R Z6330 u80 80) u104 104),Z2602,Z2602⟩,⟨Z3583,(R (R Z7077 u80 80) u104 104),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7129,(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R Z4648 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,Z5399,Z1790,Z1790⟩,⟨Z2647,Z6578,Z2647,Z2647⟩⟩,⟨⟨Z263,Z3835,(R Z7301 u80 80),Z263⟩,⟨Z1119,(R (R Z4801 u12 12) u100 100),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z5559,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),(R (R Z6788 u80 80) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4087,Z7543,(R u65 Z418 65)⟩,⟨Z1358,Z4947,Z1358,Z1358⟩,⟨(R u108 Z2224 108),Z5741,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6891,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z646,Z4415,(R Z7809 u104 104),Z646⟩,⟨(R u126 Z1545 126),Z5258,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,(R Z5865 u127 127),Z2438,Z2438⟩,⟨Z3446,Z6993,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R Z7158 u104 104),(R u1 Z36 1)⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨Z2668,Z6719,Z2668,Z2668⟩⟩,⟨⟨Z298,Z3881,Z7355,Z298⟩,⟨(R u7 Z1148 7),(R (R Z4839 u12 12) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2043,(R Z5656 u100 100),Z2043,Z2043⟩,⟨(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R Z6813 u104 104),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4215,Z7605,(R Z464 u12 12)⟩,⟨Z1391,Z5005,Z1391,Z1391⟩,⟨(R u108 Z2284 108),Z5775,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u64 Z3219 64),Z6910,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z695,(R Z4499 u100 100),Z695,Z695⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5292,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6010 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7019,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7212,(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R (R Z4739 u12 12) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1903,Z5471,Z1903,Z1903⟩,⟨Z2731,Z6739,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R Z3992 u12 12),(R Z7428 u80 80),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z4866 u12 12),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5685 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),(R Z6843 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4278,(R Z7673 u104 104),(R Z518 u12 12)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5038,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2330,(R Z5806 u127 127),Z2330,Z2330⟩,⟨Z3333,(R Z6936 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4546,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5338,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6134,Z2563,Z2563⟩,⟨Z3548,Z7059,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3787,(R Z7267 u104 104),(R Z164 u20 20)⟩,⟨Z1070,(R Z4778 u12 12),Z1070,Z1070⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5502 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2767,Z6758,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z340 7),(R Z4023 u12 12),Z7498,(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4896 u12 12),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z5710,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3029 57),Z6867,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4356,Z7742,(R u108 Z587 108)⟩,⟨Z1485,Z5206,Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z5838,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z6964,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4592,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5372 u127 127),Z1756,Z1756⟩,⟨Z2613,Z6410,Z2613,Z2613⟩,⟨Z3591,Z7088,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7097,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z5381 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2629,(R Z6474 u104 104),Z2629,Z2629⟩⟩,⟨⟨(R Z189 u100 100),Z3805,(R Z7278 u104 104),(R Z189 u100 100)⟩,⟨Z1076,(R Z4784 u12 12),Z1076,Z1076⟩,⟨Z1968,(R Z5525 u100 100),Z1968,Z1968⟩,⟨(R u126 Z2803 126),Z6766,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4032 u12 12),Z7509,(R u71 Z361 71)⟩,⟨Z1326,(R Z4925 u100 100),Z1326,Z1326⟩,⟨Z2207,Z5719,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R Z6875 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,(R Z4375 u100 100),Z7751,Z609⟩,⟨Z1497,Z5220,Z1497,Z1497⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3415,Z6975,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,Z7138,(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z4659,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z5406,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6630,Z2656,Z2656⟩⟩,⟨⟨Z271,Z3854,Z7322,Z271⟩,⟨(R Z1126 u88 88),(R Z4811 u12 12),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1995 7),Z5568,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2854 120),Z6798,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4113,Z7568,(R u65 Z428 65)⟩,⟨Z1373,Z4957,Z1373,Z1373⟩,⟨Z2234,(R Z5749 u127 127),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6896 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z652,(R Z4470 u100 100),Z7830,Z652⟩,⟨(R Z1574 u32 32),(R Z5267 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2452 u127 127),Z5962,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7181,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4704,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R Z5448 u100 100),Z1879,Z1879⟩,⟨(R u120 Z2693 120),Z6725,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z309 7),Z3918,Z7377,(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z4845 u12 12) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),(R Z5665 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),Z6821,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,Z4236,Z7615,Z485⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5017,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5784,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6920,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4511 u100 100) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z6074,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z7228,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z4746 u12 12),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1921,Z5481,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),Z6745,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4006 u12 12),(R (R Z7448 u80 80) u104 104),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R (R Z4875 u12 12) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R (R Z5692 u100 100) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z6850,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z526,Z4306,(R (R Z7692 u88 88) u104 104),Z526⟩,⟨Z1461,Z5049,Z1461,Z1461⟩,⟨Z2342,Z5817,Z2342,Z2342⟩,⟨Z3353,Z6947,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4554,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,(R Z5356 u100 100),Z1717,Z1717⟩,⟨(R Z2584 u58 58),Z6158,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3566,(R Z7068 u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7110,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4622,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5390,Z1767,Z1767⟩,⟨Z2635,(R Z6510 u88 88),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R Z7294 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z4790 u12 12),Z1088,Z1088⟩,⟨(R Z1973 u104 104),Z5540,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6772,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4044 u12 12),(R Z7516 u88 88),(R u1 Z392 1)⟩,⟨Z1339,Z4935,Z1339,Z1339⟩,⟨(R u108 Z2216 108),Z5732,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3058 121),Z6884,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,Z4387,(R Z7760 u104 104),Z625⟩,⟨(R u126 Z1533 126),(R Z5247 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2411,(R Z5852 u127 127),Z2411,Z2411⟩,⟨Z3425,Z6980,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7149,(R u65 Z29 65)⟩,⟨Z915,(R Z4670 u127 127),Z915,Z915⟩,⟨Z1819,(R Z5411 u127 127),Z1819,Z1819⟩,⟨Z2660,(R Z6678 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z288,Z3862,(R Z7332 u88 88),Z288⟩,⟨(R u7 Z1135 7),(R Z4817 u12 12),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5576 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z6803,Z2863,Z2863⟩⟩,⟨⟨Z440,(R Z4119 u127 127),Z7590,Z440⟩,⟨Z1384,Z4977,Z1384,Z1384⟩,⟨(R u108 Z2271 108),Z5766,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3204 126),Z6901,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R Z4480 u100 100),Z663,Z663⟩,⟨(R u96 Z1581 96),(R Z5276 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2463,Z5982,Z2463,Z2463⟩,⟨Z3471,Z7010,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7195 u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1000 84),Z4715,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1895,Z5457,Z1895,Z1895⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6732,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3947,(R Z7399 u80 80),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4855 u12 12),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),(R Z5672 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),(R Z6829 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z490,Z4248,(R Z7637 u88 88),Z490⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5027,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2310,Z5794,Z2310,Z2310⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4520,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6106,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R Z7048 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R (R Z7243 u88 88) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z4768 u12 12),Z1046,Z1046⟩,⟨Z1925,Z5489,Z1925,Z1925⟩,⟨Z2749,Z6750,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),(R Z4011 u12 12),(R (R Z7463 u80 80) u104 104),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R Z4882 u12 12) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5697 u100 100) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z541,(R Z4312 u127 127),(R Z7710 u88 88),Z541⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5056 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2347,Z5826,Z2347,Z2347⟩,⟨Z3372,(R Z6954 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),Z4566,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,(R (R Z5362 u100 100) u127 127),Z1729,Z1729⟩,⟨Z2589,Z6266,Z2589,Z2589⟩,⟨Z3572,(R Z7074 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7121 u88 88),(R u1 Z16 1)⟩,⟨Z864,Z4643,Z864,Z864⟩,⟨Z1773,(R Z5396 u127 127),Z1773,Z1773⟩,⟨Z2644,Z6544,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R Z7298 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z4795 u12 12),Z1107,Z1107⟩,⟨Z1977,Z5552,Z1977,Z1977⟩,⟨(R u126 Z2818 126),(R Z6783 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4076 u100 100),Z7533,(R u1 Z401 1)⟩,⟨Z1347,Z4943,Z1347,Z1347⟩,⟨(R u108 Z2221 108),(R Z5737 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨Z635,Z4399,(R Z7798 u104 104),Z635⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5252 u100 100),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2428,(R Z5859 u127 127),Z2428,Z2428⟩,⟨Z3441,(R Z6986 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,(R Z7153 u104 104),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z4680,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z5420,Z1825,Z1825⟩,⟨Z2664,(R Z6716 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z295,Z3868,Z7340,Z295⟩,⟨(R u7 Z1143 7),(R Z4824 u12 12),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5583 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z6810,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨Z459,Z4200,Z7595,Z459⟩,⟨Z1388,(R Z5000 u100 100),Z1388,Z1388⟩,⟨(R u108 Z2278 108),Z5770,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 Z3208 126),(R Z6906 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z683,(R Z4490 u100 100),Z683,Z683⟩,⟨(R Z1605 u127 127),Z5285,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5998,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3491,Z7015,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7205,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z4732 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,Z5462,Z1899,Z1899⟩,⟨(R u84 Z2707 84),Z6736,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3982 u12 12),(R Z7416 u80 80),(R u71 Z320 71)⟩,⟨Z1235,(R Z4862 u12 12),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z5678 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),Z6840,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4267 u100 100),Z7661,(R Z514 u12 12)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5035 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5800,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z6931,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4532,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5325,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6118,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,Z7056,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z7258,Z141⟩,⟨Z1058,(R Z4774 u12 12),Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),Z5497,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,Z6754,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R Z4019 u12 12),(R Z7472 u80 80),(R u7 Z337 7)⟩,⟨Z1290,(R (R Z4888 u12 12) u127 127),Z1290,Z1290⟩,⟨(R u108 Z2166 108),(R Z5703 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 Z576 108),Z4343,(R Z7736 u104 104),(R u108 Z576 108)⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨(R u126 Z2384 126),Z5833,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨Z1744,Z5368,Z1744,Z1744⟩,⟨Z2607,Z6374,Z2607,Z2607⟩,⟨Z3585,Z7083,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7130,(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z4650,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨Z2649,(R Z6582 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z267,Z3837,Z7308,Z267⟩,⟨Z1121,(R Z4802 u12 12),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z5564,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u56 56),(R Z6791 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4088,Z7545,(R u65 Z421 65)⟩,⟨Z1361,Z4950,Z1361,Z1361⟩,⟨(R u108 Z2225 108),(R Z5742 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3105 108),Z6892,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z647,Z4416,(R Z7810 u104 104),Z647⟩,⟨(R u126 Z1546 126),Z5261,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u127 127),(R Z5868 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3447,Z6994,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R Z7164 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z4691 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1834,(R Z5430 u127 127),Z1834,Z1834⟩,⟨Z2669,(R Z6720 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z302 7),Z3882,Z7356,(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z4840 u12 12) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,(R Z5657 u100 100),Z2048,Z2048⟩,⟨(R u57 Z2939 57),Z6815,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z470,Z4218,(R Z7607 u104 104),Z470⟩,⟨Z1392,Z5006,Z1392,Z1392⟩,⟨(R u108 Z2287 108),Z5777,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u64 Z3220 64),Z6911,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z696,(R Z4500 u100 100),Z696,Z696⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5294,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨(R u57 Z2515 57),Z6018,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z7020,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7217,(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4741 u12 12),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1905,(R Z5472 u127 127),Z1905,Z1905⟩,⟨Z2735,Z6740,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z3995 u12 12),(R (R Z7434 u80 80) u88 88),(R u71 Z325 71)⟩,⟨(R u57 Z1250 57),(R (R Z4867 u12 12) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R (R Z5686 u100 100) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6845,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z519,Z4279,Z7675,Z519⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5040,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2332,Z5809,Z2332,Z2332⟩,⟨Z3337,(R Z6937 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5339 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6138,Z2570,Z2570⟩,⟨Z3550,Z7060,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3789,Z7270,(R (R Z166 u12 12) u20 20)⟩,⟨Z1072,(R Z4779 u12 12),Z1072,Z1072⟩,⟨Z1955,Z5504,Z1955,Z1955⟩,⟨Z2769,(R Z6759 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z341 7),(R Z4026 u12 12),Z7502,(R u7 Z341 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4897 u12 12) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2187,Z5713,Z2187,Z2187⟩,⟨(R u57 Z3030 57),Z6868,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 Z588 108),Z4363,(R Z7743 u104 104),(R u108 Z588 108)⟩,⟨Z1487,(R Z5207 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z5839,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z6965,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),Z4594,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,Z5375,Z1758,Z1758⟩,⟨Z2619,Z6412,Z2619,Z2619⟩,⟨Z3593,Z7089,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7100,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4618 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5383,Z1763,Z1763⟩,⟨Z2632,Z6488,Z2632,Z2632⟩⟩,⟨⟨Z194,Z3806,(R Z7284 u104 104),Z194⟩,⟨Z1077,(R (R Z4787 u12 12) u100 100),Z1077,Z1077⟩,⟨Z1969,(R Z5530 u100 100),Z1969,Z1969⟩,⟨(R u126 Z2806 126),Z6767,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R Z4036 u12 12),Z7510,(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨Z1328,Z4930,Z1328,Z1328⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R Z6876 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,Z4380,Z7752,Z615⟩,⟨Z1498,(R Z5221 u127 127),Z1498,Z1498⟩,⟨Z2404,(R Z5846 u127 127),Z2404,Z2404⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7140 u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z4666,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u100 100),(R Z5407 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,(R Z6634 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z284,Z3858,Z7325,Z284⟩,⟨(R Z1128 u88 88),(R (R Z4812 u12 12) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1996 7),Z5570,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2855 120),Z6799,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4114,(R Z7578 u88 88),(R u65 Z430 65)⟩,⟨Z1375,Z4959,Z1375,Z1375⟩,⟨Z2235,(R Z5752 u127 127),Z2235,Z2235⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6898,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z653,(R Z4472 u100 100),Z7831,Z653⟩,⟨(R Z1576 u32 32),Z5270,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2453 u127 127),(R Z5970 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3458,Z7002,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7183 u104 104),(R u1 Z42 1)⟩,⟨Z969,(R Z4706 u127 127),Z969,Z969⟩,⟨Z1883,(R Z5452 u100 100),Z1883,Z1883⟩,⟨Z2694,(R Z6726 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z310 7),(R Z3927 u100 100),(R Z7378 u104 104),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R (R Z4847 u12 12) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5668 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z487,Z4239,Z7622,Z487⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5019,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5785 u127 127),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6922,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4512 u100 100) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5302 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6078,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7041,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,Z7231,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z4747 u12 12),Z1023,Z1023⟩,⟨Z1922,Z5486,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z6746,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4007 u12 12),(R Z7450 u80 80),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z4876 u12 12),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z5693 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),Z6855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z529,Z4307,(R Z7695 u88 88),Z529⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5050 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z5818,Z2344,Z2344⟩,⟨Z3355,Z6951,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4555,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5357 u100 100),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z6202,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3568,(R Z7070 u80 80),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3627,Z7111,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4623,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5392,Z1768,Z1768⟩,⟨Z2637,(R (R Z6514 u88 88) u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3821,(R Z7295 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4792 u12 12),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u104 104),Z5544,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6773,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4046 u12 12) u127 127),(R Z7520 u88 88),(R u1 Z395 1)⟩,⟨Z1340,(R Z4936 u127 127),Z1340,Z1340⟩,⟨(R u108 Z2217 108),Z5733,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z628,Z4388,(R Z7761 u104 104),Z628⟩,⟨(R u126 Z1535 126),(R Z5248 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z5855,Z2413,Z2413⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7150,(R u65 Z30 65)⟩,⟨Z917,(R Z4671 u127 127),Z917,Z917⟩,⟨Z1821,Z5413,Z1821,Z1821⟩,⟨Z2661,Z6713,Z2661,Z2661⟩⟩,⟨⟨Z289,Z3863,Z7335,Z289⟩,⟨(R u7 Z1137 7),(R Z4819 u12 12),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5579,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u127 127),Z6806,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z447,(R Z4120 u127 127),Z7591,Z447⟩,⟨Z1385,(R Z4978 u127 127),Z1385,Z1385⟩,⟨(R u108 Z2272 108),(R Z5767 u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u126 Z3205 126),Z6903,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4484 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1582 96),Z5278,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u64 Z2464 64),(R Z5986 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3472,(R Z7011 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R (R Z7197 u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4716,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1896,Z5458,Z1896,Z1896⟩,⟨(R u84 Z2701 84),(R Z6733 u80 80),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3974 u12 12),(R Z7404 u80 80),(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4857 u12 12),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),(R Z5673 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z6832 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,(R Z4251 u127 127),(R Z7641 u88 88),Z491⟩,⟨(R u96 Z1426 96),(R Z5028 u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5795 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4527,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5309 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6108,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z7050,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z7249,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z4769 u12 12),Z1049,Z1049⟩,⟨Z1928,Z5490,Z1928,Z1928⟩,⟨Z2755,Z6751,Z2755,Z2755⟩⟩,⟨⟨Z334,(R Z4012 u12 12),(R Z7465 u80 80),Z334⟩,⟨(R u121 Z1280 121),(R Z4884 u12 12),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6860,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z543,Z4316,(R (R Z7713 u88 88) u104 104),Z543⟩,⟨Z1474,(R Z5196 u100 100),Z1474,Z1474⟩,⟨(R u126 Z2377 126),(R Z5827 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6956,Z3373,Z3373⟩⟩,⟨⟨(R Z782 u32 32),Z4567,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1734,Z5363,Z1734,Z1734⟩,⟨Z2596,(R Z6322 u80 80),Z2596,Z2596⟩,⟨Z3574,(R Z7075 u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R (R Z7123 u88 88) u104 104),(R u1 Z17 1)⟩,⟨Z882,Z4644,Z882,Z882⟩,⟨Z1787,Z5397,Z1787,Z1787⟩,⟨Z2645,(R Z6550 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R Z7299 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4797 u12 12),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5557,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,(R Z6785 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),Z4082,Z7539,(R u1 Z402 1)⟩,⟨Z1349,Z4945,Z1349,Z1349⟩,⟨(R u108 Z2222 108),Z5738,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 Z3078 64),Z6889,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z641,Z4404,Z7800,Z641⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5256 u100 100),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2429,(R Z5862 u127 127),Z2429,Z2429⟩,⟨Z3443,(R Z6989 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7155,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z4686,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5424,Z1828,Z1828⟩,⟨Z2665,Z6717,Z2665,Z2665⟩⟩,⟨⟨Z296,Z3875,(R Z7346 u88 88),Z296⟩,⟨(R u7 Z1145 7),(R (R Z4825 u12 12) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z5586 u127 127),Z2035,Z2035⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),Z6811,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4207 u100 100),Z7596,(R Z461 u12 12)⟩,⟨Z1389,(R (R Z5001 u100 100) u127 127),Z1389,Z1389⟩,⟨(R u108 Z2280 108),Z5772,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3209 126),Z6907,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z684,(R Z4491 u100 100),Z684,Z684⟩,⟨(R u96 Z1633 96),Z5290,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2507,Z6002,Z2507,Z2507⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7208,(R u65 Z66 65)⟩,⟨(R u84 Z1011 84),(R Z4734 u12 12),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1900,(R Z5463 u127 127),Z1900,Z1900⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6737 u88 88),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3984 u12 12),(R (R Z7418 u80 80) u104 104),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z4863 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6841,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4271,Z7666,(R Z515 u12 12)⟩,⟨(R u96 Z1432 96),Z5036,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2321 u61 61),(R Z5801 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,(R Z6932 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4536,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5326 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6122,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,(R Z7057 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3784,Z7262,(R (R Z162 u12 12) u20 20)⟩,⟨Z1060,(R Z4775 u12 12),Z1060,Z1060⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5498 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,Z6756,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R Z4020 u12 12),Z7491,(R u7 Z338 7)⟩,⟨Z1302,(R Z4892 u12 12),Z1302,Z1302⟩,⟨(R u108 Z2173 108),(R (R Z5704 u100 100) u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3021 57),(R Z6864 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4344,Z7738,(R u108 Z581 108)⟩,⟨Z1481,Z5202,Z1481,Z1481⟩,⟨(R u126 Z2386 126),(R Z5834 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6961,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4587 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5369,Z1746,Z1746⟩,⟨Z2608,(R Z6382 u104 104),Z2608,Z2608⟩,⟨Z3586,(R Z7084 u88 88),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7132 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z4651,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R Z5402 u127 127),Z1805,Z1805⟩,⟨Z2651,Z6602,Z2651,Z2651⟩⟩,⟨⟨Z268,Z3839,(R Z7309 u88 88),Z268⟩,⟨(R Z1123 u88 88),(R Z4803 u12 12),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1990 7),(R Z5565 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u56 56),Z6794,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4094,(R Z7547 u104 104),(R u65 Z422 65)⟩,⟨Z1363,(R Z4951 u127 127),Z1363,Z1363⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨(R u108 Z3117 108),Z6893,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z649,(R Z4419 u127 127),(R Z7811 u104 104),Z649⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨Z2449,(R Z5871 u127 127),Z2449,Z2449⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R Z7165 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z4692 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1837,(R Z5443 u100 100),Z1837,Z1837⟩,⟨Z2674,Z6721,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R Z7357 u104 104),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z4842 u12 12) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z5658 u100 100),Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z478,Z4220,Z7610,Z478⟩,⟨Z1393,Z5010,Z1393,Z1393⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5778 u127 127),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u64 Z3221 64),(R Z6912 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4506 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z5296,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7024,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7220,(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4743 u12 12),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1914,Z5474,Z1914,Z1914⟩,⟨Z2738,Z6741,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),(R Z3996 u12 12),(R (R Z7437 u80 80) u88 88),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R Z4868 u12 12),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5687 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),Z6846,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z522,Z4291,Z7685,Z522⟩,⟨(R u96 Z1439 96),(R Z5041 u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2334,(R Z5810 u127 127),Z2334,Z2334⟩,⟨Z3341,(R Z6938 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5352 u100 100),Z1706,Z1706⟩,⟨Z2576,Z6142,Z2576,Z2576⟩,⟨Z3551,Z7061,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3799,(R Z7273 u104 104),(R u84 Z179 84)⟩,⟨Z1073,(R Z4780 u12 12),Z1073,Z1073⟩,⟨Z1957,(R Z5505 u127 127),Z1957,Z1957⟩,⟨Z2770,Z6761,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z342 7),(R Z4028 u12 12),Z7505,(R u7 Z342 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4899 u12 12),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨(R u57 Z3031 57),(R Z6869 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z592 108),Z4364,Z7746,(R u108 Z592 108)⟩,⟨Z1490,Z5211,Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z5841,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6972,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),Z4595,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1759 u100 100),Z5376,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,Z6418,Z2620,Z2620⟩,⟨Z3594,(R Z7090 u104 104),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36325 ok36325)
