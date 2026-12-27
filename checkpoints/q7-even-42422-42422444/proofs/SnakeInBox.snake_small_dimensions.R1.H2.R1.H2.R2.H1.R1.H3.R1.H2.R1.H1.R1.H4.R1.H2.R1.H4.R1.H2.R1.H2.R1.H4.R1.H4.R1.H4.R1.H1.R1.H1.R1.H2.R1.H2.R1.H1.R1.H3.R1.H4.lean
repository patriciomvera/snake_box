import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 7674638259462424887334) (lf 90117)) (node (lf 10805829789) (lf 1117018060974129252) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 1044926382142177288) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 900799099506311300) (lf 3482023) (lf 1044943977952362558) (lf 900799099506311300)) (node (lf 58827831877675) (lf 8855473069064303984668) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 8265096213702441074752) (lf 114912455614601) (lf 114912455614601)) (node (lf 8781695141208057757862) (lf 7231871351402665394188) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 900814492534374444) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 1117010363385823272) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 8412670172889455689804) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 1044923084546768918) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101165808402568) (lf 981894679258415176) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576050203) (lf 9150548925446248644652) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068487) (lf 8855491115348650704982) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 8781415875692177211418) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3408193) (lf 1044949473899970598) (lf 1597573)) (node (lf 2886000675) (lf 774704900767809564) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 7822338323837052616762) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 8191291192222633558024) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3383707) (lf 8191291226307494019142) (lf 112711552868493)) (node (lf 1417261) (lf 900819985864507432) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 8855446067257749012544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117024664621449416) (lf 8781541968785162420236) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 1117021358502264872) (lf 1466515) (lf 1466515)) (node (lf 132505178595533) (lf 9150593979034708475980) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 1044931880639922198) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 1117004866834595916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 9150666019036560490540) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510256201) (lf 8634112177562782056544) (lf 6510256201) (lf 6510256201)) (node (lf 3293455) (lf 7674755346455666966554) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 127555698294832) (lf 1409392645)) (node (lf 125905692565667) (lf 8412553052910864777244) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 8855401027962940342330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474425509) (lf 8191020978444014092300) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 918839882200645672) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 8633995070778330677320) (lf 44535388921869) (lf 44535388921869)) (node (lf 876621) (lf 7010483405318030360596) (lf 876621) (lf 876621))) (node (node (lf 1745045) (lf 864793392365174842) (lf 1745045) (lf 1745045)) (node (lf 11437512784544503578646) (lf 7896071249239915102252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8855446076609906966672) (lf 9150548947436481200212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130743) (lf 8781532967083465801750) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361557) (lf 1117009265149542484) (lf 10537361557) (lf 10537361557)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 5682227753418909384712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 936849888300892192) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3539291) (lf 936853188446388286) (lf 188423)) (node (lf 127005338427555) (lf 8265096193911231774748) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 7527172407557188288576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 7231817308207136849932) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1140957193) (lf 116557292929064) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 8412724213885960978504) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 8191246162823429537812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 918839886428602432) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 9150639019429028773972) (lf 5704818709) (lf 5704818709)) (node (lf 16510730430) (lf 7010483408616565243930) (lf 16510730430) (lf 16510730430))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 8486466144289054965814) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034775) (lf 7231799291609604079624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 8781559994178788212768) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 891813892429758502) (lf 286727)) (node (lf 12953329821) (lf 1080990363466727526) (lf 12953329821) (lf 12953329821)) (node (lf 55531042054213) (lf 7527136375461634375738) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 882806691161735176) (lf 14967038111) (lf 14967038111))) (node (node (lf 352267) (lf 3473779) (lf 1044943978355015748) (lf 352267)) (node (lf 102816082665643) (lf 9150666010240467468316) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 9150539929242110165056) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404901) (lf 7453250294686092181516) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7674638256168252833928) (lf 954857688062918700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 1053962166686400552) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 6494001593950499291158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 32437539397651) (lf 1035937874518523976) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 8412724198492798189612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951430) (lf 8486511200076538052698) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 1044931880908357658) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3547567) (lf 7305703380186586021930) (lf 1204363)) (node (lf 15235063971) (lf 1053928081825529884) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 8633995063081749282874) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 5682263784414951669772) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046286980775231620) (lf 126452897726475) (lf 8781650087062056714310) (lf 7527046286980775231620)) (node (lf 3020251173) (lf 1026920777309929512) (lf 3020251173) (lf 3020251173)) (node (lf 129206375243971) (lf 9150611986836148224064) (lf 129206375243971) (lf 129206375243971)) (node (lf 58830516477995) (lf 8781587004781436207116) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1243008891726479364) (lf 963870384875814966) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550824099) (lf 7822239236948668891180) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 9150611993433217990732) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 936849887629803542) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 981901276059746388) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 9150422830154240180278) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1549291054145634376) (lf 9150639026026098540640) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 125905692565637) (lf 8265006121918684200988) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 8486511182484352008250) (lf 118210990497987) (lf 118210990497987)) (node (lf 127558718603428) (lf 5903633720499123699724) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1695889) (lf 1026906486007955484) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1026926274868150312) (lf 4228243499) (lf 4228243499)) (node (lf 5436448781) (lf 8265096218100487585864) (lf 5436448781) (lf 5436448781)) (node (lf 925741) (lf 7231871355800711905300) (lf 925741) (lf 925741))) (node (node (lf 47832447049751) (lf 954865384644313146) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 8633941012189639344172) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 8781541974282720559126) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 1035945571099918422) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8412634131997808754742) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843419) (lf 5682263782215928414216) (lf 1843419) (lf 1843419)) (node (lf 3391773) (lf 7674701306558673305632) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3342687) (lf 936856486981271620) (lf 1237127)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 8412616123096857378880) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 8781343810401557757964) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731785) (lf 123154362794024) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1080976068271767592) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8486529204579442917448) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 1044949472692011028) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416376981) (lf 981890281211904064) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 8633995055385167888428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295802005) (lf 9150566962934502342742) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8855419040162426601526) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 5903651732698609958920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 6494001601647080685604) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 7305793449980110340134) (lf 286739)) (node (lf 12953329809) (lf 1117019159478976523) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342723) (lf 8855301948771138011194) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338081) (lf 7305766411889671651336) (lf 6510338081) (lf 6510338081))) (node (node (lf 1400971) (lf 3408249) (lf 8191291225207982391364) (lf 1400971)) (node (lf 129205167038635) (lf 900814488306286632) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 8855401031261475225664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 1044931879968833548) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812127763) (lf 1008900883859898412) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1035951066443415592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418129) (lf 8855401037858544992332) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124760752) (lf 1044928582104989718) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 1117002667811340360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 9150593961442522431532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568553853078) (lf 9150621008329054142554) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1044942877098541098) (lf 1597587)) (node (lf 12013887651) (lf 7379472334386467536924) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 8265096210403906191418) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 774704907143184412) (lf 8781587038866296668234) (lf 647185)) (node (lf 97318390243469) (lf 900822184887795752) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 9150639008433912496192) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 6272586620770541846548) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10537312403) (lf 1008906381418037302) (lf 10537312403) (lf 10537312403)) (node (lf 12416491669) (lf 9150404810258172526636) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579089) (lf 8855491109851092566092) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147479) (lf 7305766419586253045782) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1026937272333533268) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 8855301946572114755638) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275530) (lf 9150621013826612281444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 7010555469509138186272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 8781541988576371720240) (lf 11074117765)) (node (lf 30239724216359) (lf 7822320292945868685340) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 8634103149472806371386) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 1053928084040663068) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 954873077803057192) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 9150539933640156676168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7305703368091958116372) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 1008908580172857402) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 7822320301741961707564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 8191291199919214952470) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375612447) (lf 1117010364661170262) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 7896161326730020814902) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843413) (lf 7305577260705321746440) (lf 1843413) (lf 1843413)) (node (lf 3178785) (lf 7674728328156437577760) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 1071965575314260038) (lf 40134926016521)) (node (lf 26940786663461) (lf 9150548916650155622428) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416069) (lf 7896125303430559924288) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526567) (lf 828750301761896460) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 128652189450280) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 1026937269984591912) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 8634112164368642523208) (lf 7449862223) (lf 7449862223)) (node (lf 16175194287) (lf 1044919786011836438) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805747849) (lf 1053947875249963072) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 8265096202707324796972) (lf 12953526455) (lf 12953526455)) (node (lf 6376054807) (lf 8855446079352376918102) (lf 6376054807) (lf 6376054807)) (node (lf 3252619) (lf 6272640667264605274138) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8634085132875273601078) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 6493974564656153624584) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 7674737338654227218470) (lf 1106053)) (node (lf 8265006124671624773776) (lf 1117021359509012586) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 8265042167208377647162) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 1044942874816839688) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 7674755370644922777670) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1008900880973791272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9150566950839874437184) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1044942875085275148) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1053967664244621352) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487312) (lf 8412724216084984234060) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 1035940071326973963) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816283967642) (lf 8855473077860397006892) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120885333) (lf 8486529217773582450784) (lf 8120885333) (lf 8120885333)) (node (lf 3162383) (lf 7453376403172240179226) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7674755355251759988778) (lf 872488965)) (node (lf 10773096719422698307588) (lf 8412535038512355262492) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 8855392020763685584954) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7231790286609372577804) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385055) (lf 864776899690758172) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 1026922976333217832) (lf 95119165653132) (lf 95119165653132)) (node (lf 8634058123378647646346) (lf 8043699260418551283784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207784521898) (lf 7305604288900155785236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14295408787) (lf 1053942377691824182) (lf 14295408787) (lf 14295408787)) (node (lf 12349374612) (lf 8855274919476792344620) (lf 12349374612) (lf 12349374612)) (node (lf 132506252353681) (lf 8412679184486756958292) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305586188) (lf 1053958870366240852) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309471) (lf 7896107283534492270646) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070923) (lf 9150639029324633423974) (lf 14967070923) (lf 14967070923)) (node (lf 3326231) (lf 8781442900588476366880) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 1044957171152568368) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 8633995046589074866204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 9150620990736868098106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012121219110) (lf 6125012663782550487052) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 100059182333963) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1053952271081603112) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 9150548940839411433544) (lf 13758931085) (lf 13758931085)) (node (lf 13503521126143666995246) (lf 936849887495585812) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429642899) (lf 1053944576715079738) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 8633977040986658373676) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 9150611997831264501844) (lf 14698569923) (lf 14698569923)) (node (lf 16577847487) (lf 6125039693076896153626) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228112407) (lf 1035947770391609434) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 8855392018564662329398) (lf 106115288670369) (lf 106115288670369)) (node (lf 1745053) (lf 8781316786604770230280) (lf 1745053) (lf 1745053)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083120300038) (lf 3285391) (lf 1071971072872398928) (lf 9740205152083120300038)) (node (lf 1333091880732508196) (lf 8634085118581622439964) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912455614661) (lf 8633995066380284166208) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 7453205258689818394636) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 136348770959400) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 981902372551442472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040730831) (lf 9150639012831959007304) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 7231844335302459260950) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302433935496) (lf 918844280247222279) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 8855392013067104190508) (lf 2039993) (lf 2039993)) (node (lf 52232641372183) (lf 8855464093750886432854) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 1053967666190827620) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8634103147273783115830) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 6494001586253917896712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326251) (lf 7674737337554715590692) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 8191147093527231856678) (lf 155653)) (node (lf 12953329823) (lf 1117018061242564708) (lf 12953329823) (lf 12953329823)) (node (lf 42336097181763) (lf 8855491097756464660534) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070927) (lf 7305676339897124077576) (lf 14967070927) (lf 14967070927))) (node (node (lf 1138699) (lf 3359091) (lf 1044949475510583358) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 9150620974244193681436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 8412670166292385923136) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 7453232280287582666764) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1008926169741606952) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 8486457149184428113996) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 8781370837496880168982) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 101165808386184) (lf 1008916276754251848) (lf 101165808386184) (lf 101165808386184)) (node (lf 1414164371814629418) (lf 8486484153190006341676) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976533143) (lf 9150639020528540401750) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 7305703371390492999706) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1044957170481479718) (lf 1204359)) (node (lf 11208532131) (lf 837755296490520604) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 7896125300132025040954) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1044949471886704648) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 9060024331) (lf 1044949476047454278) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 918834384642424872) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 8781559983183671934988) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1117024657037197352) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 8486529206778466173004) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 8781442895090918227990) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 1117004867103031372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 7822257256844736544822) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120967253) (lf 8855473106447699329120) (lf 8120967253) (lf 8120967253)) (node (lf 3326223) (lf 8191291202118238208026) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 1071957878195994672) (lf 4630618117)) (node (lf 15369281699) (lf 8855274910680699322396) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 9150548933142830039098) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 1044916486805815308) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 963856091224653852) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 954868679756480552) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 876589) (lf 7231844334202947633172) (lf 876589) (lf 876589))) (node (node (lf 10537312389) (lf 900822189115768890) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855446076609906933904) (lf 8412697198885266473044) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023655) (lf 7453376400973216923670) (lf 2023655) (lf 2023655))) (node (node (lf 88521223348365) (lf 1008923973335646294) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 7822338321638029361206) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 5903588682303826657288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 999900283084193824) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3162463) (lf 127556101013566) (lf 319495)) (node (lf 127005875298467) (lf 8412670146501176623132) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7305604284502109274124) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 117656804573224) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1026932871938015272) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 8634085142770878251080) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1044943975133790228) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7896026205551422750854) (lf 954868683179196480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 9150666041026793046100) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510599358) (lf 7231844337501482516506) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 8634040096878999814198) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690001951) (lf 7305586267904576503816) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 8191291205416773091360) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 936849888703545382) (lf 155659)) (node (lf 15100813469) (lf 1080990361923141643) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 7822284280641524072506) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 891813890416492552) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 614411) (lf 3539315) (lf 8781541999571487998020) (lf 614411)) (node (lf 129204361732267) (lf 819749693805658152) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 8043744292016778559552) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 828759097855049740) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 1080983764853276712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 8265105227498765598796) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 7305658333195195957270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 1053952273028038728) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 8486511174787770613804) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917328870719638) (lf 9150593986731289870426) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3178821) (lf 936849888971980842) (lf 1335435)) (node (lf 11476983971) (lf 1080949679992406044) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8855355991966666555450) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635))) (node (node (lf 139275) (lf 128652189450247) (lf 1071984267951456326) (lf 139275)) (node (lf 26941055082509) (lf 1080963973643681832) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 8855473088855513284672) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 5682272796012252938260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182981046450943836164) (lf 963870385144250422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 8043600165833586163756) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 8634112166567665778764) (lf 132505178579145) (lf 132505178579145)) (node (lf 135255098540210) (lf 999900282413105174) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236565) (lf 981901276328181844) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 7527136373262611120182) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1549304248956272712) (lf 9150666047623862812768) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3277077) (lf 6493992592248802672672) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 7674737344151785357360) (lf 11074084997)) (node (lf 15369281669) (lf 8855301932278463594524) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 8634085135074296856634) (lf 127007083520195) (lf 127007083520195)) (node (lf 1044961022799544484) (lf 6493929530858903093260) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1080969471201902632) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 8412670170690432434248) (lf 114912724082885) (lf 114912724082885)) (node (lf 827469) (lf 7305658332095684329492) (lf 827469) (lf 827469))) (node (node (lf 10256632915856606773254) (lf 954865384912748602) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 8855301941074556616748) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7674755344256643710998) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 8633995060882726027318) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794261) (lf 5903624711100845686792) (lf 1794261) (lf 1794261)) (node (lf 3440925) (lf 1044939577892519968) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3514795) (lf 127556503666756) (lf 1368199)) (node (lf 1035927981061849222) (lf 8265105201110486532124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 8633977051981774651456) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 6125039685380314759180) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473609) (lf 125353654517800) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 1117004865827602472) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731147) (lf 8634103157169387765832) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 5903651740395191353366) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805764233) (lf 1008911878707740736) (lf 10805764233) (lf 10805764233)) (node (lf 12953526455) (lf 8855355984270085161004) (lf 12953526455) (lf 12953526455)) (node (lf 117112082825364) (lf 8412724221582542372950) (lf 117112082825364) (lf 117112082825364)) (node (lf 3187075) (lf 8191075029336124031002) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 1053965467167572064) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756520478) (lf 7305604282303086018568) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3424553) (lf 7305658340891777351716) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 7453367402570055188518) (lf 548883)) (node (lf 15100813457) (lf 1117019160754192486) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853827) (lf 9150449853951027707962) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332689952801) (lf 7305793433487435923464) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1663115) (lf 3424633) (lf 1044949475913236548) (lf 1663115)) (node (lf 129205167055019) (lf 918828887084204072) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044945627757707400) (lf 9150548936441364922432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 855785093665898508) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 1026915282369413164) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880016) (lf 1053965465221333032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192777) (lf 9150548943038434689100) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 8781415873493153955862) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85232590957989897410068490) (lf 954875280248963148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 8634103141776224976940) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798001593970114710) (lf 8855491117547673960538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 7674728324857902694426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3162439) (lf 7674737340853250474026) (lf 1597603)) (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 8412670162993851039802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331))) (node (node (lf 253963) (lf 819740903416971292) (lf 8781650092559614853200) (lf 253963)) (node (lf 792728653582860428) (lf 954865381221548072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 9150666030031676768320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139978) (lf 828747003763834900) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1220755) (lf 1026920779927552054) (lf 1220755) (lf 1220755)) (node (lf 12349489316) (lf 7527109346167288709164) (lf 12349489316) (lf 12349489316)) (node (lf 132506252353737) (lf 9150639015030982262860) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 7674701301061115166742) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279039888305635348) (lf 1035944471588290644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575607) (lf 9150449851752004452406) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 8855491123045232099428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7231916398394055458848) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 1044946176036126768) (lf 13221601413)) (node (lf 56628003282983) (lf 8412616103305648078876) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393151171) (lf 8855464078357723643962) (lf 118211393151171) (lf 118211393151171)) (node (lf 65428391780423) (lf 7674521151578461880332) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433735) (lf 1080949681804935196) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 963880277192015912) (lf 11879702699) (lf 11879702699)) (node (lf 14027432133) (lf 8265105225299742343240) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929895) (lf 8191147083631627206676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 1008908580441292858) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 8265042159511796252716) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698602707) (lf 8486529211176512684116) (lf 14698602707) (lf 14698602707)) (node (lf 16712122552) (lf 1044949472826228758) (lf 16712122552) (lf 16712122552))) (node (node (lf 2080595991) (lf 1008926172358901850) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 8265096208204882935862) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843405) (lf 7674512142180183867400) (lf 1843405) (lf 1843405)) (node (lf 3211553) (lf 8191237162221244547104) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740061023700435124228) (lf 3162479) (lf 936859785516154954) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8043699256020504772672) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 7010483400919983849484) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 131950455947304) (lf 5436219409) (lf 5436219409)) (node (lf 35737416572945) (lf 1053958868151468072) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448523) (lf 8855473093253559795784) (lf 14027448523) (lf 14027448523)) (node (lf 16040943847) (lf 8781343815899115896854) (lf 16040943847) (lf 16040943847))) (node (node (lf 12416458901) (lf 1080969473014235200) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 5839052823) (lf 9150593984532266614870) (lf 5839052823) (lf 5839052823)) (node (lf 3260675) (lf 7231871359099246788634) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8855446061760190873654) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 828750301493461000) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 1044931881579446308) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1044943976341749798) (lf 1138821)) (node (lf 1335331) (lf 1117021359777448042) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8412616119798322495546) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025113761) (lf 7674737322161552801800) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 8191264204709729747014) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 1053936877918584872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 8412724209487914467392) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992019110461640) (lf 7453376395475658784780) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 1080989262411497512) (lf 1499315) (lf 1499315)) (node (lf 101553901350691461298454544) (lf 8486511192379956658252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 7305703369191469744150) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 1053954472319729740) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 9150620983040286703660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510272585) (lf 8634103170363527299168) (lf 6510272585) (lf 6510272585)) (node (lf 3211535) (lf 7674737332057157451802) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1044949474168406058) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 8855256896282189807644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9150539925943575281722) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 900805696709787676) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 1080966172666970152) (lf 96768634421388) (lf 96768634421388)) (node (lf 8634058124478159274122) (lf 8265060189303468556360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 6125039689778361270292) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1286293) (lf 1080963975456096310) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 9150422824656682041388) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 8486466160781729382484) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2040055) (lf 7453367393773962166294) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397525) (lf 1080980467862077524) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325111) (lf 8265042165009354391606) (lf 12819325111) (lf 12819325111)) (node (lf 14967070875) (lf 9150666050922397696102) (lf 14967070875) (lf 14967070875)) (node (lf 3162395) (lf 855785095008075808) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 1071984266475061296) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 8855355975473992138780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 8855491099955487916090) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400238163494748198) (lf 6272586616372495335436) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 109960223064104) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1117002666804314152) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 8412697192288196706376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 1044939577087213588) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282224791) (lf 1080966174479351866) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 8855337969871575646252) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 16577716415) (lf 6272613645666841002010) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375596055) (lf 1053962168901124186) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 9150539923744552026166) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1679517) (lf 5903633718300100444168) (lf 1679517) (lf 1679517)) (node (lf 3309861) (lf 1044943975939096608) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907717) (lf 3309935) (lf 130857454469230) (lf 9731907717)) (node (lf 1333088032240467976) (lf 9150593952646429409308) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189808295) (lf 7674566187574735667212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 819749699509993516) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 1008923970718318632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13893198023) (lf 9150666034429723279432) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7305631311597431685142) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970997764232) (lf 918844284475113544) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 1053967666459263076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 8855464076158700388406) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 7231871349203642138632) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 1044928583178731558) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 1044931881713664038) (lf 286725)) (node (lf 15100813471) (lf 1053968763756265483) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 9150639002936354357302) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 7305703361494888349704) (lf 14967070879) (lf 14967070879))) (node (node (lf 106507) (lf 3391859) (lf 7674737355146901635140) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8855491083462813499420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 8634031095177303195712) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1044926382410612748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 918828891043889196) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607917) (lf 1026940568519524392) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 8634031101774372962380) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074449) (lf 6493992586751244533782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 1008916274136809483) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 8855419034664868462636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068439) (lf 9150666042126304673878) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 7674638252865355120666) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3506497) (lf 1071984265803972646) (lf 1335431)) (node (lf 11476967587) (lf 963856087935942684) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8265060181606887161914) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1044957168468213768) (lf 7181492323) (lf 7181492323))) (node (node (lf 7526974222789667537028) (lf 102263909990407) (lf 8781587036667273412678) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 963870381587218472) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 8634103152771341254720) (lf 113813212455107) (lf 113813212455107)) (node (lf 7181262891) (lf 8191291194421656813580) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 7379517379178834346028) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595529) (lf 8634103159368411021388) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 963886877550231636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120868937) (lf 9150621011627589025888) (lf 8120868937) (lf 8120868937)) (node (lf 3178773) (lf 1044949473094664218) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 7674701315354766327856) (lf 4630683653)) (node (lf 11611185285) (lf 9150422815860589019164) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 9150566947541339553850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 8781316788803793485836) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302673) (lf 981870490002604060) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 963875879145439272) (lf 7449485359) (lf 7449485359)) (node (lf 5167996941) (lf 9150503904843137646664) (lf 5167996941) (lf 5167996941)) (node (lf 925797) (lf 7305631310497920057364) (lf 925797) (lf 925797))) (node (node (lf 14295408773) (lf 900822189384204346) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 8855419056655101018196) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023639) (lf 7674737329858134196246) (lf 2023639) (lf 2023639))) (node (node (lf 10805813389) (lf 1008923970718318603) (lf 10805813389) (lf 10805813389)) (node (lf 7084410014100092207262) (lf 7896125297933001785398) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 127555698163744) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3277151) (lf 1071961177267748926) (lf 581639)) (node (lf 127005875364007) (lf 8634031075386093895708) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 7453178237092054122508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 119855827861544) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1035940071326973992) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 8855446071655795523656) (lf 7449747535) (lf 7449747535)) (node (lf 16175194347) (lf 8781541973183208931348) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805764245) (lf 954868683447631936) (lf 10805764245) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 8412634126500250615852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916741) (lf 8486484176279750525014) (lf 14295916741) (lf 14295916741)) (node (lf 15973728446) (lf 7305631313796454940698) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966595743) (lf 1026943869671735392) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 7674521149379438624776) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 8781587015776552484896) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 127555698212902) (lf 286731)) (node (lf 106113677893777) (lf 1080990363735162982) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 8265006138411358617658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3252619) (lf 7674755369545411149892) (lf 1155211)) (node (lf 102815948431523) (lf 837764092583575592) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249747652) (lf 8265105220901695832128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803303) (lf 7010555458514021908492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 1117012562409111592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 8412679180088710447180) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957392) (lf 6494019608349008805910) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 50031738740763) (lf 1053952273296474184) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 8634085127377715462188) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553951382) (lf 9150612001129799385178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3195205) (lf 127555698245674) (lf 1597579)) (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 9150503897146556252218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 85770966990876) (lf 8191291228506517274698) (lf 253969)) (node (lf 97318390292645) (lf 1116992771199516712) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509461699) (lf 9150620994035402981440) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962027) (lf 6493929535256949604372) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1243039678052057092) (lf 981884783653765174) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416606373) (lf 8264961094718503436332) (lf 12416606373) (lf 12416606373)) (node (lf 114912724066449) (lf 8855473095452583051340) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 127555698081814) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 7896071254737473241142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794139) (lf 8634112179761805312100) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 6494001599448057430048) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 8191246178216592326704) (lf 13221568645)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393167559) (lf 8855446063959214129210) (lf 118211393167559) (lf 118211393167559)) (node (lf 125909249589412) (lf 7231799293808627335180) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433739) (lf 1035913683047514123) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1116998268757737512) (lf 4228243495) (lf 4228243495)) (node (lf 14027432139) (lf 8634031099575349706824) (lf 14027432139) (lf 14027432139)) (node (lf 827437) (lf 1044928581970771988) (lf 827437) (lf 827437))) (node (node (lf 10256777031044682629126) (lf 963872583899070522) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 8634085149367948017748) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 1044946174291296278) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 1080981567373705302) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 8855355989767643299894) (lf 175926223028256) (lf 175926223028256)) (node (lf 1794253) (lf 6124985639985762959368) (lf 1794253) (lf 1794253)) (node (lf 3490077) (lf 7305793446681575456800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3391845) (lf 936857586492899398) (lf 1630343)) (node (lf 1035927981531652230) (lf 8486466129995403804700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453641) (lf 9150485886046581620800) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 6272613637970259607564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 963886874261880872) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 8855464086054305038408) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 7010456384819777716246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416458903) (lf 1008911878976176192) (lf 12416458903) (lf 12416458903)) (node (lf 1515703) (lf 9150503889449974857772) (lf 1515703) (lf 1515703)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 8781370839695903424538) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1053965467436007520) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 6051252706886319079432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 1044926384021225508) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 7674728331454972461094) (lf 548899)) (node (lf 15101075617) (lf 1080992562489983082) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 7527172404258653405242) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510223393) (lf 7674728314962298044424) (lf 6510223393) (lf 6510223393))) (node (node (lf 42334217805837) (lf 3449251) (lf 8781587035567761784900) (lf 42334217805837)) (node (lf 129205167022243) (lf 954857684640038952) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249747592) (lf 8265123235300205346880) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388489) (lf 936849886958714892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863632) (lf 1080987063388209192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 101553310987325458780586000) (lf 8855419052257054507084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506722107568) (lf 828759098526138390) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 102815008792731) (lf 1008918475777507404) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 8855464070661142249516) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510272597) (lf 9150639022727563657306) (lf 6510272597) (lf 6510272597)) (node (lf 3293453) (lf 1044942876024799258) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1044943976610185258) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8855211860285916020764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 8486457139288823463994) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 828743704692031500) (lf 15772442819) (lf 15772442819))) (node (node (lf 385035) (lf 837755301658050588) (lf 1071984268622544976) (lf 385035)) (node (lf 96768634470564) (lf 963872580610506792) (lf 96768634470564) (lf 96768634470564)) (node (lf 8634004080183119200394) (lf 7822338331533634011208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857656139946) (lf 7010456383720266088468) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14295408787) (lf 1035927978913873974) (lf 14295408787) (lf 14295408787)) (node (lf 12349489300) (lf 7822257251347178405932) (lf 12349489300) (lf 12349489300)) (node (lf 123709085524113) (lf 9150666036628746534988) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 1044939577221431318) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635340) (lf 1035944469373550603) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575599) (lf 7527172402059630149686) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 9150639028225121796196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 7305703374689027883040) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 1044949474571059248) (lf 11074183301)) (node (lf 56628540153895) (lf 8633977032190565351452) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 9150611983537613340730) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 1044917586317459468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 1116978478555529244) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1008916274136809512) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 8412679177889687191624) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 1044931880505704468) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546515) (lf 1026922978950807610) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 8412616112101741101100) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134467) (lf 8634103163766457532500) (lf 14430134467) (lf 14430134467)) (node (lf 136905708339384) (lf 8781587010278994346006) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 8412670160794827784246) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843357) (lf 8191020976244990836744) (lf 1843357) (lf 1843357)) (node (lf 3244321) (lf 1044942876427452448) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 127556906319946) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 8412724189696705167388) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 8412634137495366893632) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941383) (lf 7231844329804901122060) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 131950724382760) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 1080980466318344232) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 9150620998433449492552) (lf 14027448519) (lf 14027448519)) (node (lf 16040943823) (lf 6493974572352735019030) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416360585) (lf 1116998269764829248) (lf 12416360585) (lf 12416360585)) (node (lf 1581241) (lf 8486457131592242069548) (lf 1581241) (lf 1581241)) (node (lf 52232641470535) (lf 8486529212276024311894) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 1044926383350136858) (lf 3318163) (lf 3318163))) (node (node (lf 35736342749213) (lf 1035953265466703883) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 7305631303900850290696) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 127555698196516) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7674755353052736733222) (lf 1204357)) (node (lf 2617548835) (lf 1117024658043895920) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8633977048683239768122) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 8191246156226359771144) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 1044946177512521798) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 1080958476085461032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99739700883462732043010058) (lf 8486511185782886891584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 7674737324360576057356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013723795) (lf 837769595577647158) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 1117018059967332392) (lf 1532083) (lf 1532083)) (node (lf 101553901350691461164236816) (lf 8634085144969901506636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1666396739890462770) (lf 7453277321781414592534) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073868947) (lf 1080976069815566412) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8855491092258906521644) (lf 1564735) (lf 1564735)) (node (lf 8120967255) (lf 8855464099248444571744) (lf 8120967255) (lf 8120967255)) (node (lf 3244303) (lf 1044943975536443418) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 882806693846089776) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 9150404801462079504412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98530627489893313900199942) (lf 8265105217603160948794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 918820094950866972) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1116994970222805032) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8412634141893413404744) (lf 1679437) (lf 1679437)) (node (lf 925803) (lf 6272613642368306118676) (lf 925803) (lf 925803))) (node (node (lf 1220741) (lf 1116992772206690358) (lf 1220741) (lf 1220741)) (node (lf 34638307581975) (lf 7527136367765052981292) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 8634040113371674230868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 7674728322658879438870) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 1080980468130512980) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 8412616117599299239990) (lf 12819325103) (lf 12819325103)) (node (lf 14698504347) (lf 9150666053121420951658) (lf 14698504347) (lf 14698504347)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3440987) (lf 891817192172601406) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 9150503880653881835548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 9150639005135377612858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777123) (lf 828747003226963980) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574581133446) (lf 109960491499560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 954875276826345512) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 8634058121173113978952) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 7305793440084505690132) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14429708439) (lf 1116994971229945914) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322647) (lf 9150485875051465343020) (lf 135802505322647) (lf 135802505322647)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040845503) (lf 6493974574551758274586) (lf 16040845503) (lf 16040845503))) (node (node (lf 6375858207) (lf 1080983766665396314) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 8265105215404137693238) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008926177527169180) (lf 6124994647185017716744) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3162407) (lf 8781541979780278698016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004101) (lf 3342703) (lf 7305793463174249873470) (lf 13490004101)) (node (lf 1333091880732491784) (lf 8634103132980131954716) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 110514274869385) (lf 9150503900445091135552) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394310) (lf 8191075021639542636556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 837764098019508268) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1026938369496236072) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 7896161338824648720460) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 7674566193072293806102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101165808402580) (lf 954873081225707592) (lf 101165808402580) (lf 101165808402580)) (node (lf 1531963) (lf 8265105209906579554348) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 1080989263955099748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 9150611981338590085174) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 7305658325498614562824) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 7231916401692590342182) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 8781442903887011250214) (lf 548869)) (node (lf 10805813393) (lf 1053968765970890854) (lf 10805813393) (lf 10805813393)) (node (lf 55530505183301) (lf 9150666024534118629430) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 1044931879700398088) (lf 14967038159) (lf 14967038159))) (node (node (lf 221195) (lf 3424627) (lf 8191246189211708604484) (lf 221195)) (node (lf 90068884532267569981440010) (lf 9150638988642703196188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 8855392024062220468288) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 7305676342096147333132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1035947767908483112) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297862) (lf 8855392030659290234956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074417) (lf 7305649325995941199894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029859676187) (lf 1026930675263766600) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814563866) (lf 9150566939844758159404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135804116066455) (lf 8412724223781565628506) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 8191147086930162090010) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7010555475006696325162) (lf 1597575)) (node (lf 12013838499) (lf 1026906483658653724) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8412634134196832010298) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 123154362793995) (lf 1044957172628963398) (lf 7527046280383705464964)) (node (lf 3288703019) (lf 1008906378532012072) (lf 3288703019) (lf 3288703019)) (node (lf 129206509478091) (lf 8855464081656258527296) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 1044949472155140108) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 954863185889493046) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 8855464088253328293964) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 963886877818667092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 8855274924974350483510) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120967241) (lf 8855491120846208843872) (lf 8120967241) (lf 8120967241)) (node (lf 3195157) (lf 8781587012478017601562) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 1044939578966261808) (lf 9463472261)) (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 113812943986883) (lf 8412724206189379584058) (lf 113812943986883) (lf 113812943986883)) (node (lf 127558718603460) (lf 5682272791614206427148) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 7896161336625625464904) (lf 44535388872717) (lf 44535388872717)) (node (lf 925773) (lf 6494001592850987663380) (lf 925773) (lf 925773))) (node (node (lf 1237015) (lf 918836587893719098) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 8412580083304722071596) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 9150566961834990714964) (lf 5839167571) (lf 5839167571)) (node (lf 2023607) (lf 1044943975268007958) (lf 2023607) (lf 2023607))) (node (node (lf 720662262378037388) (lf 1008923973604081750) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 5534689829625983565832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 7305766425083811184672) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3318163) (lf 891820490707484740) (lf 1122439)) (node (lf 819750800901554310) (lf 8855392004271011168284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528773) (lf 8265042170506912530496) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 7674539165976971395084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 119856096297000) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1053954470104891432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 7674755343157132083220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659209) (lf 963875882433953856) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 8486421102795223040044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 8855419057754612645974) (lf 117112149942421) (lf 117112149942421)) (node (lf 135255903944894) (lf 7453205266386399789082) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756520526) (lf 1044917586049024008) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326247) (lf 8781650066171335786528) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 1044939578295173158) (lf 548875)) (node (lf 123705863938193) (lf 1117019160485757030) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 8412580091001303466042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 127555697967112) (lf 6510338129) (lf 6510338129))) (node (node (lf 1269899) (lf 3375481) (lf 1044946177378304068) (lf 1269899)) (node (lf 129204227498147) (lf 864785690750451752) (lf 129204227498147) (lf 129204227498147)) (node (lf 936859236700815496) (lf 8412679173491640680512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789404873) (lf 7305703363693911605260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 1008900883591462956) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1026943867054456872) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 8634040108973627719756) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124957360) (lf 828755799991205910) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 85231410240267290920763402) (lf 1080973870792310856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8855446056262632734764) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108003719927611542) (lf 8855473103149164445786) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195149) (lf 127555698114586) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3227973) (lf 7305793452179133595690) (lf 1335443)) (node (lf 15235080355) (lf 6862963500321660567580) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 7896161328929044070458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619))) (node (node (lf 385041) (lf 774704906874748956) (lf 1044949476315889738) (lf 385041)) (node (lf 95119232770189) (lf 864793387331960872) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 8855491103254022799424) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 6125012668180596998164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1243039678521843716) (lf 1008906381149601846) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12013838485) (lf 8855256905078282829868) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353741) (lf 9150621000632472748108) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 1071957876451164182) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 8486367065097252634678) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1044926383752790048) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 1044943977012838448) (lf 10000375941)) (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9150593969139103825978) (lf 127007486189767) (lf 127007486189767)) (node (lf 127558718357668) (lf 7305586270103599759372) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1695883) (lf 1053928083772227612) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 918844280247222312) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 8855392028460266979400) (lf 13758980293) (lf 13758980293)) (node (lf 630829) (lf 7010555462912068419604) (lf 630829) (lf 630829))) (node (node (lf 10256777044238822162438) (lf 981886982677020730) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916739) (lf 8855446078252865290324) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8781559988681230073878) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 1117010364392734806) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 9150503894947532996662) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794205) (lf 6493920521460625080328) (lf 1794205) (lf 1794205)) (node (lf 3522845) (lf 7453367399271520305184) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3359079) (lf 127556637884486) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8855401011470265925660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 7822338327135587500096) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 6493974566855176880140) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 128651921014824) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 1008922871206674472) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 7674539171474529533974) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416376969) (lf 1035933474257109003) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 7896161321232462676012) (lf 16711622839) (lf 16711622839)) (node (lf 6376054855) (lf 8634085150467459645526) (lf 6376054855) (lf 6376054855)) (node (lf 3227907) (lf 7305649328194964455450) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1080987064931844192) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8486511180285328752694) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 6125039683181291503624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 7305676355290286866468) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 1080992562758418538) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 7822320309438543102010) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 8191237149027105013768) (lf 15101321425) (lf 15101321425))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 1071984267817238596) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 963864884028997672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249731208) (lf 8855419045659984740416) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 7305793435686459179020) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 1053936880133685292) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 9150566957436944203852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 7010555464011580047382) (lf 974931) (lf 974931))) (node (node (lf 102814874558611) (lf 1026932874555457612) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 9150611975841031946284) (lf 104466155389082) (lf 104466155389082)) (node (lf 5839167561) (lf 9150666044325327929434) (lf 5839167561) (lf 5839167561)) (node (lf 3326221) (lf 8781532969282489057306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3227975) (lf 8781541985277836836906) (lf 1089541)) (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 8634031091878768312378) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 7010429357724455305228) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 837755301926486044) (lf 385031) (lf 385031)) (node (lf 96768634470540) (lf 1008908577555300392) (lf 96768634470540) (lf 96768634470540)) (node (lf 8634058124478226456714) (lf 7896125307828606435400) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857655943338) (lf 7231817312605183361044) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10537312403) (lf 1053942377423388726) (lf 10537312403) (lf 10537312403)) (node (lf 11946721428) (lf 8264979109117012951084) (lf 11946721428) (lf 11946721428)) (node (lf 132505178546321) (lf 8265105231896812109908) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 8781505945485701529622) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 1053958870097805396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 7822320307239519846454) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 9150666049822886068324) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 8191147090228696973344) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 56628540203047) (lf 9150485866255372320796) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 8855473085556978401338) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012121219142) (lf 8781325796003048243212) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 1116978478823964700) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1026930672914726952) (lf 12819243183) (lf 12819243183)) (node (lf 14027432077) (lf 8634040106774604464200) (lf 14027432077) (lf 14027432077)) (node (lf 61030076833839) (lf 855785094202769428) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12282159251) (lf 1035930175722176523) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 8486403088396713525292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 8855464092651374805076) (lf 14430134419) (lf 14430134419)) (node (lf 16577847519) (lf 1071984264730230806) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596059) (lf 1035947767908483083) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8634031089679745056822) (lf 106115691323553) (lf 106115691323553)) (node (lf 1745101) (lf 1044916486537379848) (lf 1745101) (lf 1745101)) (node (lf 3277089) (lf 8781532972581023940640) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 127557308973136) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 8486511165991677591580) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416009) (lf 8486421113790339317824) (lf 5436416009) (lf 5436416009)) (node (lf 135805726941351) (lf 7305631306099873546252) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 136348502523944) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966989007) (lf 8855491107652069310536) (lf 14966989007) (lf 14966989007)) (node (lf 16040943791) (lf 7010483406417541988374) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416458889) (lf 1116998270033264704) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 8634031084182186917932) (lf 16711688377) (lf 16711688377)) (node (lf 65427317907527) (lf 8634103164865969160278) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732817) (lf 1035953267949748324) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 8486529194683838267446) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 1044925282630533128) (lf 15101321431) (lf 15101321431)) (node (lf 3309867) (lf 7305766427282834440228) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1044946175365038118) (lf 1335429)) (node (lf 2885984291) (lf 1117024658312331376) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 9150485882748046737466) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709957996704) (lf 1044943974328483848) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 95118293082253) (lf 3416479) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 1116987273641295912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 8634085138372831739968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 1044943974596919308) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14161207443) (lf 864791193341919286) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1117019159478976552) (lf 1466531) (lf 1466531)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 1080976070084001868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 9150638997438796218412) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120885321) (lf 9150612004428334268512) (lf 8120885321) (lf 8120885321)) (node (lf 3260687) (lf 8781541976481743814682) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 936849889374634032) (lf 4630585349)) (node (lf 11611185315) (lf 7084387479601361141788) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 8412679170193105797178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 7674512144379207122956) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81605370723245044590002182) (lf 918820095219302428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 900825483422728232) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 8486421118188385828936) (lf 44535388921925) (lf 44535388921925)) (node (lf 876645) (lf 828750302298767380) (lf 876645) (lf 876645))) (node (node (lf 14295408773) (lf 1116992772475125814) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 7822284272944942678060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8855378520966094717072) (lf 8855401042256591503444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130775) (lf 1044942875756363798) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813403) (lf 1117009264881107028) (lf 10805813403) (lf 10805813403)) (node (lf 12819325087) (lf 8633977046484216512566) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 5460866824533992112136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 909828290536620064) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3490139) (lf 909831590682116158) (lf 73735)) (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 9150666026733141884986) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608643271) (lf 7010456379322219577356) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 112159246352424) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 981896874993221672) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 9150566955237920948296) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 7674737328758622568468) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429905047) (lf 1116994971498381370) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 8855491114249139077204) (lf 1744981) (lf 1744981)) (node (lf 16510730462) (lf 828750302701420570) (lf 16510730462) (lf 16510730462))) (node (node (lf 10805829787) (lf 1117012563415990362) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 8412679167994082541622) (lf 106115624272032) (lf 106115624272032)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7674755349754201849888) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490069641) (lf 3457393) (lf 7674737351848366751806) (lf 13490069641)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 7896161332227578953792) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394278) (lf 8781370831999322030092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 864785695783780396) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1080981565829988392) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 8265096220299510841420) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 8191075027137100775446) (lf 1974385) (lf 1974385))) (node (node (lf 101165137297544) (lf 963880280480464968) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576115755) (lf 8855401020266358947884) (lf 34638576115755) (lf 34638576115755)) (node (lf 118211661586583) (lf 9150621006130030886998) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 1044928582373425178) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 1080989264223535204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 8855473083357955145782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 7674593206973476683784) (lf 14967070935) (lf 14967070935)) (node (lf 3260721) (lf 7305703377987562766374) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p40242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc03a8007087912ee04984baa1cf439c28d522780d60b5406e522588e61452910c1d5010e4882911c33d0fc94886088921f867a4712909d2130975487631d824ca43700e404d521789be017c1f59216a433017c90bc46d087d484690880bea42b211c28b5213804e0372908c79d0f0a01da3d1c7a3017d483e02f814ca41b1a9c251520b8676099a904c61323d5481e3c2884a8ee3017c3b85205882e1932901c799017d45c68b8825aa3eb47d405f4885913e221438e52018e160c4a8ffc05f04e600f403951fd8f0a1ff28fdc0e904ea0b043f251f986da0d8a8fbc3c905f546a6309851aa2ff072406280d70dbe0eac37f83c706251f9602f91a910ce1f9412c8011000a45fa8d4c05f0f121edc8d4519da33a09728fac79f103321e440c51f38e160c3a8f8c2a10615461e00b80bf230e1db23fbc8670fed20be446882ea3df1c1c874483d903a20f28f6c707062546668cc80be8f371e6c05f50e5817e439428a51eb817e146c872d0e50f3147a616c870ca3cf00ec02f80e9035601d43d38128a3cb105486951c7a38e07ea8c8c2232321478e3c28790a3c304440a5428387020a0a8efc54b0bc216ca42dc06b10b547760448282a3b709e48ecc7ed112d475e17683d0901b227c40651d580be03a40e681fb0296474e8d087d4a3a321e43fa47958fee219c3ca51bf811a03e415891bea39f224c41147758eea21428b1c2d504cd1fb644087ec90b70b548b1481f913e216a405c80b1142207a449c89511251e863d080be90a7227c42951cd82760cd23bfc3cb0efe202a8cbc3e301ee465a3d3c7a7113a1e0a8e5c4f901b91f7607a87dca2cf031406591668fe302fc8c387f08fdf226c3f751c98442195412f47e1911a1f828e3c7d50f0b22343c251c180c609d48e051c580c202fc8cf8152a38703cc05f51c1807601ca3c7c89d0f1d45ae8b582f8a37f014405151af8112018c11091af050a1f7c8dec89d0fe146768ce87e0a377018c8d751b9839606b405f809923331e6444d878c8fbb023402380a28eef20f43bac0bf0eee1e8a3b5c7dd0fca1dac3ba8781107646628dbc79d017d1dc605f87990f3a1dac3b88781106e46668cc8076a36b02fc21f879d2367223441b51b18fca219c41d51af8442096a8d6c3eb0af211128d5c111233546a603980030295469e02590f6a34b024c27980dca347467c05f519ba33602fa8d0c88d0f65467e3d9919d911a1e728cdc79f2226052a400c77510014666003843ea32f02340e191668f5f226c3d7519580c200f4074919380e645a605f91690f014646170806b0692099a8c7c8790f8145ee8bd87dca31b074c0a5518b91361f723dec89d0f7920ce44d8832a31302fc3de9187913a1e6a8c2c76b0fa207f28c1c0bf22d21f420d1c08f03454606062830a8f6b1ed443c87e2a2ff052c039917d8f5e45ee44d8780a2f307ec09487d322ef22743d3516f812245ba8bac1ad1161440e0499102a2e71dd43f251718fca02fc3ba87a0a2df0b7414d41a7811e069a8b6c22104b1069e08d81a6a2d702fc3fd916991361e628b3c04f0145459603582e122c7088c133487f80d60b8411182688ef71dec43f50df809a437a8b0c08f034d202637487608efb1df4404515f845a08bc395481f903e0f328aec15f06c9456e0c581b2a2b304ec0bd477991261de441183caa2af0ba41e5515586360cd2863c741218d454e88380348eff1dfc40f5151844a0144126514b8276452a8a7c3cd0682453640f88039142200a8a5c31d06f20cd28a3c375228d452618e914782820cd2443c8870e394516298871090b3216445087c6a2871cec3b0514182421caa89fc10507c544f642f886b102144ee4508858a273040c18551378ef2201c1a051358b6644ce38e885d112a221a898d12d0e5544be184830101b944b601780310c7144ae11982df053144a616e82968a8b0b6c14c453b8a7603242a25127803a00c42175125872a0e64891c091044a0b7414c512187620e5288fc5830af604922c8c3f50b21447604984fb07ea12ea88dc50103de160c30548159136205288cc46b1c3d442e87d910b0b1d445e036845b0e92116288ac839222721e43da511188b6443e32f86690e55443618e8332a2171d1487d5109819e035401a5107844e08a4395510580da13ec22c510389fa12ea880c50501b943fe08c855ca1fb1c7c392858ca1f70794305473d8e7a1d52431c89b10c543e606180d1043143de033848b010143d639d8752a1e7186c878c4f70a8543be18980d7043143b603380ff010143ae0338489010143a608183d90625439e41990e59136211a871c133047e00d22c8c09309f612ca2c5c5910e42162a86dc09307de436a870c4f500da11e41f6845aa1af13d486b50df80ce04042438080a1bb019c27a848108b5436e26584f30965436627a848108b1435e2408542a1ab15542ab87290666434e12582430069434616f829aa19f08ac14b486d913e21b2866c7290e42079c0f48362a1971be433e50c9893616da291c5230a6a0372863c3730ea5431609181a09ae31c9439086830cfa0b8c1334d3f9a7e353c2cc8d709a7f16742d18d3ea187153c2a88034a1830c641cf8382a17f08ac16d826ea17b17842a585b0a17742ec2ce859f18cd42ee63285a7191942e685c8bb90b4e2f7285cc59d0b3e2eea85bc25504f1) (ReplayFast.packedGroup 6 0x1fc604482c907021fc2977d17b04b54bb626b81c501494bae43285eea5d313d422d52e78ae20532972c87310ba16c2971c6ef0ebd498607c9260a5c308748ff917b04b14b7e18d8332a403041c90052dd8a02118296dc47b08b54b6603481ed01b94b5e30a8fa0a5ab1d142fb8762a5a71e2c428851aa5a31bd43af52cf87a60f12966c6290c8d4b2e0f682d707a60d2c1e252c98dca1ada963c2d90e0e0c3a925c06924954b163f991a123c14b0e25e8098a583040c94e52bf8b5a064a95ec61b043149868df805124c14aee0f883c4a5730e040ea818ea56f0ae418552b58d721c9c19a52b385ae07c490552b1808e03fc8df926185624982880c1f122014abe31786b8a55b185428a52ab87ce10f2954c81d0fcd4a9e0898162a4af07b40349256a54b1e3c3e952a3a43610ca950c35d06aa1caa880c2e522014a7e280858308bd49c631486b8a11b42349389098a53b187429e5285a50a04a234dc6ff0d3543de08090f6a53713d422c52998c2a07f294bc47b08b14a560a687b504bd4a4e27a853ca5230fb4217528f903a1b72944c86b0f461e0441e9288a51b441c126528b88ee01e2944c077000e10f2943c14d250b1ebc3d252838af2054a90ac86b242949b693683c4a5031eac00b527f87da118293ec31d073149ee110918b0fde0964143833b24f30df41e2527787c60f1293ac56d0ca21182939c78500ed49c61f6845aa4df0f143a2926d85ca1d7a935c3e7087d49a627a8460a4cf1d143af52658a661c52931c52b0e2949862ed80a6a4bf0fb423d8432a4bb19142195251812e001414252438222072c3c8878d0f2646843dd87d70296063c0fd833b24830df41e383c4a473025c3c887a9025148ce3c28072a44b1df438e522187da10ca90dc3f307e21caa90cc07322fa4632907c5d3043148361e282e524071d142fb875e86cf120c922435f86be1c8c1b351fba36210fa3cec06b0f3917960ee85e4a2ff13c48bf47b3810a1eca8b8c06322e14676031919ca373038c8dc511180da44428fbc4e724711dae032876aa32b07348ca50e3827a438a141c0890505479e0769224a353138c8d451c9858647da8d7c08b241946b60459232a23313c42f850ef859a4882450c0652391227e27491ac913b043c8f3489b820643ba44ac1cd24a11e7e033879e911b01b4921488b80da4902444c1cd241d221e0e691fa9103138490c487d810a486a43dc2c7235d21e623b911880ef017c03b407380be01ca03ac05f00e901e602f8078831f021c0c7425980c6096204dc08501350a1604482848323021c0c84193810e064a220c065088110fe032843e812f021404b449f8116127a21ec06508791116032844488870194221425f80c6097a12dc06304b50976031825c82a701840a9414d80c205320a7c061029d05460308150829701840a5449d81161272250c08b094102660428098813b021404e428781120a1a251c08b094521ce44a8886900f225440347eb912a1faa3e4c89f0f911dbe446876e8f5322343d4486b9136480a3b4c89b0ed120fe44d88729053226c41f48279052209a409c82910251f3e41487ce90bf21ac42f47cd90d61f32438c88110e11dce450877290df2284437481d903a21f2434c81d10d1215e40e885690a320744284831903a20c2433c86710f51f6e43387da90cb21e443247d790f21f5a3b6c89d0ed920b644e882c8fb322743ec471d91161c72441c8890e391dce441871c802f1dcc00b476f8ede005a3b6c76d002d1da63b48016a38f03a402f91c6a4b70e040ea82c9074d45b6031916ca31b0444030918ca46b13d491a516380d6458a92cc73f0ea544ae048912a8a8b02442a25129812244a286cc06d21b1435e08090d6a1e7041487944b3812612ca054c08d0151029e04680a684cf01ac13344b5812612d225cc093097109be035826e84d701ac135426980d609a2136c06b04d90a7e048829e852f024414b429981220a6214dc0910535433e04890ce853b024414e445b80da116a0b1c06902c5029604680a481470234051408180ce0202862c08f2189068604781a0833f023c0cf41a5811e069222ec06d08b9117e036845e88b301b422c510587ea4412876c04b21d9469e08091a6a17f01ac85f525785ca472a8e3d1c700e5495631a8034a4a718440ff51c181d647028fac2c301de0f2417b51e183aa018c19e91e08f83021c3e045e58bca054c3db881b075917962f291f507594746151823888c301b423051c3a342205a3e0c1930f820a1a8c2c6e50ec91f068e887c09037219c40d4845903a21123ddc89b0f751e66077808b238618548c28798a4a304340a5524f806210d2926c08f03d6482a925c1e101b94926111824ca48f11442c747f18fe20a1a868c09121a14916033804b01011e7e3478080817f1e7c05f51c389be470a921c4830101490608384f501b9482e083919989ee03723d9d19901351eae43c87aa8f3b017c05f805f0f3a22343d9920b029548fe3808516a47b02248e2523b90661e0291cc05f01161ddc90b52378f7a20d291ac06b08fe19b422f51d3a3a607fa919c3eb241946768ce80bea2db0b1c8b65231820e48b2917c83510832274420522d81220b4c06e44b7812612da915c05f017e1e6444d878100ee00148b85229860e03728cfc0bf233e053241bc0bf0f321e7444d888d0f02)) (q (ReplayFast.packedGroup 6 0x3ad6065802902c6251c4a092591d6a257a7ddc0cb0052058c4a3894124b2257c1ef8eb5842a059420d8952928f00a4065816902c603341bc837512be0f144a34e5f9d6a06c472f4df3835606b471b4947a76e106e2d385a3128a252c4e5841b0842251c3658954928300a40658163128249644af49419282247401480cb02c603341e28093011e37cc0c38ed78aa617fc2e34df38352032c0148163019a0f1406092d50431253e7c58e93035e3b5a0c3c08d277222941cf8187129d229674981ad1f75061e9dc8187114a15b4049808d01060e8c96a895303f239c47df81af0b5e3afc7e181670b0637cc7de80e10b4e0fac273877708794ee60478f5f1f1607e41cf93b7a5aa254a9dac2db045609a29d9d17d02954ec608193af0446458c3a582d506160f5c18d833502ca0d8a9d7c2d5274d4eb65788add080e2b42118c23104661caa9d5c72b04660e629d4c089057e1e829d3c22304d148be27383eb088a48bc25153a5820e150296dc3ed25b54e8e08183d906154e8627583eb0caa11129cfc65508854e76088919ea73712d42e684baa733022c274886aa72f0b340ee91b6a72b184430a8e20847309cc10e8238a72715fc1fb8460a723183c2f74fd38c1e18547e9538f83d20e3c0cf538d82064e2e0f180dca7131c2c1ec830ca70f040c9c2c1e501b94e0e281845ea7030b4c156937f844a0a5a9b5c1e326d54de60349378a6fb4d8c06e808f07314dee26084bf1c71215e7e7843c8b5716ac42b878aa6f301b42c553778a061d7a9bac10501ee38fa9b9c46d08851e561528794a6e320743fc4795812e1e548ee536f8cf209ba9b6c6a7093d4dae16b83c4a6d30b5c185536788ee01d2961c0e100724af430d853d03524b0a9b2c6a70db94d8e04882dd01b94d8635a911ca6bf0b8413347a788ea15843d38074a6bb04841c6935b8bfe45829acc10d022238a23d3c7a702554d5e0909160a33f01848cf535580b200d29a9c63126a31d2c395534f857e087c1518284a69b036c0648269003e02029a5c70105f54d260f3811b02c54d1e280845e8e7f13ec39f51a3839a468c0a8534383d20e3c16e83c4a6830e3c894431581f2029a186c315018e0c3299dc3af06460e4a99bc37907bd48a608a819e8e7f0fd422d44378e7e48a2216c42d004210da99ac3ef085d4ca6393864ca4530de43a9513b86ea1d4a7bdc247066d284634a864694170c7419b4a0586ea0ce24fac15f0e9a164a4f4c74d06c5275e21089cb8a9a15aa4dac7250c92191c02c83f1085d26663a6815f06c525be1488398922b18a435948a98c5a00d22dac62d0c5600d21c3c5b514160e1c3638998870f0e1c2e989e88b6b0e1c4f485b512de22a22dac38713d216d4454c5d313311f1e17f92288b6b1f1c1c389e90bee272c2fd85fd1152020c2e88617136a1c442da876105ae037418386cf122916d639d85b48f8f0e1c4f485d30ba226644da87c712df1b943608a0492af078c10980dc919b1bc406e4861a39e0f323e7c2e50df91f1e3af87450e76272c2dac59914210e1e043808b0f8e204442f93290f8e204442f8861119a02143e68087036a07cc99a896f0f9e27d42da83b112ae0e1c48a830506ea0f8a430c087011617642e789d68f8f1f3c4fa9337010e02243e388cd0bb6266436386c10d9e282c50289150c521b943b086b5073a0a449a047c7810e022c430896f266a1f1c89d8f7b2653282c36389990b9a175c4ebc9d7265e26d27bdc86112de4cd43e688250f8e44ec0fc85b5073a0f322dad337010e022c3b187610bbe1b942da8a0513ae1b0499d4861a66e22a4043808b010a02249a187630ec2177c28288610f8e44ec2da89d70b9a16ec2dc860513323dec73286c70d9e0b7c9948a0b122a0c141f04861810e02140da81f306ea0f7a3e7d337010e022c36586bf0d8a26645028a0b0b9a176c2eb86e513ae23344da8761265e21843e78813266a4d0c4b74387a66e021c04580890d9e1b0c3648999140a282c31486e50d661d7c1c38760a68b0a4435a43878bbe0e74255838713ae204442f85b4a687021c044839d070e0ec44ab5341870e255a99fc31d07254cf61828710a67717344cc5339844a0a6299bc7450e76272c2ce8a10a66b021c042933383f206d2998c4f70a720372997c5490b6d4cb6031883b236645cc8db800d04b54cae04584eb10d54ca604680f701b9220e32c88711105014e02980a4a64f174c25b52bd820a4af2992c78f10694c8e21f923b00ed3a3616282d11d19083e28081df0af64c1c2e0820f0c154c860f2810523314c7e0308579113e44540a9531d8f5e1e3298dc1b1012d4c6616183c9074d4c5e31786b2a62b0b0c1e487a110360e9a989c0e50986010c04d47b381ca130c02187b2a62300fc234843f1f9f48ec03a4ea388de11d48244e799cf2131c7e74e9b9d46195474d530f85ae0f4c900530d808e0292985c08f0bf617d406e802303414c260f3811b033d4c1e2e090c4a60b16ec30b93038c164c063a28760a54b025c95281fca5ff048418e819ea5fb03fc875c04d21d5471e1e481cf238d4bee0ec833d02954be632285cb08694bde1269255863e0cd2928c0e70086131c04d50ad8f1e46f492846378c6e495284dd09b09c613b484c509ba15a138484d46758cde19d439552f58c721caa979c7470ebd4bc61fc83f70e55) (q (ReplayFast.packedGroup 6 0x8541f1441b8a1e231447f85d3083523fe04980910d8627b493886cd13c9106e367841a918b168c28786cd118923e69818764918b024c04886cf0d921b0c20d88c524e2175c4dc48c593fe39cc4fd450f918a242c2d188f90a1d23ee75f8eb3035a38d247cc5d3122123162eb850f920e024c04886cb0d82244c9388916836f143c4628381036d239e399875091971d2492348b789d622ce36f88670f4106de046808f036e2312287c091123e143c0d681af1d79143e48f808d012238c40d58e6c886f062c4a5441b8126024436186cd13350f861ce92d4836f143c19e8eab1dd606c4723418787c20dd4065841b116e061c0db802902c637cc3a2925911ae24fc4f0831903160e14408885f086e1c5c39b85b31426177c3af86f30dd2286c35e8a1e886f106c0db88b7030e032c014816324b2235c49f83191be6254c4f043e1836e061c45b841b0052032c0b180cd078a10dc1f0837911ad22c632e872a886f496446b808f1be627840c58f8a87c305b40b488c4836f061c20d80290196058c0db843707c1143e046808f1eb23abc0d88e5887c324fc1cf8976836f032c0148163030e143c20d893f0e8a0e7445881b7116e22cc0c580cd012200ac04783e111f6239c404826f142623e446582551ee1239e1ce88e711f70dd41ce89d50126024440388d1256a2292465c0cd0182246c1878281117339cc50d48b39166235c1cf850f117122c601480cb1be6058a287c37b24b106de4f0892d073e49641bd8968830f22dc20d80290196058c0db88b11196061c287818b11f637cc36489dc91f737cc486450f819600a40b188b1073a4b5447d8941128e033c060808d011e1504491891d073e25cc47f850f012a399a48ecec1127523ee1ce88e7819a030418783e0830f232c20d88b7036e22c41ce818713aa0f841ce80cb0052058c048808f0e8a37cc3b08e730e0e239c47d8939125a0a040c58f7e91cf00ac06680cb0052058c3a2839d101209bc6f98091124e0e040c588e7123a2762493c02b019a032c01481630e8a0e74404826f1ce6249c4b08a0687c30f740b683e092c3023c478894b84aa3dd2493c0cb0052058c3a2839d0ec6160c3b092d50122023c4a5816b02da0f743848707092a3ad4493494b87c20f7c384870702de125448f8281124f24442d38902923f0234048808f1cb63d6c0d88eb0830f232c20d80cb0052058c45b81b711620e740608df325aa39cc0c38219128e062c48f839f12e21b0c47f491f8122023c47d891f127207e41408f5a9197023404882b71196201c065802902c6106c45b81b711620e7406087451be64b543b08e73030e0864384818b124e24e41cf8970924f251c493849b124625062eb894a924725841cf8922924f024c04792d71ecd23f604888d3811a0adc0608312919706dc1ce88cb11a3024404682470571232e048808d056e033406088a50626024404989d506ea4ad2458c08d012222cc1cf88b911a222c415c880711a61b1412388ca91a3234436488d291a339cc36188d0836f22dc20d8147036e23f248ec2551ff523f674988b2900f02340488305056d06de403841b0052032c0b181471be625040b4816507c606dc7398305123a259447e88fa923b276c361890c836f049c6f981b7123a05044b28926836f37cc2e885d31d8224ec4ee831903160e1440887cd10be06dc76089bd13b93b0604980910d7a1b1c362899b933649c44cb49bd937a267c262932e9d6b0a047bb4df38126023c76b49418836201c4a081471be63a4e399831906821df444c87509ce7024c04892c89be7024c046809111fa23ec15b8305259624ec95a86bd127125064a089d582d2253e0b283de928323140b6808d011e253a452c8a50d8a1afc50b48a593f61af44ff4807900e023404888fd11f60ae412389330d96248c2e985d7124d201e45b841b028e023404883190e66229445c8341100a201c406882321820f2c17482a7056e22c2452c0cb019a0f1445b841b018202346f981870b9208644628169114a023c7c548c5811a023c4a089d4830f061c4624df38e660c644a9c14712a525066f98ec1035e39ca462c41b116e231449687330632051c06680cb011a0f144b4839f12820d046f983851cbf203440249d59cbe3d824d5c77d113125b687683e292cb1ccc18c895383160e1489b880e926308843b4491d8282254a47ec09301221b0c36689651271061e0b28029019605a445b8163125a23140c3896890fb00e403a91e310f922de20d8147123a23f449880cb019a023404783c5041222da4b2d2711265254e4d585a313a924c6498820907bd24c62ec808d011e04ec2ea81c703e6249c4a08952924f249c2d1893092a725942d1896c9297251c2d18965073e249a4a3c96d073e24c24a0c73306320e7c8a7491d811a023c0b68169038d23f601480cb02c6106c0668093011a23f4104816d078a176c92c89a3127e25dc1cf8e93098a417a47ec08d011e22de09d81c68837106c45b813b083622dc2ec894b011a023c0e3816d0416254c19a87230ea6168c4af441b923a032c0148163128e250492c895f0e66051c7dd839d1d6a106c47e83e3060a256c3a8888f10060d0418b8333048e255636289548837106c364895a9f7b0334060830e88373ef420d89529f7b480c2fb861f0e120f8a20dd25912be168c4a581410835) (ReplayFast.packedGroup 6 0x375611091708d0b1a146ea8e1708c601b4759847508ee49a484251bb858e46ea759ce171baa1a1430b8eb2a5c309cc97052d78b3e165c4df52af85d209d475a508784fe4302759c46300da11d423b90871d664282939c1d92445385e6ea868508c601b40338e1724e6386c23892691c2549ce033846308d6119c70a9269804e00642b4905f8ba610ba7fcc06d00ce382c2358e0c9dc3387c2338e189d971f8412d4a1f84e2287a710c1cd03fd385e3428dd50c2e118c03680671c3a11ac2338e211c2e3ace013801909a615a42174dd981a6030c1894dd7a0be3b5c6eb89f09bab417c76b89f11baa375e2d289ac9bab05043424dd380da01ac75990189b9b11dc7fc490d88ee428a342c90d00da019c6e886851b8f11dc76f468580ce01b44868ee100d21a1430d817a8d0b417c486868500ce01b46e8806b1d96118c06a80c30a861c2c6e38ed0921b11bc4864dc784ea23a2486c0671bae417c0338dd51b8e3734231890d1b95373603480671ba605ea486c06700d637340368069121a376432a89e70e921a1c392858ea4bb1dcc4474dd38c36372e2358dd29b8f019c6ea80691b8e417c92e8dcb08d615cc6e9861b13854976033806903e605ea927c8392366444c8db800b0299491e43386dea3c7189c3244e078e4a1c7c2c74e019c0e38028dcc8d503f225d28a7c6a10d3e189c3265137858a021c8dc4ee3859a488a342c06d1dc51a06342871f0d0144d671581cd1c4d417e76b85a70b42166c4df8dc3139d3fee23490689fd7009c00c925c9f87003c2224fbf9f7e3d940d78e769f7f06c40d58e629f771ebc0a54dc98b9a37227c5c4ab0d653dde19e82cd234539363a18e4c9bd3074c9ce4dc981a2008c2ed81a09b871d147554dc19b82372c6df81ad1b9137066e08dc3035e37a26e0c1b1035637027b8cf671c15273600a8005264520b601f8075081e20b43c149c9860a0f8a346c9cd0d1a2722749ce9311c13d9e236847320cd3d6e8ff878104ae21aa76bc37921e93b060c0817f027643e275fc3e726213af64b382f513993ad6036806b00ce37f47f582771ffd3ace036806b00ce11ac23b8dfc9d633ac42ca85a112fd3ac64c1859713853aae03680690a9a163a749c9b304aa2492736c92f13ce095447449c9939224a412a88e29c0f09c47034e4d80da01ac37486849c8f0ab41854df3848e364e99483329b0301ac034831b06c935f6036806b1acf189c341490d81aa030c4864cf380d601a41d9835e98831e1c41c846d087a2ffe003807497cb073c98c4a1f858245c23b5c76b04b5285e0e981d5229d284e8a683cc941b0a7c191839494130f9c233843c940f08744ffc2cf04b527de28a89eda4e6212a417c82f10852796884845a93bb140c22d49db8c5e1aea4ecc66d274d27561f784b2937b1d1c3b045c18b8245823cac3b126b51e4e8af8266831f0e041528793031e000c00887948f271f0c8c787f70f260a0c0028096937316bc0c94795857e1e524cfc1d30222054a4cec06103b61e824bbc55507fb0ff439549698b86164242fc2c704bd204608f857f02c51c5e0ec81528b6303d404041b58e5e1ccc2d892d5240606d42e98717077625a438cc6c117991c5e62b8c2b0de61b0462d41b58e5e26740da85d5150106d62d892d524060b94397899d0e6625dc4b483c30b92363c1ce85f70e321c5c0c5838510221f3442f85b70e5e282450685d10ba6356c69684c5036a07cc2d2861f0a4633ca4cec5b125aa1ccc397920312ee25a41e185c905ca0e742fb87190e2e1bcc6c98a15142e1754542818b070a20443e6885f0b6e17442e98d5f1a6213140da81f30b4a187c2918cf692ef1ccc4bb86c10ba62f324bbc5b125aa480c17285f70e5e0f0c2e989b90df2174c4ce86c312ee1a8c1be86c1133e037435f8d270426187c07d8107056e0aec120829e93731b04696499d8d8226724bbc6c116d525c63608d0692d32ffc3798c028b631cc42d885c91acd16c639787311afa1ccc5f287190e2e25dc1ce83bb188225c42ef875d12d218bc38c8717262e1ad424c827f0b6244f41c1496992d231024b8c72d12e21d7a4b4cd810d8234444b483851337204442f85b292ef1cc4396872f1afa1d844b8c6f312e125ce2ea81a092e3360436085d31a2125a60c585db14dd25960358269005603724b0c319031644d24adc6e912ab1d0c3af4953892649a424b494b86da45524a3c74707661d8a48ec62712392506324864700b24cd249dc32102720cda499c415084a00d2496c01d249d23d60498091255d23ae1ba90f50836201c47588d10d3123ae066802b04ce106c403837511d624ec47a8927141923ae20d880706ea024c048892d126649c436288ea926723b406780cd11e21bf4369907a925b106c4038375019e03340498091125a40b483a89330dfa281c353907a9267024c04892710d8a27da496c0cd0056099c20d880706ea033c0498091124e24b437e92710d8a24ca496c0cd0056099c493907b0126024436886d30d6e24e2493c2552019248e20d880712b623444aa491fa5de01da45cc21507bd106e20d88c5123622e43648a1e923b1a2c32348b98836231448d86c3117120263a18808922f1924393833292271bf43af49119222394c25f8e4c922313042618f3c921b1c142a1490b8056099a47fc729066923161ba90f48a1f)))) (q (q (ReplayFast.packedGroup 6 0x20dc000800f10ad4e561a2826aa6230f6410c530d844609aa979c6290c914bb6075876aa5871ca41b252c1a2fa01d2957c31d07294a9e1f38440a53b4a9c0c15287854647d24e6c4ff05be1abc37e476b939a1daa42fc22110bd41ee3a285530bfe162283ad07520f61a9c8165273a4d249cc36386c51a4949ce9348db30d9634c2934c6bd0d821afc693518796ee1b246af50a7820e040c30f48df88da237a846c74b0c4e19f283ec0ff062524361cc82ad224921e648688791c452436237890ca0bf102c2048ace8b83048c2e0501b88ee185428d4ff78f6a05427f8c21d059a09627f7c0f526193fae15686451edf08941264f0b8c6600d2783c3ed253512761f484bf09393ad633289dc9d631abc9cd4545845615123cac1e9071e0b741a5811b02c60f148b085530f2a1d142c44ea3a5e60f1270ec63509521aca6f2c03b01d601ca6f0cde1190216646514de18b2a16746444ddd844609ba4ffc291056926b638f872522be1dd616a82688d1b021c08881d3230d1a1634289ad0b3a2692342c5a30b32270a213c65513fd026e04d84270d0a11bc034806708c601ac6ee846b08ce37946f08de720be1dd4988868c9c2306f40524d7d8e8635f250fc21d143d382e2e181a09c070734077919e9bd747743fb93a89bc70cec9a14dd7903a1b7a6e9d115088937362ae872a8d0b026c237809b00ce11ac23385730d0a38546e687751386169c6e9477588c6009c00c87751b8610ba6e9c8e5084d373604d846708d6019c3428e1508c6417a477c5f70b151a163428deb0c3a118c06a80c30eea14f2472c379139d1dd62eb8dd68c7f46840a644278d0a049c1bdc06900ce05fa155c1db047b15e40a6409b8d0a01a404d80670257049c0bf409b9bc60dec23180d5018601b401380190c7e239404d84771d62412a04dc46311ca378c342837b007601b4013801901d61dd4086809b055638446e98275058247043c087830f12462c8bb87d9100238746e6821d04b6194409584330c7608f2095c8ef018600642af8427025606a405182a10d360be2477c0c3004e0064052842f0352380a155c06d08c603540618e0b253a243204dc775021a03ac23180d501a2030c036806b00ba026c4868e9f0556406c84e82c123821e043c187af0f1e4bec84083d525863a8c85342ab804e006426590db0b9610ba04dc775021a03ac01d846300da23bc6e9827523821e043c187af0f1e45dc3ec8e1d1b9a026c23b8e9c81370874013801901360aac25e823b0c7610c2477c0d50186009c00c8eb0813701b40128099013606bc93482a1054a23bc7b793411fdd3a8e0ed93989c3b3fac2af812c8eeb03ac01d806d08c601ac0348019004a3c2c13a84771e8a01cc7a387830f121e3c4008e111c9e387425e809b05420aac3ba8f069c3b01a4036806b1e160b0406a80c3004e006429f84310dfe191417c82ab1e0d3846061801925d923be03680691e0e3fdc08692fa91cb378c1bd806d1d6a18fc47283d500da01ac0348ea301d611d479c901120fa09d4160927291cb118c06a80c30c3a384429e48dfa11211cc851463f80da118c06a8e1d0c7e4b04486463f87b2034c87491ef2402118c06a806d004e00646e98eb5080210bc21885cb0c8a1a2431f84b31b9a1acc13988ef11be239424d847721193ad623b8475210938761ec8e1181a2030c2ed920e9c17243426a8eb29c07157c0954df5a55e01b475a82731fe1378e6f5868486f701b403386851c1638741bd4dc5836237123b6c08904421db26e2c0e301310dee033806d08c603440618027003237142af85a10ac21694709842f1bc637ac2e9821906f627c26f5c06700d24e526f1c4631b8a157c013801900da019c2b08e130bb610ba6e2c06700da4edc6f18dc5018600646f580a500da019c26b84d91c3611c47094deb80ce01b40348de31b8a049c0e2817a9bc7019c03680691bc604346fa8deb03a64a1c9ce4df58082019c03680691bc604340358dfd01a6034401181a122c206a409587a50f521ebc3c892fb029a384405681cd071e025c6fa8e0305420a949d18e04a76f01b403485cb134a162c2f98ed7135a169c4df4e1d80ce01b423193111c3a386c238905f1c254e7602081af0255417e01380190ba2417a9cac12702f538763429311024e38749adc067266b01a40bd4e1d80ce01b40348de30c3615c470e53198de61a1a988c59b0b3e4c0e76b89f0a5df01b403587490d054b5e19e8886a4d30aac04d4ff990d21ee26edc06900ce07440ed8dda9ba34bac41c47758c8a093228cc7750a31371e3d188690bdd1a1623180d50186009c00c8dc70d0a3744758c4d31c2f10bc2e8853c9ba301b40338dd11c1611d48334dd188de119c70446858d0a177c9bc8dd10ba20de496b89a50b4a273a6e8c4631b8e0354061853d0bae1a142ef937906f2118c75892d71349371e34285df26f23fe46e38dd102e649a470b846300da01a4758847508ee42147a285690ae22692934c5df1ba24de423180671d6211bc235856f08ce26942b48e149ba305cc30f4dcb81d609d4160886b233e1e0400180728d1b118c06a80c30a86270c37f85a7139e0dcc3464dc780da372c2378dc69b9701b40338dcb1ba13fe60368ff908de11dc8364eb388ea422270bc5df26f201b403480671bea4e546f1857113851a1670b846f0d09) (ReplayFast.packedGroup 6 0x484e0499212a993188c4424db39b661af436186bf17294eae9d58b42a98f189439b86d3295f095432c5481a28614149e654398da6401aa1bc607089a162aa05c4fd0c15147e28f940aa83f113437e53eda43610c29efd4372871479697884609a6f00cc69b514b85c61e4a349c5db0d2524162a483370c9a049c9f6469396c61764a51869322962414367941e920b168c5cf46938d261764a51469396d2176436086c3120a1a4c2d1947e8d271cec3494d7385da42da349c693063a4f7c0cb8d7323ca52ba9efd3df0d2a5202a62c55521a5530e06d82df11f1530609d8336a97f182c3b254bd8e861d82a5dc743089619f2a5cc555282552de2aa844907fd525e1ba91cca89f1b0469a51e5863a35cca589497289e2844324819723c952d62aa872aa9670dbc8aa54b18286092c19b54af838226d419b872b0c56434aa56c6d1288952ae212864aa95313f425a53df87320e5416e93dea83b189ca0e544f8d2a5204a278329065624caa53c6ef0a4a1c32a52c2e304cd5076228941ca947528c36786c116ed528e68286c316bd52862a485b2a7bf4f7c14c801f006610baa40d481224a19229a8c62726a12d8ea5086c10d862d8aa50cd1d0d9e2e32a4bc62d0c56525a8c3d1870d7a1b0c5bc4baf8e661cbc5d7549d97ea16845e054818e4e18b45a14ce799ce32026a8c2ed0795339e2d38c6299b32f4c2d28bba998f339c66c8cc7293934de017855d2901339e69b94a119cd34de69b8d510b3e3322a50c5990b4a334aa4fc4590d0135ce047802b1685339e67385971ae552766a0859b19a1526e0478091072d52662a69412a92f524401a819716855256064860aa92717846c2549186520cac01a4bad8e661cc45d6548f81b60324187548d87620f7aa45c2d30531522616f8760a90f0e4c895872aa90b0ec43b1548387de12d2a40c3290c5a1caa5b4cb690d821b0c35e8b6aa35701848d54b9d973a1b0c35e8ba0a8ff51fc36086c316d951fe5cf86cf1a6551f624d8d2ea8f71b0c35e8b2ea89f191ca27864ea8f31af43618b8ea8ef140c22c547586460eec1ca4d3186460eec1c94b9d9b7a1b245cf4b6996d234c43678b9ca8e70fbc25c4b698d8e1b245b44db39b661b243628b929b6736cc3668b9ca8e31d2ca37c6330e5551b6392872128d92d0e1cc839505ba0a625a0cb45168642f45a0546d84c61a1aa35c6270d12191aa34c7490e55515635f9454a8cf1b0435f8d00a7bf4f7c14c54658a962dbaa31c7790ea151863618b7aa8bf151c6b4545d84ce1a1aa1ad435096d4f7e31693dea8b313cca2c545b80b210caa2cc52f096d515e2d18beca8ab1b0c5a35453803e458a437c86f111d22a63278649085222a2a28c39d22ad47a68f48714a89f1c9c892544d8e960d92a25c5c50e5551263a484510b11511e295868f0e19511639d875ea8871cbc3a8544180a202a21fec3fb07f950fe34494230d021c4c846885a9ad716642d18d6aa86f1afca1b543581b60324a1a543d820e0c2aa1dc323075e0e52a1cd4390d9a1b2c5b4543997261b3c69254378d861b045b2543586165082a19c64d0c921a54217543180a20292a17c2e9056950b636086bf18e950ae36086bf1a3150a636086bf1a51509e07d80a4a84b1a3c34054238c4e1a24324542189e613fc388541f9a66168c68e541d8e9219f2a0dc32326a550661fa84fb096929ae2cc8a6aa82f16646b754158136260aa09c7450e554ff606380c927f950463a48686a81f026c4c8513da27a0e22a06c1010101502e29680dca813155401a540785d20f42100c20101b950163e38710a8071d0c3138686a8031d0c34353ff83164cba9fec29f006612ea9fdc55700694fe62d185a519c533962d185a519c94fde20e891ca7eb0d8c9f9c1e7023606829f8c1050a854fbe4bb84baa7db10042b153eb820e0c4a9f4c3b906c528a617a8a28a66f080c99b4cc78b3a169c66353e7806a0cac9f2c5570e554f8e0799214a39f473c3a8529da53a06029f0c02501a60a7a9efc2250c994f7620e864ca7b710a4124864c892314ac34a841d0921468e03091a2a7b31af46db53d78b42168c67753d58b42168c67c53d3813625f29e8c22b05b60a7a9e7c0c7018a0a7c017819ea79b1cec3b153cb83f232ca66cc5a10b46165466c53c98d7a1afc6ce4a158d7a1afc6ab47cb91261f2a4fecdbd0d8a36d24fcc9f90d7a1afc4fe49f993f21b1450a49f781da27da0c7c2c3031d4be602c92f8a54b038c95247f183aa1fc29cec0452739406e076901a9d6313fc7584c4181da31029a5c0f326954e5e0319396a723138c9c853c783e24d72982c1eb26094c7e0ed931ea61707ac98551f781da47da988c1032621237e28488de8edb018c3b64eb388de3aca4dcc1d7137108e601e8238a73f13bc9cf538d85ae4e328f9c10723e54c6e020931a85070b2414151a981e246a28e4c0ef239146be27591aea35b139c8d6511983ba4462450c2cb1141227e032889ea72b08b49ca4feb80b23faa24ec4df0939382e0f58e0a9b8b01046e251ef85b247ba9b7c2e326dd4af60f292bc912b018444a53c581fe22322e0c1eb0b8126b633089aca78704ec4a545b1808e16c2983c1eb260d44ae356912aa19f0b6c86753c18caa1daa9dfc2df01b94ef61118266a7770c8c1b053b9876626f29dbc2d504d94e762b0812c906f)) (q (ReplayFast.packedGroup 6 0x19c02e900f0da21b944f586250cb2195c73682530e8e0c6c1b4839d0eba0f2c1e682f304ea07cc7128ddb1bce13b46e3500f84f223e44f3872f0ea22264413896b0e1e1c341748d7d125e0f2c1ce839f0ec225443918395260a1d926bec9bd13df0e741e549c3860a1c3a47cc2790136260c38dc68f1c9909e64f782790d8a278a13cc2790e361a2ca0a471b9afa09e64f7827901aa034c37e809b13061b2436386c5121e26544f1841d0c52540a13cd30304f227bc06a80d100d61d3c4e189e70e5e1d4444b888f10e2200c9dc892f1cda1c6c36989eb204a0cfc18b831912a20ec489088f9201e1d942e189150d3140964f786d313d60354068839d0ec223e43b290078e3e16e4359471ba77239b449789e701aa034403590250cb21a6438d8625067e27ac1ce891511f216e43b249c38136260c035806d0d021a2c4e149f18d7e27aa13cc06b00da09e4a0189c3a80218bc4f586bf13c509e64f7896b05ea0354068806d00d601a44f382791cda3b5c4f8872f0ea22264413874707960e743b383690e52163c34286538b96182a13cd30313ce27bc06180d3062601ac4b582f5200e1b4c4f5806d1ffe194c0348f0920b60354013874f0d321a7c3a88573122a18a444b89c30fda4de42ff8279096608dc9ee505b80da01ac82d904f0caa4012679c36b19e555fe2b68685137e16544f8557d8cf25432620c4e118814d2e162934aa60b13dc982509b8bbe426a98dc0e326353d6e0318f5a8bcb01842f2517f85a245fa7bbc0631eed22de04588b6a33701848cd4a178396285a98ac1cf26294ad615692b4a4f70b1c93d524f80c2493a8fdc65523f6109aabdc473007e01d2abcc7e30f0e01cc002825a90af310423691131112004c0018856aaef021c6f455758096454a4abc30305fa037249bc957126e0de460246fb8e861bec3b0556da5aa480c1db83b509f2037408383e292af43d46028937926e255c2998bbf0b4a17445eb4c0392b61ba4404868925661c3a4abcc030ba61b1c5e5442f80ae10ba49bc93724061744ab68956926f24dc4abced7180924de49b92d50ba255b249bc9370eba187a49cc10523950e5e3b082df29120e5c09081a090c321843a848cd8dde233249bc5d117ae174c5e58619127224dc4ab92e30d8e300a4abc7450e7655d249cc6190ba255dc5eb49378c3217445eb9579127224dc4ab5579aaee0b9490194452ae955de96a93cd2aeb2f8c2cc8c04aae70f74ab8c2d9270d55be1db83b501b955b65eb859917c5513e9fc8ccd0b4e35326ded44f1b7a1b1c699544f8d7a513aab5c2bb05720bf414f5569aa920c3aab3d5132a3d55960ab8364aaaf1c8439181248263524401a8131032e155caab556381ea029aab0c62b0832191a0c7c0e5031d557e3a6858eaabb1c9c38f836299cf1ef43c14cd98e961a0a316ccd919cd090631682410c911bb637186ed053d556e1939160aa7b18b4a9e55598aaa0ffaaabc159024942b6856879aa96b1d34a5a555585720aec17f829eaaa7088c8ae535386364d4aa7cc6e72a921c42632d4f90b32169463255518dc61ad2a9dc2252a754f963a493e4a867193402b9432aa47024ca91553f83e20e52a19d53f2865553e06080cd0615553606180d30615552e169829aa93f53dca4f554581b65512aa4c2d305b21ad2aa3c2d3052d460606b9180aa8b03241855543863a0cd2aa0c53d0e2153b60f491609ad335a4a768d82aa470fbc01a4c19aa4630642d28c30aa47168ca9144b9897218aca9fc3ef0c9954f600f8033286554ee06d8296aa730534005886aaa6f04340a6509b89d2426aa9ac2dd053d54ce3538284aa630fec259552b80d207b408f940902c5336666c85a72a555316a8f94c493d3057c8ae89e92a5f0b84134552d8a02116aa2fc5791bd135066a0945f1a8d5086a1084b6aa572edc5dd85a3178154a63a595130e55549ea8b872aaa4b0fb4a8b55238b4e305aa90d51306c1547e3a693e4aa3b1ae43738296aa371924393862b0c5a0cdc09b8034aa332d4c2d18b50aa2f0c7c1908034aa270c94a89551596ba2e442d08b7aaa270c9c01a551189ee14f26f3cde70af2387aa87c09b11b5543617182689b97018c6e5493b92760cdc18f8034aa17383c82082752019542612382baa2bb1d348ae549d82760ce2673d49d17b531b66338c6d191216846514c6799ce16942d18c66906f019441b4117822e04643954201840e0802624cc49124e2adaa83c2210fe1541616c8312aa07091c32655018eb21caaa7fc019004e019c0368435091d53f600c802700ce01b421a8492a9f753ec2d2859919ad53ee666859f1a7953e6631859f18fd53de3a4867ea9eb112424a490181362402a79c3ed08b953c6293853926f953be1d88392a9db126c68954eb87724df2a74c74b0cfd538e20594e2a9cf17dc4ad54e58baa1a4a0cac3bf032a0e52a71c409198953861de86f10ec151962a494649a8315242a58d40a9130ef4a448392a9bf44bc1f154dd8e921cac785c6311e15536ea388034a9b300cc1264b6f8b3a168c5b754698aaa18c4a3454d78aaa4d4aa6acb730d863552a69c59d1a7153465cb86c31b69533e374895b0e1e4acc3864b9f8d9a1afc5cf4deb8c0e1d7a418c2bf1bd51036418840ca99b0c74a6051c784ea471aa65c6cd0d7e2dda6f0cde119251a4e2ed869327bd) (q (ReplayFast.packedGroup 6 0x5602903c0ed08ee146c903807482ab05540925619a76a4ebc15c536585964d920cdc19b255d585e8cf924f2c2b004c21e4ff59fea40341398e0eac270e640f48392ac23081430f55498242067a373d5490dce1c3ab07c6cb169d583623684651c315826026808093f7133c2dc95ae88f311e44e3c6270dd21d0cb04867c88f3189c374874308f219f24d7c6cb0d8227ea4d3c9a70b32168c4e349a7934e16744d755838e4a1c84ac14e5b8502024c0468091011e02547448e5b0936062c4ac48a591ea2292b05c52b0e1911e6060946b0e1a11e42699292ac13033c01686e924061c34299845893b7024c04889daac0f1c8c393867cac0b023404882b69f7f06bc7354eb99f7e3ae2b01c0cd0196106c1e25601835a07f2ae4d1b3087d49f641e95c8a46f0244047927c913f227c91b89b8abff154c2e355fd8e460ccaa37c74328dd57ee048809324e127fe14889ff2bf30ae4afbc0f90149499e2ff9266abeb4434aa18055295d57ce403841aa1f7170c87d55f183e24d8aaf7c78100e520ae419882a89ab135402955ed83b254da430c73310c157ae30392e28d0b1a144e755e99ab24f5c6cf55e782da1632a7bc4570b155046a7b941108a21a82ab9c62f0d6952be14882950499521e39b94aea9030ddc1d89481279a55cc8a1439187224c1ca435573aae65232af2c6f30d69514615a9451267d50be1cf90c1079609fca1755e383e2182a2c9c5c72612164aaf0c2e122ca099c1168332abbf0b843c955dd87f616fc25d55db822e00d2aecc3b107b9575e395868722be0b841a982668153013c05455d5a2c6216cae9c31f0665572e12391e2aacf559c01a4c038dd21a24601870caae31414ab855638e8a18243b1553f8a0a13f498b4ff383d654fa7f6c7430de619fa700c5532a6123a612a88e89bef3fb47008df69fdb3fb413a82731fe53fb67f6827720093bfe0e981cb03ae3bfa8fed5a304ee47f2aa8d4452566450a6e2c1b10082038c04b86cf1b8925ce2e48972905f0fa424f882f081d011e0239562a897512c1cc4f5f8c5e554272ed5cb1ebe3972ae8c7071399573e3719316ab9b024416f8938ab9706c472e4e59836206ac72c4f7f8112021c7bf535f84460d649af53c189de4f02ae4c1cf01e21e8aae3c2df053d571639b8255114d3d8e27a845e8eff43041cf877e9cc339840d781ab1ce9398673081b11ec53ae675c8e3a9d5f3abc71755c38042020275dceb7035a3b0a75ccec5035a3ae2738c4ef1ce13abe75781ad1d75570671c8e2f1c7613bc10e8e7187ce119c8fd4e5d9ce206ac72e55bf88ce0f9c11084ef23f53d7e0d78f5eab7b1a9c4c6490b92160372ad1c03d2b4556ee01e8074ab7309d4abc55b784da09a41a7915eab6b04440a655b384620a5aad8c7a9025d56be27e89d4ab5b08ac3338268ab5717a408585ad03410fce1f98430ab5308c489451fda3fa0bdaad3c6610e553bb60e78eecab4b0cf40a855a384ee01caad0c3eb09ce10fa01cc03900e9567e06280d90a7d520e2799482870b0c641c2559d89ca13bc74e51d3839a474c0a5505d843a096a804d009067a417294cc0f12531566e11582db04cd566607f959785aa0c4aacacd991aa6168c6d8559389f60fd42305591a492563e18d836b00aa0cd2ac6d32d087e562e007801522e14ab623592acab1313c4370558785c609b2ab6c2150bee55b430f558582be0602ac1c6e90cf9560626f8516aaa7545c01a81330669253e1b68747129d27a61b6831b2aa627a24a7c31b25060ecc4a78362a82b14cc24b531d828215aa982c7450ebe17fc981c4fd09654bb639487230b194a3e840904f1d3e44a41529034a5070dac8aa523f86d64b7a908c0592a4527a61b689e8a3330b049764db59b6a34ce3658d32a2430a4c1448692a0b7077c0cf47f981e648fa004c70101e61a9c16584df010e4a3c3fc87a300120a12812c05f2421403e8af826a9d0b19b496d4e6daa8644a2712d39508c24794019834f04d5379e2768a089bb713842b98a089b93040403381f12331371e04882db01b935f627383eb08790a6e14d829704661aca679c11b1c151e9e01d87a693e3076c94148959b8a4c7444a49eb8c521ad24f3c6e50e1d278e37286b493a703ac03b49958f0e01d24c1c62f268925ae41c8951a22605321d3c2cd074d24be03680690b1624a2487c4ef043a47ea47cc18b23bd23a618c833e8caf1424247436988d2424a13cc4211421029e3a2806d00d2154c2ff859280bb23a498188f913ce1cbc13c80d30136260c02e8695014e25ac3a88897111e22643f68803104e0da417492010e0e195c4978e6d216e229c11b8951063a0cdc1e58141073a53fc6e492ae8caf1cbc3a88899104e35f21b4c2790cae0da438848c78af2215a1b4c09b13060da413c48a786320e7c19f46578136260c13c865700b9029e13c805d014e026c4c186578d2a278c37289f0814f029c13c809b13064cf41b4c52b0136260c13c805d0d2a278c3658994814f026c4c1827900ba1a544f186cd121d017604d898304f2017405383051386498c37289950d8227aa053c05d04f2026c4c188f901aa030c036806b00ce009c00c890f0d9a278c2488995014e33cc7368e85012a231c2e789d30966407c24d89eb0dca245202ec8f913ce1cbc3a88899104e225c438896b04f2229c036806b00d2) (ReplayFast.packedGroup 6 0xab437f830cad5739042b796aaad5f0df4b56c1a9033d5aae720964510660d5406f843d001e001c71a8075069a0d2c3c28e2f272e38dab52c1071c7e040c71580df0192031471c937b2af611cc3c0878b1052214424e85150b5a1834309860b1c815a860e782c310d5548604482c9236d0d561aa96ab246305b471a435d85820b1c71992311c610d560af816b2a4238fcb528e3706aa0d74b508e3b09de59741728e44ad434bc486c552182de057c03484e109be139471d8e3d1c8a024c1fa9593220a5a843a5867900fa5482b55c15f09ba060c1a88347069638dcb528e3f1c8613842728e3b1c8a19948f256a59c56057c0ad80692d4a03040638107020238cc6df818307920d341b883731c5e09d45668ac50b3a167c5638523157d5a960af815b00d20cecb1d8dbf03060d341a883471c5e5a9471d92f12d534a6cb53c47f1c855a9605880bd09ba11bc27384ef1c7a391404980dd05be0b647188e33044209d4b51c25922f601e2b50c4dd0126138427184e51c76390472283f508b201fc880569f84e65a7671a834d1c5d4d5690d9354a55b076471a834d1c4d1b5e23580f100ca137c04586d71c6656b4b4f884b236e073c0e88e371c82589c8f6c7012c851b5e07883eb09be019c07f92fd26f65a7472086d7039e07340e58e371c4e38a40479101255a391442591b31afa10fc2b6865526920d6471746d7a5fa4dec07883eb09be1b5c21f91b310964ab236bd2fd26f603fc07883eb00ca137c0458615255a2124423884d108221ac3eb849f057a07fc36b83c723da3912b4ed2fd26f603c426f86130a2a212c8d9969cad3f5a7c0e6963b1c4d5a7ead680650116137c078886b108e0fac8d9843f0ca235f407884df255a589c2b9937b0dfe389c244869f02de43d2ad6c2bd057e0b041628e311c5e56b4722569788d6019471980f304ee00f403b87811066462cb4b8e2f05820874b3082591c8a0cec28284ff1c8238f49cc8d7d03b6075c2b68e27269238a2b4bc46b1c6603cc13b803d00ee1e2c428878910021e0441996970ca25a6c722850509fe390471e969d8ade35f2b4dce3304ee03cc1628701276a0be4b4cc2a31c615a5e26e80f3242e38f427f8e450e02178e2f1851aad2b03f49ba8dbf08d609dc01e9682ad270f4c71a569182c6389ab47c4e51c895a36111822d066d5976276965d1c815a2e50490df1c715a268748e34ad0f0f6471a56858ade3902b41c0ed00ed59360bb8e3490eb33cc717822301e620fc42388752366219c277806508da146c2f18651276a4e9c71882e1275238dc0ec8e2704d64aa61a68e348bc711b42778881242e110cb268e3d0bc64aa47205453a8a60202b40d3bd1c594dc6165828526e21b6ab3fd1e51c7559f6169830b0e5259ee1568336acf313f4aee567782b60d8ab3ad59b2ce70d2471a5671a7a20e3cb37d18d1c511b661f583e91c7638e423e960886230e2c06482dd055a243418886a30dea1bfc36c8e449bab02246ea566d867659ae7189669a68638a2af7c089011638c471e84f326c5467612e919d23160004af75667a34e390ab32c27104ea390c7168dbf19e6469c71f4cf3859e195427780f30e0259846df8e3502ee38acb13846b1096213c8d98867087e110c36d83e507d659342b786a31c7a390427e8cf30969598e32a84ef23661f8421f8015084d598607982cf04ea597e23693c0a907132ca41565d89ce138471e8e3f01263722b2dc4cb1c7159662e1911ca2d70b0403191710f4245ac10d822110ce0a8471886db268244a4351838b1685595e0ee81d51c82170c714565590ce213ab29ce2b0212073c8808e36923f0004006891eaca3199472152f982c6204408e8674a447488c7134e0b8bb6382a679c1cd0396389c71485db19e54aa627092f910ea20fc8d98847087e1fe41f2801507ce12f49548e38a5f30b1438084e10dbd4aa672182c50e021384ad794a90b861a8c71492f903aa074c7168e371c4e5944717865504e21b6c954825aaca303cc1ac964f8b0a38d2b26c00f058a1c0407984e100ca1e8c90a881d0d821b72b25d3b51c61592613b8e2cac8f0f2471b56459c6a3f3e0b7879588de36fa2c2d63f039607440e78e291c8238dc9a4857d0b0a1e54aef8e2e8f2b4d242c187951c6238ec0b78dbf08de15b47e796438eba39127e7d643273e001c7e7564389de19541108089059e01a403191fb087e09cc41d91b3107a38b48b9878b11420cecb2091b702da3afc03a8e2b1c7200dc0e581d1039e38a47208e37011e046c9a485850afa441c9e3921b00695906074963f82da38aab1ec02121ed21de16884e508b2116c2b685830ca239040ee86df2722219443b563b82de38d28e8c65507ce13bc22248b1843e4742331c663116158e623d8eb4ac6f037446692e309ee1c42b19cca91907326c2d18c829cbb168c5c44b298b462ca2437d44310de58ca47dce5d11f558d62bd858122bd58ce311865aac6303a40fd562fac260692b16cb3f168a168c5a650ad8b0e1caa773d0ad1dce130c71f50ad898e12fc71e49ed87020a1a455c0ed13da5602041c08305961a9c27588ab215958ae281957d0cf200cc2305629839a15cc0a8562789c21854235851aac4b008422d56238bf64b8ab10c4e5240d587e02c843490fb038443e561d897e5604353961b9092210424f5581897e))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc7218071274e09a49da826d1c5a5c0c718833b04ee5a7c7228089059638cc7138e352e220d249008e251c7e38acb5e80ed03be4d648cd40719c8636fc02f81c9018a035c32886670cda19ac7228e3b09de01c471381ed03ce078471b8e291c560b4404380e91d7e1e6c3d08e39237a219c36f86ff02c2099cacd821b1c620a0c15082ef061e38ca0b0c0d10196098cb4f835702c24d5471640719c86199c722866d1c7613bc6df92b700e239040f881e52ce94ade6df80c501ae099cacd82231c5a09dc71992b72e2336fc71a82771c660f641e996759c4a38aa038ce3b0af2391432881c9067605443dc883d2e0a1114038800f0026466c16882cb2cea38dab87c0d72e1b4ff4134570ba22a0542b84d2a71c715c0e71682771c865c0c7194dd18ade37446f3570790ca20e28bfd17f1c655c162bc8442adf70cecb46c0d72d1a099a712ce431b7e03a471b81c901ae017c712833b277a566c1368e2d1c6219b43338e3b1c8a13bca90878508de56ea712ce431b7e03a471b80d901ae5bec71682771c6638d4b818e4505a25c0471d866d04d24ed47128e310ada58d40448e4109e2468ab81c0c50cce4b1c9da82b8ae03072416884ef2dfe15e472081eb1c524d64043919aadff493c8d180892dfb003c71884450ca24ed2b7dce431b7e03a471b80d704464ef44ec93a71c761d2c3338e4505a213bc3ce8e2903d61d9ab7cd5a31c595bdeacd80891c615bd6156830e8f3b044404381c901ae1e72b79c33b04cd5bc63368e42addf15cc71356ed8a061182b5dc2cb1c8a0afc71993fd2d755bae0f68162aceb59d471856e985860b447198e45020e13e491356e7ab3638c2b72c4fd1c815b8e0ec9520adc303c4b14962710a21ee2b6fc2d5275e09b4b4f8e2cadbb040c92556db85c20404b268e2b039a5ad486f80811b9238e400f8e4107ce09a42bc86511ba7374c0a856d987d610fab6bc00b02955b56978845aada70b9475a8503005a0372b2dc651116638fc16d8e3105aa38cc1718e4500c20af406d80c72752548443391b30dbe1b8437f86a71c8638f43368e3b0886111423183e72cb614fa459c2db1c62022416a8e3305c6391403082bd01e6139438088b290ef391438084e501e6194415e80db0ada114443b8e2700c20764b688e2f05b638c492393a8ada30764030833d252a46dc8e287e10022097a94ac00b001a4a52b67c2e119e638ba43bc45510ed267e15e82d505ae38bc71b8221067a097c3da899ea7c71c049f156cd9c8a13bc27884eb1c76390471e95730bfe4472b65ccf91b5216846b056c9a222390a82ec27320b95b1e15982a304ee2a42b62c3591c6d5b0e2bc96bf8eba390297cc21f058e09cc12d517b81fe36fc01e81071c7e037c06280bd09be138427184e51c7a38ec7208e4507ea160ca3b959308c64be433c833b2d3e38bc12c917b00ed5aee07f8dbf020638ac0838e3f01be031cb5d8e2f2d7e5af413456c1a2fa0542b5fc0df01fe36fc0838e3f020638acb5d8e2f018e5b0471d96bf04d15b060818e2b01fe36fc0e6808900be041c71f80df08da215c2bc95bb1c821e043c2886b2a420b2cb218e36ad7f037c07f8dbf020e38fc0818e2b2d7638bc01981cd0192116c23084630ada58d4add8e410c2a1e0443185eead7b137c27084e31c7a38ec72096352b255aee04481cd058e09cc8ca8ee309c6139471b96431c815ae62b68e2b02f618542c18e4109c607442f75241857e0a8c8fe924123b95a5e2b685792d2158f60ed81d11c4e38ac0b596971b7d5696b3990bf27fb199c72153cf8b063902904c4e324114b3eb538e3ea3f7139471f48b1871e170403681f10a024d8c06f82dd116238cc07f93811b7e38b48fd8e2f25c20cec9678e34a3f7566c9da874b06a619cc39551419c6a46447164e178906390a458c38f0b8214040f89363116238f488285c327fa16048b086b1228122c6458838f0b8214040f88e1726c54376351829e9c2f037c03084df011602fc3eb838f012218543cc81ff03520f1c9c793cf26860074018862f2a5122c6030873f2a5a38f4018938f03521e62243c56d0202121c70b8e3b09ea22c48fd865121ba58f472148b180ce1f7c3f187d9222605440a6833d00064d6471b808f248a07a49b18e2d01ba38c416b88b11c6547ee50392451c59385e2b6848702020b3c32a84ef23f64e848e884451c7a38e41f284f30996013470b51fb907220ec8899173029a2546008825a890f118c24084871c7638e41f384ef23a247ec41c801112a143962b68e27039a3fdc2458e429fef437c71c8101010249147008e2d1c7609c48e88e351c66390c41c930f2226569471b4e01809638b41388e332c76389c71a80ff02ee38ac0e68e43043a018c0268e3900423ad472282cf1c0238fc98792e921b238dc328856d067a3fdc12f4e019c4e073407890e508e218542728e3d220a13ec39f856d0e9255dc71495390a2a12f44b48e010b1954e64258847234254e2872c4df011603c424190eb010238e49bd80211d6a3914b5b8e2f00c60b3c71a816f1c4e185423881cd21c95ade241866d269a116ab5ac01b0126030471e8e430102122c71f84830dae38eab59c06701fe0372b58c33b06b2463471352079c560d5419d805f00de037c0c1834d06e20d2c7178e37059a073c43592e1011200047168e31240e) (ReplayFast.packedGroup 6 0x38f41fa84e51c8a03b430a92fb23a61ee492988510dfe147425e94190b221b8c30096ec82bb0aac71f81c902ba38dc0f681e903e2389c9ac8e410ae205343dc8869272105761558e3f01da05744f6839b1c5601c4717806303920b3405f87d71bb6389c0f78e410c26482437f81ff24a7031406b83c707920c4c7194ddb80e238bc03182ab1c7e03b44f681c9059a46dc3f0833d04be00448cd49ed855638fc07680711c5e021c05a8e2903ce07a40f58e271c6e39042b896d087370aac71f80ed00e238bc0e481e103be078c7138e2926b238dc04382cd067a466a076c0ed01e20e6a0b0d64d1c550576328823d1c7605846df8e172c9a38ac11e8e3b055638fc0388e2f01b2116c22f873f07da0fdc2b68e3d09b6022c9bd815d1c4e3ddc71b81e903e238a42e38e410b5e32e20b0c9ed00e238bc166825704a638dc6ed816093db194411e8e3b01b227b48bfce3921df4b6c72149ed855638fc0388e2f00c6072401f957b13da1e0412a87af10d6021c0058e290296079c713482580ea001c21f47d38c2617ba3cec465255508f61558e3f09c208f471381e71c52021c0e480711c5e018c0f08e2b01e207b471b82cd017e21940f78e410ade4e4211ec2ab1c7e13840388e2f0ae608f4715964d03be078c6df8e291c6e03b4877423d855638fc23584e101e2185411e87b910a21454363962685570aac721423d80e238bcb14823d10490aae1558dbf2c9a38ac0388e2f0fa638cc16080ef0f391f4e24580d9018a1c2c2a185d32b3d1e761558dbf091601c471792531c8228343e98087001638a40f381e91c4e38dc3ce833d22fd494e92981ef1c4d494e0f58e2903e238dc0388e2f067a47848bfc7b522fd28362768a0d1c7545fe71b80711c5e0aac6df91a71c5a087424580d71fe2097c13886511c661c2c90093370d3d1f4e1558dbf00e238bc03181c9017e444cb1d8e270fa639040f881eb1c6e478471447d3855636fcb268e2b00e238bc3ce935903d238dc2b88f768f3b072497342ab80e238bc03181c91c861e7471b81e303da07a40f88e2b1c4e38a49ac8e4101d2021c3e982ab1c7628348bf9113111238d42b6930f1e0e38cc71c82c104ea00fc8c9517f9c861e7471b81f11c8207b471381e926b2078c71580e90fa60aac71d8a0d1c52021c0388e2f00c607243c391ff1c5a45fc05f4a0d89e213a47228a0d1c7945fe0388e2f01ae0b1c160917e85571e7471b81e91c52021c0f18e2b01d207c472081ed1c4e4d6472180711c5e072406b84ed0af20aac6e5945f222638cc16387871c6247fc7588e2c8fa7118c242847f1c7238ec01f92c105551e7672180711c5e072406b82cd256e389c0f381ef03c238a47208e2b010e03a43ce8e330fa6501c3e89252a80f01c4717806303924e644358e3d09e213b47228e3b08fe28361fa8eb48fa70f1c900479da56e389c0f08e2b01d207bc72080711c5e072413a83c924a64adc71381e11c5603a40f38e29010e07bc72080711c5e0b3403181c90fa61f448de886b141a13b4722879d1c754ade0388e2f067a072495b91e102a238a40f592bf8ae2390295bc0711c5e0cf41668e430392035c3db881b22e64adc13a8e3324020f1c1d552b780e238bc19e8e430392035c7718ff122da03ac716917f9c6238cc758c2ad23e5389638485429bb745f403c49ed80e238bc03181c92326021c71481e703d227b2557c231053d288e31786af0cfd283605880bd00e238bc0e484f11c8207bc0f889eda44638da412c33d1c6d1f3614f84bb06fa4afa3cec0b1017a01c471781c901b213a471e83f52446079c714939b1d621a8c718822113d917e607780eb073738acb268dbe847b07240f681e903e2389c9ac823d1c8105860f681e92cde389a038c07125525a32038c1612df601c2154d6731c6d08b6336826880e3389c03881c901ae36fc11680e90bf20544889878700f201cc237803d1c8638ec4ec8e2c845b38ac0f18e3703ca39040ef8e2901ae08b413482672e1e194419d8e45231a13c416887b70f3a206c43380eb22fd08b671581e31c6e077c714807101b2035c06880cb045a088c1158e2d1c620e6c1c082010406288c55781b90f9a20941548a8d280e0aca2fccdbf00e2035c2b885731c8238ec0f581e51c5238ac72180e913b25bec90c803d1c590586b46964d02fa0d141a7816125e24ada0b0d64d02fa389cb46833b1c5601c471d85732c521ec43db87b90f7a206c41e81611c82162c27686112d16584457d41619c765a341a7834506920cecb268e2b00e2035c0f5935902c208ac9da8a0d2e1e19443178e451bb619f20b0c1eb1c5238dc718839b0702496c95c8ab503f217e455b407182c2389cb1d807082c338940b08070aceb1ee441e84429c4b035c133803300e2389495bd6b71c85389606b826d27fa38ec06b8267003e031403880812b3638c4044822f04da072472284ef059638943a1867c9c4b118cb268e2b091638fc2b980f12c2d05860b086511c86199c3368e451c76376e27780c521d638e419d964d1c56035c6ed8e3f09165b6c71b970101de38d471983712401376e27783e701e21194b80843f1c6e20e40f481f122264d644f88e4082c3031406b826904da007c019833b0102058472142ef89de39120b0d64d1c5643acb5b848b1c7238ec71f9629222a376a038c1c901ae)) (q (ReplayFast.packedGroup 6 0xa8414691dd1c615856015802503b607340ec8e411c5638dc280938cab931a64721546d864a51b4a38481789ca13bc2758e3f1c7638f4049888a875738ac0e6833b01be030471982e300e201bc0848e35069238dcb7483c90756390c40b86670f0a4e9cb7c55c183b21e1403080ed2a4238c43c0800b10d60b3471793fd276956fe0ec806101da567cad587810f0a20cc3d78151029615b4005801323e63914b158e3b09c22204a9086512c9556ae0769366ab3f076403080ed0002001c001803d029638b43dc91a1275e20f432888811c7619e472291f389ca0b448db50e980c638c4044878110d638d4758ce3703b2389c0e7963e83f71e04419878308c64c3c23f84851c6e38ec71c82cd07ce3ac471882210eda042c0fd82d91c8a13bc32a843e83f73ac4718930f1c6e1c2c3c387d70f021fbc038920123e643a41e382a11c56477414181cf06fa38a4b5681fa9d630b4c75849d384ea274a4f6c65113d954ce30981d11c7613846e846579c7238ec1f384e100ca024c23180ed00e213f4a998e452b3e38ac32b806701fe5acc913922d05ae38bc7188e370caa073cae49520ab3f1424b26848eaa6713f4284807105b25acc2475453ad1238aa504c869107a38e4231861501da514c71d806509c2589c1f38a090dfe1c0421f856f1c8a194472089cd0eba38c471b8089039e0f24b5087d103fd514e231861501da514c72084e303a246a428a87011c8612f472285910cca16b4ac9856d0bd1514e71c86151c86120ca298dbf1c8a00fc3809620a8a7118c30a81f301da1424281806d05d2120c33292db1b7e042471c957b0f0e1e2c3eb88512836024cb2991012c8e07faa0dc0ed0a1238f477384df0a293dde281807105b25acc00d93c51c8537a604584e301da5934715806700e215c47bb8e370f3238cc07f96d31c851e662b8806301160744271861501da01c416087990f4637a48cf81a910d256ac71452eb8ada16b42f450d79c5e087471d84270fce1f8441e90d72d0a180471f80ed1c5e38ec10e84270fce2144b268e2b2b82589c3808e3325fa390a86bc4ef059e195403191d1088a110c71c800f009a435c720860108d638fa86bd64d1c5607448db80df010139c6b268e2b0916041c3008e4103a201c403396b523963914278808100424bf471c91a71c5a1c2c328941b1c5e08741678e711c7613d486b84591c0218342b6825b1fef4bac3f14e71ac9a38ac3008e4103a239c4b1d8e270af23fdaa0dc10709161c2cacc9453280f0dc471a51cb85b2472a9c4c2712cce38b28d8c3e709de119c328843f107a1e2c01f90e71c5646c4717887b2cca38ca8d8c03f07ce13bc2338651087e20f43c591b11c6603ac03a535daa4238c28d8c467007e439c71582d507b2480472150e781d201d243dc65108721b44b268dbf020e38bc34082cf0e1621ec1398e351c5a4c3c8749389055a38dc06d8e310c3a08842a1816d090a389c71c833d0ae6097c8d891d090f71b4421c86810e1638bc3288e3521d24e2416982a12ae638c443d95bf0d4e38e4a418e3c97ff11b42778bff03ba076c0e88e371c4e38ac16b969326ba1944873535d85ae11b4277935d21cf040c07683130dfe15bc30790e708854d7632a8e2f06b24eda5ffc46d01da13bc03282cb011202fc43587a322261e0441e935d17fe195471793af276e38b419d803d00ee5b7c71385792c2a27c25ffc089059613bc03280ed0f4620f4435878108da2ffa9aec06501da1e8c41e886b0f0211b43288bff97fe2202960c2d5061e0c4c27084fd24a638f490b883b10ce4b0471882cb266f1a9c37052e78b82575a960c2d5054213f471e9217106a46f4960883d0f1611b407682ad2b3608ac716953f2ad600f41d780771c6e5a7c1688e2703b247da960d3b504d238c410d92b7859654ca929c65124a638bc16a9619061d494e32884e101da019403886551c8a141416c86fd0eba1a8c71b90e5245a0374718808f04421fc471450e5859a01a471381d9067a37641e383ab102e20648d096d7017d27b632a890fa76a38ba300ce43020213dc11e8e3b2c9a38ac0338071234e38b43008e3325fa5ad471c80dd244e4acc1f3846705b238bc71b8e45039e243cb1d8e270ae63fda300d0df234e040427b823d1c76019c0388e3907ce119c4f68e3d0126037471a95ad2c9a38ac07782e91c5a05bc71381cd0ae6376c2778e4505c60b7c7178e31056609c43004ddba49e10f24f6c23d1c7638e423395ad2c9a38ac077808b09ce38d40b78e27039a25e62b996168c030a8c548423d847a008472190f70a3b00849e28e332b5a593471580ef07ea38f404583ed1c720fdc01880711c7e136c77384df0c2a11c428a89791092211c420886b2d4212740e681cb1c6e16b47138e29253e160c0b1941b29d908f6a96823d090f5bc471742ab80e20af41628486847b140422c85831c4e15ec2b6952d0ca201c41558e3f047a03b472186652222391416795772da238a49ae8e36890f5acc719423d855638fc272823c87371d7471b42ab8a0211642c181e5047b391475a8e4283df45cc42f41e5ac9a38ac71381cd21ca121a038c1e51b7e01c423182ab1c7e0314b0484711c71079603882ab08ee38fa0aed57b1c7101c60388e2f055638fc0ae84e31c8207c471b81ef1c4e0cf40f28e2b03d64d6411e8e3b09be) (q (ReplayFast.packedGroup 6 0x21c08e80b5021600bc1ce81d5093a1fd43f1918f0d5a1374281850509fe1e8c71d8e411c7a21142d789b907d60e0486e84a28d5b127408f811d0bd200c424e939b0fea046c7148087016a075405b8e2f00c6047408f8029004601c406e91190f421fdc1ce802f0d5a231c718822105061b0c3f846ad80c61a8c3ab872b0d5a527a9cdc49d0fea046c7148087016a075405b8e2f00c600c408e811f0052008c03880dd22321e8c42287e3231e0e74085802f1c824e6c71e85af13720e0471888c70d5a1a8c39584a307d638ec2c396eca73738a49cd80630d461abca4fd5071c61446688c8e4109da13a471d8e3d215b5bb4a4f90aca2331ffc71d84e11c7e44642738e3ca23358ac29886e529511ffe2c196ec8fc712743fa811b1c52075405b8e2f00c6021c08f811d016a00c405f951f1c821f8c27084df1c7638f42c186752b251f8e018811d023e127408d8e2903aa021c05a80b71c5e018c3fa80bf0052008c03884dd01ba547c72087ff0fc60e740178e3f26ea482c0808e2b1c6636fc1e4827505f61bfc88c8e3b09ce38f4b158651237638c435788c6ac571bf4ac4c6ab0eae1caaa8fc4e309da38ec88cc675259e27723fac023005201c406f80ed01ba13e471f449d823638a405b8e2f004600a40388e45093a037c07680dd1c7e13d427b84f31c76390471e85af0ade1fd286ec6a3118e38c23fad3a12e0e446224ece4521ba056408d8e29010e02d40ea80b71c5e018c88187a3108a1e8443380312a3e39043fa86551c76390cac9845d102238f423d8e3f0b5e127471c47f5816a562435187f4aa3f440c01892dd1c7638d405b8e2f0caa018c08d8e29010e02d40ea91b70f0a46cc0b78fcf104a36fa881c11d023613c427784eb1c8238ec71e911f2b2543763a190dc8feb046c71481d5073a02dc7178063010e047405a810b006200bc4638e3104420e043fa8283050e38d415086a702de38f46df8ce7017e37548c78275032638cc2d684bb06ea551286ece45023638a40ea839d016e38bc0318087023e047405a810b006200bc395862f118e38c411083810fea0a1c3538e3d19ce02fc8c781930b5a440c3b34ce7823a046c0188023005201c426e84f109ca13bc25a8e411c7e38ec28f911f25351fd604380b502161fd48de918f0f36064c27784eb0b5a38ec88e8e3c918f0e5414f40b7a55202da339c6730cf61caa3e2c4a306fa43722f6c6611c850aa6018802f26de19e435583272a3e5bb205bc02f04cd02d605a82bd005e099c05a80b71c8a0b44154416182a644546be40b7816a0af4017970c816b02bc15e810b006200740118029005e01c471782cf059a0b041638e451c6e38cc71880b52d6636fc05b837d29220e3c7148161053224343e38e2d0eba1bf472085e90ab612ec71e91ff19ce26e22f4c6631c85058671782cd1c6e0b3c72296bf1c5e0b1c71882cf1c8a1abc71e86a3059a38dc05b838f1c520df41608e3300e200a415e80b52d6636fc011938d1c560d7471f80bd0172042c01886130b5e26e43df87c50f0a211443484a30bd2001c1f5856d1c7651dc23190e6816f38bc1608e3300e200a415e80b52d6636fc1668e3700464e3471580dd06ba38fc1638e31059e391405e80af006200bc14f91290d5a0c0c1e283272a3e1d74b1086f31c82047cb768e27118e38ea05ace2f059e391427f8e3d0a0638ec1f585051c82008c1ae8e3f058e38c41608e33059a38dc05e80b9016e02d415e810b005e1bd414c829f055a0df41c78e2d1c5208742d789b90f7e1f143b78869007a17b46df861302c10d761678e4500e213e41ae56218eb21ab4395561b8ebe1c7c359561590ca17c2a4fc4ff28e31aac9cd53c583ba16141a58e36a6c3118c30784e301da21444348515097a16442d691690bd1479e25e85908bcf13ec8bf85e71b7d45a60ed81d11c4e48c471545e78c1e138c076957b0f021e2c431885123ce12f42c885ad0bcd457e02f84e301da45a27fbc7852af508be2b296351c8208bc3078e45045638c4165808909ca03b4019801f1fee116c7428463090638e46df805f25f24d842a9915f0b0e389c0ed9169a2d255ea97cc4e50a1238f4773941b0d4e0fa4b0d4ff79c8a38c406484fb089a38f435d86a713ee02046df49f78c1e11dc9018ce28acb00cc23095932dda117426e85011c7a391472085651c5e08ac71886a71c86120c23d8dbf1c724dec30783e92c36479a2b2c5011c8213747218463090611ec6df8e3926f6183c1f4803f23ce27dc4248273108238b424f8225064b1a9c71842318da2086c019801f0ca218cc118833b064a51c43a582630afe19fc71793c5059e097c6df918b0f02204471f80ed2af647fc71c8e2d0c8a11ec2b28432902311fc94d42318c661944368802f0056007c038949f02c6204471f856d08ae160c3a48451020e222c7208231220e457c33f82d709e238c47168e2f0e164f1471b85431b7e07743068ff725f1527e31986510da200cc017801f00e203b4b0a8e2702c6204422b874908a208c4883915f293e38c47168e2f278a36fcb1592f8ac2b1944243961501da086c0158071059e5884044808b1c6238f4169822509f638b4b598dbf04e6096cb15d18b0f0247fab10c2cf00c21394076821b00e246dc3d087e10fee219c12f833d1c6a38dc16b83d3078a0df436f86ff061a) (ReplayFast.packedGroup 6 0x46c71480b7093a38cc16b8e3705a638c41c082d51c5e088435280db016a042c01891bd0f7a0a1c0c986a30d4e16b425d8e3c893b1274717802f023a047c7218e35069a09ac33595a6893b02dc063801d093a09d4b328dbf1c762234721449d8bf21a9405b80db023638a40438031093a390427887c51b7e1fc471d88650ca2287e70b845a90cb1fc471d85f9018e287c7168e1724891fc62fc8655143e38b467996671c7d1f163528063023638a404380b50f4245cc3e28e3b084e1f3600291928f8b1a9408d8e29010e02d405b80db023e047401886ad0f83118cb6446ada4564094328803f22fd1276018849d09ca13bc71f8e3b0b065aa224ec24f00c617e435280b701b6046c7148087023e047405a80310f4220048b9849d1c6e1ab46df964d1c5647243808e431c7e469c2458e2d2222435a356c6a500c6046c7148087016a46dc05b80db00621ab471d846f2cc51ab62c1846108b21944231922a893b036c16e8e310442109c24e8e3a8d4b02dc06d80c7023638a408f811d016a00c40118029015a075c0e581d51c8238ac71b91012c9a4e341708e451b7e38cc7178275093a38ec251c46f278102de08d8e29023e047401886ad0f8238ec05b81d71c8212762c187f0816f00a401180710d5a03743e28e2b26ea128c72296dd1c661c0427286a501be127471b80b71c5e046c714808710ca45aa3e2c7c11c761f1471e84a31c8a02dc01887cd09e213948818ce71c8238fc317858310223fb23e6c11b1c52072c43287c51c7a128c72286a50052008c03886ad01ba037c05b8e2f00c6021c05a810b006200bc05f87a1231e219c6ea86e11c621a8c3e648658f8238ec3e28e3d0d5a046c7148087023a02d401886512b26116c721911f25b611fc2418e411c7238fc8af8dbe8f83128c72286a50052008c03886ad01ba037c05b8e2f023638a405a865509de1f023e2c4a31c8a1a94014802300e21ab406e80df016e38bc08d8e29016a13ac3e28e3b0caa1f064328e2b03961f02432c0df2c9a4dd43fdc46b278236fa3e2c6ad023e047401887c50fe311843a1872b0cbe390a3e2c4a31c8a13ac014802300e21ab406e80df016e38bc031811b1c52021c08e80b50ada447c72081d70b5e585405f47c1ac8a5632251c6a50052008c03886ad01ba037c24e8e37016e38bc031811b1c52021c08f811d016a042c018802f0eb21d743958e4103ae51c471e84e9273216bc05f87a10f461fec8c7886522e621144dc85f106fa15b4251829f1c6237548b6865106761bf41e286ff078e44bc17d8e3289471a8c31784a32dda0fac71d46a58052008c03886ad01ba037c24e8e37016e38bc031811b1c52021c08f811d016a00c472186a51c764444231847b08fe120c71c8e3f1b7e00fc13a8e33271a38ac0e590e722be1e04720886b0eba5a3a352c029004601c435680dd01be127471b80b71c5e018c08d8e29010e02d408580310d4a391432a966509de38ccb59938d020e36fc7158e3f039638d405f87a123ee4b2c8c788671c7a0df40c985ad0dc21a8c25d46a580521ab4721802300e2037424e8e370d4a38c408e811f0cc600c401787592c421cac14c86fd0c720c1c32082ba8d4b00c408d811d023e1ab4014802300e2037405b8e2f1c86198c88c80df093a38dc0318e29010e02d43ac872b0eba39040eb87a3108a1a94a388e3c8db30d2c71a46a587d616bc35246ad893a38dc05b8e2f00c6046c7148087023a02d426e8b070d5a38c43e286d91c76527cb328e331c6a0e6496546d98f8a02dc7178b070d5a38c411084dd0192127471b8063023638a404380b50216140427d85031c8238f472281d70b5e1a9c3d187c1108a0df48d786d91b7e09d471a92cb1c651f1605b8e2f160e1ab4718811b1c52047c3f88e3b0a0213ec2818e410b8e38f472281d70b5e1a9c3e28b088fe3437471f80b71c5e2c1c3568e3109ba018c08d8e29010e02d43f8949f9c8a141427f8e411c7a075c2d783eb0f462114352c6a509451fc611084dd023638a405a84270caa1f9c6ea883d03ae1fc472083eb273713f471e50dd960e1ab471884dd0192127471b80b71c5e046c71480b5005213d492b84f71c763914720865503ae3752583c49d1c6e02dc717811b1c52047c07687f51c7e391427a84f709e638ec72085c71c7a19542d790dd160e36fc07580e91c6638ac2b7887b02b23592583ce2901da38fc2798e3d09ee39042d784f51c8a593471580ef1c662c1c7388680960f38bc0768e3f09ea38ec32a8b06a1bb599471988c79c6a4c3c72146ad893a38dc3568e350fc70d2c2c246ad89ba032424e8e37016e38bc031811b1c52021c08e80b5017e1e848db87a3231e45cc43391b3108a1ab472287e309f613cc71d8e3f0caa1fc400a84272cca38cc46386a30db61bfcb498312918f00bcb3d82988fe31374235843e8fc7046c7148087016a137405b8e2f00c602fc8c787a3108a1ab472291b72366042c0178e3d0f8a0a7c1be89b91c82140471d865507d6591421f47c59c7a391426e8087016a018c3d18845236e46cc3d088670d4624543e285af1c82140427b8e3b1c7e19541f586db087e143424f47c589ba00c400e84a309420fac1f484bd1c7638e4218847b1c851ab626e810b005e140c28284ff1c76390471e85af13720fac3e2449d816e38bc031811b1c52)))) (q (q (ReplayFast.packedGroup 6 0x53c71d8e45055313bc1544311829e38ec154c0b71c4e021c0e9810b016a15cc8e2415d829e38ec72284ef016e389c0e9808700c202d40858031005e0cec3528e330bf2099cacd879b0f42036c71887bd10ce0e040c985ad0d6a12ec99b8e3c829f121c6df815d0ca2053c19d80b71c4e02d40188023005219d4717833d1c6e38d415480ad03b607340e98e411c5638a428083d50242048c9a1938d1c6238cc110827504b6462c3c087c100f10aa605b8e27029e19d47178e35067a38dc2438dbf05520574328833b00c202d4018801d004600a403887c30cd238cc44583d31c7e0f14076874329220c441398e431c5a197c332872b1c8a048c71480870f42219c37086a312190c4601880290046007405b8e27029e0cf471b80b502ba194415484871b7e1f0c19d80711c6a19a471983d3078a52444458e3f01da01846ea8e31268638a409280870aae45c491587a1043a118c4338e2d06221162334c0b71c4e121c6df82a902ba194405a810b006217e413a86690a0655e4889814d0ada1164231891f245519a605a85f90552057432884871b7e09d46ea8e31016e389c0a7833d1c6e1f0c19d8e451c8619a48b587fd010e0f1cb34466982ba19a432f8e45006200740118029005e1bfc3808e3f08fe20449f3829f240614ec26693168ffb17e48b582fb001a3b2c3fe47c385ae0b747198e310bf209d46ea4675ade20572243ce17016e00c400e823d0102032422c91170aae1632154c2a9090e38da154c2a91b7e02ec0ae8651029e0cec05b8e27006200bc19e8e2f0cf2566c13396cd1166436471f4487855236fc26e815d0062008c0148071090e03749b182e52d9a391486c91fa890f385c080823d1c7e138c72042a9855205740a780b71c4e390c33686651c5e391419e827509ca38dc71988c71c7d0aa615480b1017613740ae8651016e389c05a810b006201e423184590ada05348899579090d0aa626e814f016e389c33a8e3f09be13942718e3d1c8a39041548e2f0e2f0cf41cd46758062137408580bb016e389c3c087af029a15b4b5384588bd302dc7138023005201c433a415d8062057422d85e9259d19d695981071c6e489c19e8e2e8bd300c40ae845b08c602dc71380230052142407686751c821c5c6df85e9017607340ec81d31c5638dc714938d1c66390c23d8e392af61e2c42891ed0a2e12f44b48ee68f7f00fc07688ab0a2e38f425e89688bd300c40ae8461016e1c5c6df80ed0ada389c085814d0bd2444c27287871c8a55ec71c96391c851c5e018815d143d19d6076803102ba116c05b8e2703b6138c2f48e171b7d17a6018815d08b6118c230856d016e389c05a810b029a467c88980011329057605b8e27016a042c26e850109f613d47208e3d1c7e076c04580ed233e02dc7138501257d053e05b8e27016a042c0a784dd0a0213ec27a8e411c7a38fc0ed808b01da15c48e2414f803a057433a8e3f029e50346df414f8bd238cc2fc803102ba116c3288459016a053c88995b9090d17a633a8e3f0062057422d8459004600a403885e9020e472c91696cc8ceb00c40ae845b0ca2116405a80ed0cea390411e8dbf0e2e053c23b8e330f6e444c3df91730f0e38bc03a800504bd1c5e018815d08b202d40a787b7222645cc23b87870ffe1c5c717467581da00c40ae845b0ca211642ab856d016e389c05a810b03b6138c8e28087252a38a471781210ce5057633a91130f0e1f0c6df815d1c5e1efc71996a71c7e1ffe2fc957b1c721f167428e42855302dc01784e509c63914720936f05520c9cb2c95dd02491efe01780710bd20b543df415d8f8636fc33a91130f0e1edc8b98463016a1c5c0ae8e33016217a23e1c6750f722144231964d090211f47158e3f1c721854a0d8a091c6617a47bb968e82bb390c23f847b02ba38fa38bc27513a6001412c4675816e389c38b8e370f8a02ec0e681d30bd238ac7148e332c9a04840918dbf0f8638bc13a814f0cea4b3a0a7c0b71c4e042c2b6814e8ceb17a471980b500621184328867504ba39143f387011bad1f0e17087c28f8b02dc713810b02951c5e05b8e27021607640a545e9816e389c03080b5021600c43e282d505ae0b4c7178e371c62076404485e9236e03b471f96a708b2116c2b686510e2e1ed63da885e8f8b02dc71380b5021600c4011802900e20374b5980df020636fc71581cd0296466c889808700021e1c71480750242048c3e047c38052008c03880dd016e389c01781db039a074c7208e2b1c52083c090867304d11efe40b8e450cf209a2352c2d5005e5bca2f4d1a10fc2054c93a885e893b471408fc33b04d5046e3e1881b0fee1efc3f08221067a0a0c12c82ed24b502de05a810b0062046c08e811f1c52021c05b86a5093a391416c82e505be0b8c7198e371c6238bc2fc838100c617a43e28e3b0ffe39048568e3d137213a48c447c5816e127472282d91c660b8c71787c5023638a41728e3705be38c41c085f90d4a02d471a816f1b7e3f3c0b680791c561e041e4881507511f1613a963b1b7d17a624e8e45023e04742f4449d8d4a02dc08d8e29010e047c08e80b5093a38cc16a87c510ca58ec6df8e4310f6443c71d487b9c5e018c277879b01da03a471f887b1c5521963e280b7093a38cc16a8e2f00c6046c71486a5010e02d4881879b2c7638d4b208dbe8f8b) (q (ReplayFast.packedGroup 6 0x436c71c415381b617b424e8e2f032639040a78e3b016e389c08580ad01da17e471f8e330bd20b6416981531c8a38c43db865503dd1a962f6849d1c5e02dc71380b502160b9416f8e371c62076419e923c8ceb17b424e8e2f0326390408d8e29016e389c05a810b0b8638f404586750d4a39141728e3703b2487a352c675023638a40c98e410b8638f42d685ed093a38bc0a78e3b016e389c05a86552da248bc71b86a705ba38c233ac0db0bda064c72080b71c4e042c05680ed0bf238fc71985e905b20b4c0a98e451c621ec442086748bdb053c71d80b72ddd12760a78e3b016e389c2b9849d016e389c2f682d51c6617e41708e3703b2596a33ac11b1c52053c71d85ad0b8646b471e449d816e389c0a78e3b0ae617b416a8e330bf202dc71382e11c6e076416d8e31011202d4085802f093919a60ec839a8bdb046c7148123006200740118029005e099c13485ed2a51109e27e90fa8623008c014807101be03b406e84f71c7d064e01781931c5e0c4417096f3032638bc18882e1016e389c0ed814f1c7615e408d8e290246048405a810b005e27c43dc883d084e4714044808b001e38c471e8445071e19449e8826f0d620d6c3954427805e19a2188c1931c5e00bc71b8311084e17e471982d50cd319a42f8c65104d1109e71b8427029e38ec08580b71c4e0c444f887b9107a46840c98e2f03b615e408d8e290242018405a802f238a54840078e31088a0b6c328826f0e8e0d8a213c14f1c76042c05b8e27062227c43dc883d2342064c71781db0af2018405a8427238a5484b7e4427823638a409185f91c660b54adb86510cd10c460c98e2f0d4a38cc2fc833b016e389c0ed814f1c7615e4017826b2cb6099a0c9c3111c66053c71d84271c8a19542f880b71c4e076c2bc811b1c5202d40388193011202ac94a8e312da20cec71b8e3507a60e3c1e24193862238cc0a78e3b084e391432a81930be3053c71d80b71c4e042c16982d71c6238dc19e87b513e1064e05b8e27032603b43348e3f067a231c71b4427862238cc05b8e2703b6053c71d8579016a042c16c87f5233e0aa608d8e29006200bc044808b1c620aa471e4311816e389c0ed814f1c7615e405a810b0bf20c446df964d1c5617c4722919f005e02240458e311c7a109c35795c68be317e405b8e2703b6053c71d8579016a1954b32815c884f046c714814f1c7602dc713810b06fa0e3c71b833d13e2470c5f243118bf202dc71381db029e38ec2bc811b1c5202d4018802f04ea057432a8e45032602240458e311c7a0b7c154c4ff0d5e0a7c0ce84ba832702dc71380b503b6053c71d85790216467a0aed32d2b16111208dc11b055239140ae8e2f016e389c0e98087029e38ec05a810b004600a403882d90fea064c06e81071c7e1384a2f919b0e2e39020c9c2a91c8a02dc71381d3010e053c71d8061016a137427f850509f21e8c71e8e411c7e20f40c9411b8552391405b8e2703a6021c0a78e3b00c202d471985f906221e8c41e811b09fe141427c8e3d1c8238fc0c9c3eb0af211ac21e411b9c6617e405b8e2703a602d4043806106221e8c434879b237a057471781931c6a0cf471b833b02360aa4722875d1c82109c718815d1c5e08840a78e3b016e389c2bc81d3016a00c403885f10bde16b42d78e3d097612cc351828706fa0f141ea8e2b0c26133471f4427829e38ec05b8e2705523914719819302ba38bc19e8e370eba39042bc85f903a602d4043806106221e8c43480310be216b42d78e3d0d5e12ea188c0b71c4e05747178193067a38dc1548e45029e38ec27696be832738cc08d815d1c5e053c71d80b71c4e008c0148071032638dc18884dd09c2597406e93751b7e221c71543119c66064c71b85f90552391405b8e2703a6021c0a78e3b016a042cb6191c48327046c2fc815d1c5e0c440a78e3b016e389c011802900e2137427080dd1c7e04049ba8dbf25ae38aa08dc5f9055239140ae8e2f016e389c0e9814f1c7602d4085803101b60b9416f8e371c620cf41c0811b0622064c27385ad1c7a1bdc25d42a982ba38bc05b8e2703a6021c0a78e3b016a195427784270cea38cc2fc87f1055236fc19e87c31c6d19d6213814f1c7605747178655016e389c1698e310ae6267a213c14f1c7605747178655016e389c0858023005201c433a842701be03b42fc866901ba38fc719833d09ee13cc71b8e351c8238f41e99279113d109e0a78e3b09de057471780b71c4e074c0438061016a1e848b987bd1c6659943f884270f9a36fa3dec0b71c4e057471782a91c6a0cf471b814f1c7613bc0e980b5010e01843d1883d0f42219c3cd87bd0cea1954085803100e20f4c1e2837d0dbe1b840c986ff0d4616b483e8dbf06264fac0648e3f09761f0690b8e3c8553053c1548e3a8ceb053c71d84ef02ba38bc32a80b71c4e074c04380b502160cec8cd8669829e38ec05b8e270216008c014807101be03b406e8e3f09ee13cc720931f1c790576017815d0cd217e43ba8e328cd30574334802f023e0c42334c14f1c7602dc7138023005200bc03884dd09de13b42708e451c8238fc1718939241609bc06e8101075636fa0aec02f02ba0b84243d67304cd057605b81852aae00bc721815d01da17e471f8e3322c60b547389201064e0d8c6df83d901d238aa0aec6511c6e390c330866702ba) (ReplayFast.packedGroup 6 0x1fbc3fa8e370622389c1a6816d04de073c71543118f021fbc3fa8e37018e4e9c716878910021ebc06481d904de0cec1a7834502a215b42b9967e84df037c063831104de42fcb5e8e3126ea4a1c71547f5818e4e9c71680df00e20d2413790bf0436490471847f1807a037c87380771c5609dc0818e328f8709d42fc878500f11ef61f685f90a36390c38096391c891ed671c803f08ee142413a806f23da22ac71e879b092e1cfa3cdc78b10a21e043d7847704ea0b042fc80b509f61cfcac992db0ada38e49b08e410b06389c38b8e3723da1e6c0a693591c1625a23cdc0bb03a61efc71447179c4e0764911415389de0b142fc846f02a638c404486e11c5e59949e046e188de46449868e37069a389c2b981d92c2d054e16285f902a64ed4b328e2e8ceb11bc23a8e3b1c7213d496d466989e64c5a0f2c1e51c5d17a6314864c83f700f416285f9278201dc717878100d61fbc0fd43ab9c62073ca9041fb80e20b149a793c11c62371c717415388de4f0448740b78cd2390c3328e3b0ca2054c0808dbf03f638cc27c8e350bd20eac7178275058238ac2fc867500f246643c480b710020bec72083c9073519a60a981011b7e07ec7198e4309f21c1471a85e9075638bc13a8e2b0bf219d403c8789100219a423f84851c7638e43cd8e370eba390405b81d10c223742334c3790d3d0eae063866704da0d341d58e2682a713e4721807102a619a2352d38f1c51054e7218e3503f638cc35286e11b7e0b0403185e91c5617e438284f900e219d403c87870f121f5c4008153090a38e401f87170f3638dc99a80dd0f6a023c0e58e288f6b13e403880dd2bde046c8c942fb85ee1b2417d479ba3ea1b248e4471785ca0b7c71b8e31054e47d20a9c5f909f201c42a188dd2a1e183406e82e51c6e073c0a946e1a1ee122c875802102de38e475a8e270c0238ec2c584670ae62b4a352c4f900e217b47178275271236fa2f4c4f900e259340828dbf0bd209d4334ce2f0bdb0b8c33389648bd304142fc870509f217b43528e310f021fbc3348e2f05c617a2352d64d1b7e13e403c867588ea11bc71c8e3b0cca4b6a334c071231646ec8b6865102da389c19e8e3705ca0f5437e86a324f517b6b268dbf020a1c1427c807101220b7cae6924b00da026c7138e3b0ae601e491d8d7d1c7a2734357865129065c222f4c07100d6199c6e393a70dfa38c471686a3269d12761f6963883f7390c38284f9020e127424386671c5e39c46df865108c6121471c803f1c6a47bc9878e2b1c6e03a487382cd0f0207ec8c5905d1c59127616c81071c861c1427c807112ca38bc71a91ef261e38ac71b830f039e0b342438463091612146df8e3901d200fc03a81fb1c5a0ae4139922d00d2488a243c53f0ba6150a192d6871c550c4602f90bf1bba38c47168089059200f48c941ef85aa121a015c7ef0da201c417083111c621a9c0f78e3b0cda2764716934f1c6609a4015822f111638fa188c7af0da21264acd93b506760d6498b96711c4d0aa615d934083df0b8441f87ef09d61a9c0f7934f1c5a0aa49d341ef89d620a435391ad0b5a20fc71981ef0553194437041ef8d4e0b843d787ef016a01c49db826904360a1c1be91612d6238a20c9c3eb09d620cc21f86551c5e19446be856d00ca20a43f7808b016a01c40c98e31235a1a9c2d681ef1c660b54134821b050e0df41c081ffa2c238a20f7c7ef00e217e49a7886b2d4238b40ec81dd03aa38ac9d38e271c8238a406d93f30416182a0c9c3eb09d620cc4f6843e82bb07449cc4153879207fa05bc4ed1c7611fc50640b19c5636fc05880b71c661c240368e3b09ce38f406184dd0c2e13342a040b1823601c405882d92415046e05a802b003600b40498e3d1c86139c71d866508fe279205bc06b023638ba058ce2b1b7e38cc05b84dd00e2037408d8e2f0eba0eac058414f868a38d2058ce37079236fc05b80b1017a4ef47218e2d0cce47f485f969882374b5c1cd40b785c60b9471792d71c6d02d6018814f1c76046c7148121024602d426e84ef09da139c7228e411c7a170cac484ba816b046c71480b71c4e02d40858023005201c40c98e410bda054c0ae8e450552141406e81ef1c7e4dd49268e2b1c0638ca0f7c31103de38aa188c14f1c7611ac0ae8e4503263904192964d1b7e02dc71380b500c217b40a98311055219a4944432582ba391424e8e2f03263904011802903de38acb2695711b7e09d471941ef82a6057472282a90326390418885ed016e389c05a810b039a467a0aec1931c82054c18885ed023638a40a78e3b016e389c05a810b004600a403881ef1c66493471f815d1c56073442b8dbf2d6613f471e808b233d05760ae815303263904011811b1c5207bc719924d1c7e17b405b8e27093a38bc18880b5029e38ec32a96d11c6e00a4b26938707ae040c2358dbf09fa5514189939f04e638f437f883b1c5a219c15683250db505760a981931c82008c08d8e2903de38cc9268e3f029e38ec24e8e2f0caa0c442f680b71c4e02d40ae81cd1c5659343fd41ef829e38ec24e8e2f0caa064c7208153062217b405b8e27016a008c014966502ba0734715964d264236fcb308e3e82a717b424e8e2f029e38ec05b8e27016a19d40a986a51c8a1954b688e3705ae0b747198e312cca5b3c8dd8e3f0fce20f49d091d11c7a))) (q (ReplayFast.packedGroup 6 0x1f0471f461386220c1402d84dd01b6390cb0c86671c8a184c71f86690d1a195ca29468dab36216c15c4657823e36fc07480b500e2098c75f8e39090a134c29d89730ba250ec21686452ad5184e08f8dbf258239045ff8e310692566a188c05b01b6390c963830f1c8a047c6df870b1c7e11b407686ff2a8a137402f86571c5e184c7168e3507b20f4c7158e370622073cacd8e312b761e14a904657823e36fc23684dd059e38d41ec83d31c5638dc0e791f71c7a13f472091a9248e213a309d3af10b61a24ac8447ba6e23904353939a875311b4b4143258a1211cc77388ab07d25a0c36987811052127a05fc6131c6d016e32b8e2f1c86016c17e8e450caa38ec05f83251c7e1c2c27a8486864b390c02d82fd1c8a195c71786551c76194405f873f1c7a13ac036811f1b7e01c4076832505a648b418583130a020ab437f8e411c5a09cc01e84770c1e4b4cb41432581da390c02d82fd1c8a195c71786551c76194405f873f1c7a047c6df8e310d4e0c0471c83ed08ba54b472086b713ed0c06353850909d600fc2398ee707d220bcb0e863b0d3502fe23186571c5e390c02d82fd1c8a0b3c23f847b1c7e38e419280be85fb1c1ca8240bf80e201b49168e31023e36fc01f8e3f01da195c71784e5017e024c06e82d721d201d205fce3f09ca03b408f8dbf1c7a3b9c1f486a7093e3fdc421405b8cae38bc3288e43023e36fc038805b0dfe1c1c3858301060a391471f82cf0caa38ec03680bf08c611ec71c803f064a48b406e8e3105fa024c97c83d7107d0c9628084fb1c8238f40458564817f03b40388817078e047c6df805f0d521cfc2808e3d1c82022cb498e3703ba02fc3d18819103a0ea436e936506fa1a8caa58e3080b7195c71786511c86047c6df805b258e0c3c72280db057a0b5c16986551c764b6c71c803f05fa450c34f42fd9c86047c6df846308fe38fc07684e521d208ee873832480b7195c71786511c86047c6df805f00e20bf436b8e3f01da1e6411d8e3b00da11ec71c803f00b638c404482c704421594720850101ba023c01680931c52118471e858309be0fa43468e268acb11ec71c811f1b7e45a48af405b9c8611ec036811f016a01c4156922d00b6111c2268565221108ee3cc86571c5e0bf436b8e3f0ca2494c11d87db2b9108ee71f843908c60a84721811f1b7e18ec11d8e2d0c8a123a3ccc6571c5e0bf436b8e3f0ca2390c34f87991c76494c3edd693279908ee139821d007a5a0c11d87db0f111e6672186510d3e01c43548501295a140c72246a980da1aa406e46d78ca2390c03880b71c8a195471d84f5111611fc354c02d08b5195e328807105aa259432b96192a89195e9d7923f276d184e1eb8e2a823f047c7214601a79e389a28ec2a305f11466040934d2c490aae16291b6845f5b9471e41e58ff6067a08fc11f1c7e58ec713822f1c8a079471d84830cca3ad439f80330a3a38f4abe8e411bd238ba0f2c1e51c6656b408f8e3f01da5934715963b1c4e08f627081cd08d615cc11e800f2c2d08be0f28e332b5a047c71f80ed2c9a38acb1d8e27039a01842728701045e38ecb1385732a7108f623586a8845f047c71f84e50da2079471995ad01da5934715963b1c4e07342418e35045e38bc11e80890116021c7188e3d1c52441439f856d0ca25b4471b88b112a908f62418601023e38fc07684e52c76389c03081e51c6656b4b268e2b039a1e8c43486d11c6a08bc71784830e02184c28c84bd047a38f488292eb0b2108f60f28e33023e38fcb1d8e272c9a1e64715422f8906047c71f866d2d6e4d349ca822f07f2117ca5a826a83cb593471596b5047a0794722423d823e38fcb268e2b00e23ddc4328e3b0dae38f20f2d2fd1c7203fcb268e2b2d6a047c71f865701020aac010861508e2079471d823d2d6e187c43d41e5823e38fc238856d09ca03b4b268e2b2c76389c0e684390dae0f9c6ed81e50b15195e97e8e39023e38fcb268e2b090638eca9986d71c82195c71e42aba5fa38e4b1d8e27055615cc2b88e3b0c0308f472042ab823e38fc238964d1c56185427280ed2c76389c0e68cd30c3e08f471d86d707ce376c0f2ce3d09fa0aaa08fd64d1c56019c05b848b023e38cc738870b2d6a554434f411f823e02dc722963b09160404040802125365adc0f2411fab5a17e405b8e45091658ec713964d1c56180472084f1039a38ec87b8579003e01349278e3923a20f9c71784450ca2047cb7f487b95aa3804717486589fe0b64b59483f8c2a38aa418c19f1c511aa60e685731bb515de270846524d515d671d8e2f0582019407684dd19e6391427f85051c7a390404583eb08d615d48db91b30ade10f22bac1d11c5659342b78dbf1afa20f43c5807886ff0ba472284ff1c7a1414720846b07d6022c10d806501da137405a8071049e088c1158e2d1c620afc151963d0f4246dc41887f723664d3c21e843f0d525a5c2bb85750af2220c713837f2d891ffe3ff85031c862046117822c8fff1fd403889648ffb01c428087fd05aa1fd44b247fd8a0238cc3fe84610ada160cb1a8e270ffe1e043d7826b04d20cec170815103b238da3fec47701da00cc1f283ed07ea38e471e84df276a54347188e450e0258723fdc37d17c91fd69db81071c7e0d2671a831186760d341a48e272b7e38da137c0c7274e38b43c488010f02) (q (ReplayFast.packedGroup 6 0x371c06e8e31016e3914353837f08c607ec71693a713b623c21bfc11f1b7e11bc46e402b823e36fc23784e7011602fc71f805b0bf2047c6df8e43016e3914162802b0ee24094328803d274e38b2015c11f1b7e077471b802b05fb1e0403c414f87b238d205fce4300b6047c6df80bf1c7613840a786510cce3914162870104760be413b8e2d10ea1b7a17cc5f9023e36fc1d48037000e00fc01e88811c7238b441d86450446200412682a105f108ee38084e1023e36fc23685f90f021e2c41988510bc5053e05f8e3b00b60ba408f8dbf00e24e9c716803d04ee0ea43c488012d3609a41bf896481db0afc28e40bf8cda204433680710a06259202dc11f1b7e38cc72180bf029e38fc02d8e2f05aa19b43ff405b829e38fc71980bf00da01c41d5805b09ca137c7228e3d05b2024c06e405b9c6a38cc721805b1c8a0dd417e405b9c66016c11d8e31058e053c71f80ed023e36fc02f847b011246dc3f0885f06761e8c43483ab017e01b405a80710bda38f404980dd05ae38dc19e8e2702c615b42c18657a72239022f6ce3300b608ec71882c7029e38fc076811f1b7e017c23d80890f46207499b447b875608ec71882211c6a38cc05f806d00b6390c03880bb1d620b5c1e980dd05fa0c4c18580931c8a1bfc1508e3d0d4e4dc21d5c23b1c620884163811f1b7e38d40a78e3f01da38cc05f805b00be036c26e850109f6140c7208e3d1c8a0eac1ecd3c503b6389a1d5c6a701121e8c3d0881d0fee1b6c95b86ff05420c3a11dc11f1b7e08ec71a82731c5a053c71f80ed1c6602fc0368e4300be01c4916835d045e3fac28084fb0a061bfc1ec83d31c72390471e8e451c5638dc239808b059e073c904423b829e38fc0768e33017e01b402d80711c6a0eac916823b09ba140427d85031c5a390471e8e45043a022c50382cf22e617b48b843ab9c6a053c71f80ed1c6602fc036805b1c86047c6df805f00e238c404482c723761f848b9847b0756037426e85010f4239042f6d3c5133a389a1d5ce31012623b41d58e3c88f738c404480ed023e36fc02f82d905ae391471b8eb123e50eae32f86650d76391435388f08477053c71f8e33017e01b4721811f1b7e01c4916835d1fd613ec37f8e391c7a00fc23988aa829f38cc721870b017e13d423f8486817f016c7218e3b029e02fc05b870b1c8a0eac24384851c720f9c08f8dbf090a38e401f846309de10fc41e878b04750eae72180bf0e160eacacb8e2e8757390c05f870b029e38ec08f8dbf08f638f43098e3908d238ec721814f017e1c2c23d8e3d0c2638e41f380b71c8a13bc02d811f1b7e017c21f91b3118e17b41898e371c560b4c07483aa8c271214265853e8bdb38ec05f80b71c8a13bc721870b029e016c4638e351c6e18742a1848502da38e4713857307ce0cf40ec8dd288f738ec05f80b71c8a13bc721870b00b60fac188843f106a46f4189830d05a60a847188221256d0c4608f8794817f053c71d805b1c86047c6df80711c7e03b423684e1062238f490b91b3109611ec7188091245a489c71780bf0cae1bfc38385171c8a4dec16786691fd609cc71640bf80d2389c08f8dbf017e47dc166869a817f07340ec80be88f738ec02d811f1b7e38fc1888e3d242e20ec8b980ed08f617b471782c710be184c8fb833b2c9e389a2f6c47b04fe38ec02d811f1b7e38fc1888e3d242e20d4420814f1c8601c403589ad05aa242c2f692270d764cec722808f05961a9c8d68e2923ee06344ac447b84fe0c4471e8e3b023e36fc71f846d029e390c038847b1c5e26b416a89650bda489c35d83130d1e56f4722447b80b6047c6df9217106a46f47218221058e47dc17e8e351c8a3ac495b82d723e10c4671d8e3f09c2047c6df846d01da053c02d8e4300be02d40388093244e38bc188847b0cae38c418982fd1c6a0b5c7228e371d6254848d987e1088622842b6833b067a5a4232bc0711bb248b223dc14f00e2024c9138e2f1c761384076805b023e36fc02f847b1c8a0b6406e802500d2389c3098e310d5e0a7c1d890e51c6d184e270811f1b7e03b402f8e3507a638dc758833d0a0b54843f0885e88f7138408f8dbf08da03b402d805f059e19a41398e2d1c6a0f641e98e2b1c6e073c1ae8e3121d254848d9882486bb0b4cb7a4311829e01c404992271c5e38fc71d805b1c86047c6df87071c8a0b3c33482731c5a38d41888305225e0f4c012801900d238dc1268e27067a50fc1b589348623390c3838e451c7e047c6df82cf0cd209cc716822f1c622ffc72084e101da016c4fd8ebf1c7108be1698e46829f38ec02d8e43023e36fc06d84dd062208bc17e92010626391471f86ff06ba38bc4d696190d1a19ac347868908f638f427e8e4117fe38c4b3e814f0e5511ee08f8dbf08da03b403892172366212c28d95810a2e183471c84bd085a176410c96271c550d7615084dd023e36fc167866904e638b41568e3117fe088423d422f8622137402d811f1b7e184c71796871c5603a41ae8e3f045e391428284ff0cae390471e91b301164e5c34dd6931c6d08be08f8dbf059e19a41398e2d1c6a0ab41e98e311d622ffc8fb822e86bb047c6df96871c5603a426e80db01aa033c02f80b500e202dc90584f306ba39147208e3d03a2022c8db91b32742501cb4b4669823e36fc076965e8caf047c6df80b709fe) (ReplayFast.packedGroup 6 0x2dc71f811b00ee38ec02d802b1c5e0b0408f8dbf04ea17e402f80891baa4ea48db865110ce1e140c68e3907da075c39f89dd1c7a391435387010db9075e08f8dbf00b600ac71784630f85063601f84732d0502de05b80771c76047c6df805b005638bc13a85f9031a19448708e39007e075c919884283af07ec03b8e3b09ea0634328845b07ca3d8c0eb8e3d1c8a01c403682a304764d8c71886a70236127c25e9293050e39040e8861d1c550a1e2c1861b226907fe0e68e2a831b075c71e8e4500ee38ec27a807100da07ec151823b26c638c4353802b1c5e088408d805b0582047c6df8275016a46ec3ef87e7237a210440e82870db60df437f853f097a12842d6818d03fd0a8e0eb8e3d0116098402d802b1c5e0b042fc81d71c7a022c08f8dbf023601dc71d84f504ea1ab472186510ce9098608d805b005638bc160811f1b7e09d42fc805f0f9a45c211dce3703b207740e78e271c8238ac94f880921e507ee03b82a283af01dc71d81fb005601c403b8e3b00da469402d82e903ae0b9c71b84f5023638bc160811f1b7e09d42fc80b50ca208ec231845108fe247c38b81630d5a1d2cb2b8a23223908ee01580771c76016c0eb8e3707ea13d408d8e2f058217e488291170ada5b4471385830ecd075e03b8e3b09ea01b408f8dbf00b600ac717827500e24d8c7188e4308fe1cfc32883d9237638e48c5803f0f0211d44e9411b80ee38ec0eb8e3f023608ec72284eb1c7a07eeb53873e83af07ec720805b005638bc16085f9023e36fc13a81d70e2e38dc03b8e3b00da139426f8e451c7a024c880423b80e201dc71d806d023639142758e3d09ba016c0158e2f058217e408f8dbf04ea075c38b8e3726c65b34b539104823707ec720805b005638bc16085f9023e36fc13a81d70e2e38dc03b8e3b00da046c88041fb80b600ac71782c10bf2047c6df827503ae1c5c71b80771c7601b403884e309e213a471f8e451c7a0b948d241d780ee38ec05a807106aa058c2c18e4109c613c40a98e3e817f19540a9407780ee38fc05f8153816e391205fc11f1b7e016c0158e2f058209d42fc84a280ef10e402d802b1c5e0b0408f8dbf04ea17e403896610aea11b42708e4500ee38c404882df01ba01a47138153114602fa0a9c1d903f638da03bc02b1c5e047c6df805b04ea598472284390aea01dc71b82e502a607ec71392d9011e38a40eb96be83f7076cb5f41938b7606820a9c02b1c5e0224270811f1b7e11b402d82c104ea17e405fc05f017d01de0158e2f04420224270811f1b7e11b402d82c104ea17e402f8077017f21ac17e4077823e36fc236805b005638bc16082750bf25a8c0ec8e2700b617e419d964e8057016c2fc811f1b7e00ac15e82e305b60b847228e311c6e01dc71f84e50e0202fc71d846d04c238b443a81530ca21b7a0a9c11f1b7e016c2fc802b057a0b8c72282db1c620b8471b80771c7e02fc71d846d04c238b427280890dc238d205fc0bf00ee38fc01582db1c620b8c72280db00b617e408f8dbf1c863a143368e390e7e0c0471e40bf80560b8c722805b00ee38fc16d8e3101120b8471b82bd0bf2047c6df846304c238b405f81531c7607ec721415383261944986811f1b7e054c8aa41939c861c0411d82f8817f047c6df805b0bf200ac15e82e31c8a0b6c71882e11c6e118c1308e2d044601dc71f8089019a01ac05a8e431c6a07ec71d8193075219ac05f41fb823e36fc33685650ffa39020c9c11f00ee10e4247407780560b8471b82db1c620b8c72282bd00b617e408f8dbf03f6118c1308e2d00ee390c71a847f090a38ec71c91b102a501de23182db1c6202241708e3705c6391415e85f9023e36fc721847f090a38ec71c84ef07ce00fc03b90250f0207740ea81cf1066064c7208e291c5610f471e861b0ada109a151d6a71c750986044805f007a09dc151821f00ee1e043c487ef10024d3c8ee80ed05ee0e8436a886a83f7390c01582db1c620b8c722805b03f638ec336923525d21cfc1fc8e3d0d761a9c130930d296a4e5471a42619c620ba408f8dbf1c5a0acc13b83aa83f700ac16d8e3101120b8471b82e31c8a0af402d85f9023e36fc02f84ef06fe07ec71e948307de132c86d86a313d610c4b2b80590f4238b43fb934e83f700ac16d8e3105c63914353837f04c2036c066805b023e36fc1d4847b1c5a0c440fd447b8c8a4c34a59869c875301ac08f8dbf016a09dc7168e3504464c341a780be86ff047c6df8e3908d2098401582db1c62016c174837f261a5b1c716437f823e36fc71c8469007e098401582e31c8a13bc16d8e3101120b8471b82bd00b60dfc13b8e2d02a638d21bfc5f9023e36fc956902484c300ac1718e4509de0b6c06d80cd00d6016c2fc811f1b7e1944335866104c20ea471e83d91c7200fc1f3846906fe4c8a1ecc6131ebe520a1d4ce451c620ba408f8dbf09321a9c35d837f15b211a471c83a91c5a0acc1d5c2a315350ea605a80bf1c690dfe08f8dbf016a09dc7168e35017e46c471c40bf865a4d52015c06b00b617e408f8dbf00be01c405f8e3f234a38f4045837f1c7600ac27383eb04ee02dc7168e351c8a4e9c8c893bd069a0b143288e371c4e07648db91b308de10fa1bfc0bf1c7e01ac03884f501ba00b4721866d08fe4ba2015c0bf1c7e01ac02d811f1b7e01c40158e4109ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc383878b1c8a214440b901a829f02fc71780b7067600dc40a802b002a040c715814f06fa1b6471b81cf059a0eb20a7c0bf1c5e00dc8c580b7067645b47188863005600540818e2b020e38fc03b856d01be047c6df93811c5a08749708ff122f602e41678e371c8a1d743e98e40829302fc71780b7067600dc40a802b002a040c715837d075e38dc0e783a6817f4aa405bc01500ee00ac08f8dbf017e38bc3fa8749016d02fe0158015020638ac03b80bf1c76160c72081d1020e38fc2718615023e36fc23b90a7006e037c02f814902ba114456a8bbb130a053a0aecb1117de0e1c0a7c25110d505260158015020638ac0838e3f00ee02fc71d86150b06429c72080370ada037c08f8dbf00be19442f38e3d02ba094c12b8aa6817f00dc419802b002a040c0838e3f00ee15b406f811f1b7e11b4270939f1afa110c7228e3d0ca2390cae88e31058e20dc2c28182816f00dc419802b002a041c71f80770ada031c08f8dbf0fea216c3288e2d0f26458c2bf821b1c7645ec9b9403780ee00ac08f8dbf002a00dc71787f50e921e040838e3f01be030c06080b508ee1fc4abd8e2d1c72216c111835726a900de42a8781005600540818e2b020e38fc03b856d01be047c6df80b704e6390c7168e3508ee1854873957b0b5200dc71c855f1fd61914718925f058e38ec27088370fc63ac205bc02b002a041c71f805b81be047c9458dbe802b01dc08f8dbf1c6602dc7178275002a38ec2bf85870b06390402d8781108e390c05f8e3f09c611dc307818d0f7a38e205fc02b01be030c060811f1b7e02d403c95a300e619d4716803708aa454a02dc11f1b7e02fc23b805b1c7d02fe03b80151c76160c720811f1b7e38cc05b8e2f04ea00ac06f87c31096016c71f84e30c1e145428d87bd26f61c0471c8e431c7a39140c686650f35016e4318077002a38ec2c18e411c6602dc71782c1023e36fc2b6802b01be017c0828e2b03a218440ae8e3d0bde17ac27896a70b5a391439f86f32239005671980b71c5e0b0408f8dbf04ea01dc2b681490f0220cc8c5831100b602fc12d80150881016e08f805b0055052608f8dbf1c6602dc71782750056037c2378078816f01dc01580c702be02dc71d857f0b0e1e4a05bc07702be38cc01580df018e047c6df80b70f02568cb4040b780ee057c719856d0056037c063811f1b7e20cc71a8fcf277a38b413b95a304de194422184ef27fa391203bc0b500e2058cb4e80b71c6601dc71d80b500e2058c1aa833b0056037c08f8dbf00be093c13a82c10292195405f8e451c7e0424236820702da01e43e1878123165aac12c800d0eba1d1c8db8e37277607544184149816e38cc160811f1b7e09d403b8e3b016a01c40b183550056037cb22876a816f02d40388163016e1b6471b40b78056040c71581071c7e01dc71d80b500e2058c1aa833b01be047c6df805f039e02dc71782cd25c238b40a486510caa39147218707029e38e4b52957b1c7a1e144e6935c829f191486395c8829300ac06f811f1b7e0b349708e2d020638ac0e7805f1d7e38e47218feb0a0a38c205bc0b500e24aa40b14077816a01c40b18355067600ac06f80c9023e36fc03b8e3f26ea041c71581831c660d341a58351068e38bc71b91e504ea0b040e78651233901de05a807102c600ac064811f016e391403b8e330206060c1a883472ca2479208dc59d0b4631fa05bc0b700ee38ca05bc11f1b7e11dc05a807102c600ac06f80c9018603040818e2b030618541a88347240e47949788781046200d401b807480ef047c284802b05d2016e91881088057016c2fc80771c76075c0158501029e3902015c0771c76047c6df805b005638bc13a81d70236389c0ec8e3700e2074c714808f00da076c72091011c8a02dc71f93631c6207340ee81fb0f021e248c5880122da46ec9a581491c6a1944ac9927f10c238f426d937b06f2344a08dc1dd016e38fc08d80771c7601b402d802b1c5e0b0408f8dbf04ea02d40388163067607ec3c0918b22da096412e8e31000a1944048959324fe037471e8e3905be0c9472241fb83ba02dc71f80771c76047c6df805b005638bc13a85f9031a01e471c846307da11620eec0b71c7e01dc71d806d023e36fc02d802b1c5e09d42fc807103ba38dc9b18e3103f619448dd918b04771e0494541fb83ba38dc0eb80b71c7e01dc71d811f1b7e016c0158e2f04ea17e40fd8e2703b6390423b80791c864b6c3da41fb8ada02dc71f811b00ee38ec0158e2f00b617e408f8dbf0b06390423b860f0bce1f0c71e884b0a2a1ef49bd41dd83ae01dc71d81d903ba18020ebc0b71c7e046c03b8e3b00da016c0158e2f0582047c6df82750bf201c40fd8e3103ae38e401f8473031a409448f878101160034328918b10c638f4ac9825909f64d8c71b833d1c6a389c0b696b883af07ec7188091016e38fc08d80771c7601b402d802b1c5e0b0408f8dbf04ea17e402f807107da075c8db808b1c7a13ec9b180dd1c6e0b7c11d865110ee247c2319104847701dc71d808b1c7a13ec87741d783f638c404880b71c7e01dc71d806d00b601c40eb823b08b64d8c06e84591c6e0b7c43b423b83ae01dc71d84fb1c7a022c11d845d0ca2098211dc56d00b600ac71782c10bf2047c6df805f023601dc71d84fb1c7a022c3d18869016e38fc280865683f7) (ReplayFast.packedGroup 6 0x118471c856d2d8255ea058c0151c4e00ac08f8dbf1c7e4dd40838e2b110e38ca03cc33b006e38ec05d80151c4e00ac06f811f1b7e0014716805b1c7e041c71995a30f021ebc0a8856d246a390a02dc0371c76047c6df84e309ca390472286790ff900de00a8e270056047c27084ef09da38fc9ba800d9c8a02c47204005844600ac06382691c86276433382ef1c75000600680011c5e0014003d673002a389c01580df018e047c6df826d22ca38b413b8e331c86041c081866d1c7e38ac71d96ef10ad001600a8e27000e07fc003805b0f1220043c08833002a389c0ed8e4103a638a400680011c5e001401b8e3300564dd403c835306b602cc71d80b71c5a03b4718822b055103b601580df23da03b205bc02b26ea031c06180c1016a088c0a48e390be215da059c02b26ea005471381db1c82074c714811f1b7e1ff4107867280f300ac003805b0f021fbc00a8e2703a638a400680011c5e001401b8e3301be031c08f8dbf016a01c403c8e3100ee450203cd38f041a4d0a03bc21f2481001e00680011c5e001400a8e270056037c08f8dbf00be464c001803d233638b419d814e800b02d403880890116021c7188e3d1c520e3c2de91608003003400a8e270056037c063811f1b7e02d40388007000a38b410e80010f021e1c3f7918b0fae096419d8e3500ee38cc9208e3100f20f1c1ea8e2b039a58c48ca81a9010e1a9203cc11f1b7e01c40028e2d043a00ac06f80c7001a001c00087812316096419d87ef00ee38cc9208e3104b6005471380b326863d6c0e98e28800b001c01580df00ee38cc03c83c700021e2440082fa8003001c01580df023e36fc039805b0002001203cc0771c66001c00680151c4e00ac08f8dbf016600140ed81cd1c8238ac9ba805b0f021e2c8c5885100f238ecb30964280f300ac00a8e27039a38ac9ba81db1c82074c7148007001a032406180c1023e36fc05a820f00f202dc71c91ed0f7d02de02c83ed006a086c883825b0b02194493f40798056005471381cd1c564dd408f84771b7d016e01580151c4e0734715805b26e9001603b8e33000e0054713802b01be032408f8dbf00be21ac8db91931b961e043f080050ada01e412d84630876194422f8e3a81670054713802b01be047c6df8089010e02cc7188e291bc61f9203bc007001a0054713802b01be047c6df81031c5607343f28e3506760f4c01b8089010e59aa01bc0151c4e00ac0818e2b039a041c71f80df023e36fc02f886b0475001e00680151c4e00ac06f80c9023e36fc02f827504e638cc7218e2d1c6a041c08183d31c7e38ac0e6803710d646dc3c091b32af601dc71c80070006466c8cf82550ada220471d83ed252d00de00a8e270056040c71581cd0112021cb36803680ef00ac06f811f26ce36fa006c0151c4e00ac06f80c9023e36fc02f8e3703b2003471981071c7e02dc717833d25c2390c03b8e2c816f003471980b71c6e057608f8dbf10b638b401e802b002a389c0838e3f03b2037c02f959b1c6254843c295aa801b02dc08f8dbf001a09dc13a815d1c5a088c717400d8056037c08f8dbf002a389c71b81d9001a3b8c717400d816e047c6df800d007a38b40a7c223005602fe0638266801b00547138e3703b2047c6df805f0056037c0069192807f047c6df803f029d003605b8e37002a389c01580c7011200040068e31017e38b4112815d029e1e048c5818d277a38ba0c6c33d04b1057601580c7023e36fc13a82671c5d053e01580df023e01cc6df40bf816e00547138e37023e36fc13b80bf1c5e0cf446c40bfadee02de00a8e271c6e076401580df0186047c6df80b5067602dc717814f0112022c0058e311c7a08ac0ae8e39242238b405f8e3f020e063205fc0b5011238c4115808b1c7a00ac06192111c5a002c19d80151c4e076406f811f1b7e02fc0c6ce33029645f4ad1415d829e002c000833b002a389c0ec802b01be047c6df815d1c66041c71f8473276601d20aec14f010e38a40458e3d011238c4005833b002a389c0ec802b023e36fc05a807102ba4dd471583c9029647543db81a9103607920aec15d1066390c115802b018e4ed411681d082bb047c6df8473005603244238e43276a38d433386610e960d14722872b0ff2171425e9530829f0cec00a8e2703b200ac06f80c7023e36fc02f886b236e1e043e891b32342057405f814f1c6638e40c682771c8638b44ec93a703a338ec328857682bb005471381d90056037c08f8dbf00be02d40388e3f26ea041c7158e33231a0f2498a8e292d5e58c20a7c0151c4e076408f8dbf00be00ac06f886b0f02032406180c1016a142405f8e33021238d41a2834f029238b4b4a87c51c7505261119354817f047c1a48dbe816f0cec00a8e271c6e076401580df0192047c6df805f1dc64b8413a8e2d1c8638cc0838e3f00ef00dc43591b723361e043f08003002255ec03a825f1c7211b432892db1c7500de01581071c7e005471380df023e36fc044800b1c62052c7f591131c721e1cabd4015817e38bc05b8077006e00ac00a81031c56037c08f8dbf00be053c1398e2d1c6a0d2c71b81cf059a21ac0448e31270205741e3814880ef00ac00a81071c7e01dc27084e3279e38ea0aec0bf1c5e047c6df814f04e638b4721802b002a040c71581071c7e037c06380711fd60ab471c830d2af6)) (q (ReplayFast.packedGroup 6 0xe12059c0b305c21592041c1ad0396038c04146d58b46302a369c72f10dd1abe1cf83848d5b5524898819e8d5330842d18c248d4b341435e8d068d472b8c3628ae88d3757a435f96ca8d1320341c246759b564f2c5444669a7aa36a232fc6e524cd195e3918729155d19563039376827f04840d24135826a04fc01a4575839615d2250c1050941184e2769704847b03c411e44798d1211e2301c689138d180691b94808bc713943fc45c58bc6202229ac0d70b89063e0ea818e88f7041c23d43738a6a047a10fc373043d0d66270879c85570d6415541d18e9207422fcc2af22a117c602592488bdf18bc7f6403981c200e2130c56f1bcd097e0358dc68387070c12f41bb837609820f3c7452bd5069e0f381a689ab03ec26a45ed863653121cbc3bd072d179e03395748bc73934a6745c5876a530a2dec6b30d72140c9df45a981ee014a2c2c0f71c2102de2e180b68b0301548a9457581c658022b4c1d32b690706135826906760af48cd419383d604540e081928acb1c8496145518aa211bc23584671c2915462a8847508e2386a2a8d08508ee384a2a7cf7120d914763a28763289216241da941e841b08341f145058e6e23a227dc60325c513ce03f809f021113a624b927f0929128e09f84230ad50c8e3a3947506460eec9fa44a189f2005224fc6910e7911ee27c8e2488831afc3668b48887b0db4aa9813d22a910e6302961a8863037430186f52c35109e379931687f318bc319829e87e7107450843d9852a08d21b7c36f25bd0ebe394854f0aa2434c2f48567066d0eb60c58384828b0ecc0a243ab86921d8a19fd14d067d0ea64f492de874f0ec41a49484874304ec0c1439b863222121c3d16507b90dfe1b9925886af188c39a871c86ab55bcab188cc86a3199cac3434f8e8617ec1a6c6f90ebd0d2e20e864e86930f7c1ee95710ec10d1e0369524800b13ac002430192223cea17dc2fb06022b8a192d2f108b10c4617092ba86034eb417d840515ad0bf602b92a285f7417c9d642f98b9a12ec26d42f786ea0cca177c6950c910b9e07f9381045e0dd4aa142db8e861d8a167d26d0ec50ae62c882a3091d0aae0f682e107890aa62b0812e854713cc259428384424b14141429d8182032c10c411982325022143c31b26a6536a13bc5b52a0509c608a81a084df013ca13426d9fbe130c73d4261822a077c0d0425f81ee013c052425d848e016e02d9329066d096e2ad855921a50966372930084af00cc14b829d05be3872129c4ab2591094612882531be209cc7d6425384ee09c46f742519f5637b413a8fa8847700bc00e824c847307c4404423185220ae20a1c24b141504de0a18136845b1b943b0422b8ea20bd48ed421f8e821d520adc15b06464fa210ec6e31305086e1828714841f1d448ec827a83ff545c19b41fb8c4e1a2ca5541ef8c5e1a1cacd86b483cb563c91f41dd86360db44cc41d786da4b7a0e8c63108aa19f20c6c055009605fa0aec0350266252a0a9c31b06da45720a7d063205a0e047c7414988a2359a0a2c31b247e0dac1ee83df27620d8209bc2451415047e109861e81db024c27e938481771d2c1b140b783d6502a05ac3232ab502ce390872906c502c618283dc80f324541f986b280ef01ac0a44071820e43c202dc419085615a449d403f864204dc7bd403d884215ac3928a10806f0a4435c402b848a051419b401585ca4e2a006c0ef0555001e16a885b25060c2a002c3e926d9000e26d85cd22390006002833b000e38bc00a8e27000200ac001885b1c5a5aecb734003823e000c000800d0055001608f8003000200ac002800d9c6604241628152800b001c7178001002a389c01580371c6e001471896bb1c5a088c0f74005806e38dc0038e2f000a0054713811f1b7e00ac06f80b500e208ac0068e29243200f47169191055a39b201bc02b020e38fc0038e2f000a0054713811f1b7e000405e80b901be0b44acf8e4500e61e04ae08fba801b0e3c9c785cf22c1001e71a800d023e36fc01580df000e38b48ff87830fb200041668e37058238cc1e9830d054208e2006c001059e39141608e330e0e390a003c001059a38dc1608e3307a60b1c71882cf1c8a00ac06382ad044a0c343728298800b000408f8dbf000a38bc16082cf059a0b1c1398e331c8a38dc7188e431c5a38d41e98707055a0c32002c001017a00ac060811f1b7e01c40028e3705865ba47198e3f06920572002c001017a001a001c0010056040c71982c31c6e0afc71882c51c8a0b04ad28e2e8003005401580df023e36fc000800500064dd427184e500b639047228e2f0e2e0e6a002c0b11c66047c6df8275000a38ba001c001023e02c40158109001a38f471580371c7600547138dbf00ee38bc00187810f5e462cb5391050e7e15b432889511111003600a8e27023e13ac274800c800738ac03b8e2f002a389c08f8dbf016200ac0848e33000200dc71d80df00e600fcb5380031c72438478386510ada56e4889888880ef01e401580c72d02047c6df80b11c6601e401580df018e01c4ad187810f121fbc40080b31c624a1c03b8e36816701e400080371c765bc485f4005816238cc000811f1b7e0014b2440b1802a00ac08f810302f501e600080371c7602ec00a8e270056037c064811f1b7e0cec03c8e2f0162139426f8e451c7a0fd472186652c72) (q (ReplayFast.packedGroup 6 0x402c16f806320f204a43d287a90f7621ac9958791032213bc83980990b5a479c836405f866a0ce48aa80472a86001c76c8073048a4c247c681d5073a0ba40c3810f00be38340b58fc107b606ac07783c9147e45e41c0804120560abc74a405f83aa0b0c087808700be00ec075889d00ea3f043c0878310d645dc09481af1d2a4e7407b906928620d1c268906d09ce41ca003c0471db23ca400380fd0671001e19c8ed91d2a01040568f29021a011caa1800705420cd4190905b1f1a06bc090903f01ca48e2090c0ad008e550c00383350642416c7c6915505423ca4156868d2056402c0d3828320c1001e76c8e95008202b4794810d008e550c090903f0206001c80581a720c24bec3d89177025206bc7c681df025d069e0f183d705ae0f1418d874706c9048676c8e9500823ca4aa18121044a433c9bf91292016035c830833d034e3e340d7810d250a46320d3c047025f4bfc19a41219d2a3b6405680472a8640ac09781af1f1a416c0908334825f0a940728ed900823ca4086923881d3011c02880f5014502b676c8f291f82011c19c80ad01fa3a52056c10d008206c409487a90f223712023c047015a05f2023c0e9066a0c843918729015a3f0419c91552a86061c2f381a70b62011c231906122ca4ac4b7581ed025e402c81f856d08920f1403182c101de41b42c482dd05ca4f1c81590791f1a02249cf84ef03961dda0d3c46f038d011e0568fc1073a0cd4190833901d21ca439191552a86061c2f385b10bb2069c7c685d50bb60f7c3a98047055e0ac4815903f07020f2460986d51819069e0d39349089241ea09fc1c70b9e53b2074c183015b02b4074412fa4c208241f140f5aa863b6406380c501f203dc07a903f1f82383401d812f0352455419a87290e461e4c80591c724ee4182097c0f71f823b6407a8e0d007603e481f80df2a8604bc79493091f1a043c0d581cb025245e43d583c707921e1c83091c10556402a097c0f71f823b6407a8e0d007603e481f80df018a031c0e68ed9021a550c8aa833525fe3e340d59179078e0f241e29060825b049caa181a903563fbc7c683350257173409f40fd821a014404680fd00ce1f742d88fef047e118c25e955307ca10448348045273a158420687ac81fb051c09540adaa8603f476c81a922aa0ce419a816b1e5204340968e95025e010415081290f4a1ea43d78791012e02b4a9b857320da0d9c83b412d82d63ca4086806101fa49142318321044e012c0d48067011a06f401a8f8d07ca021c09682af20560aa48349211068e41cc83685731afa44542b442a9810e01149ce87a50f761da42018221201504b6033804b011a00d41f2824d008e24cc9fb825720d209ac8158045273a402c110928081d338340748ed900760cd41908339044e45540d4954300d2061c3db9349037a15b474a812d00721e043c1883322ee0aa4834921100b20d1c2a1907281d33b64706803b067245540d495431e520434074820902523e343d287ab0f5e1eec3c38403201647848e0906126d640fa201d1652b36418495c902a81d33b6401d81a9021a04a43d587870f521e443d2805f066a1c8c394833922aa550c0de8e95010a038401c809701320a8407487b5207e41a49c0885b080640ac498900a8f6f4554aa1818700d23b647c6810f010e00ec02f833506420ce411381a902521e943db80df01c203ac74a903f00a20ac40039381006a402c81583e512611ede76c803b03523e3408781290f561e1c8aa9543030e0cd419c812d00e91ed61138059049a191483b412d88ea04b402c90688a8735f4836412f866a0c8419c9543025e1ed42a18ed91d2a010411387270e461ca40d4810d0f6e3f0407181cd0b9e03a48bc9357207e0f1c8c047b7811e012c03381a9049a24cc1048a1101d20c3481f47b5825e3a5419a8339044e1c8c39495431db2071c0b58f29009606a4126820901d240fc89c830d0d2a47a2097ce95066a1c8c39483390352550c76c87b5025e071c0b58f288f6b3a54aa18ed903520ce419a87290e4604bc2a1cf2908df173c0d3412fa1da40fc074c10d01ca010409487a50f521ebc3c88097054a40ac86795a920164bec8304073a2aa0ce419a832108c6550c11f80730abe091c1508ed9025e38342d887411d2a3f0402081b10ac2168483492a5085a072c2ed80e8825f0cd419c824522aa550c0c3812d88de11d4836834720d101ce76c82a108c61ed4706803b00e604bc09681a9021a043c79480e9a6123e32039c2a108c61ed4706803b0f521eac3c8878700e63f040748e9501c2025c0d481af20b63e32074c2a108c61ed470682b1207e150c6f240738f561e1c3d487910542118c3da8e0d007603a498d80731d2a0ac42a1903e8f6b16c43a08e951f824c6c0d880412b621e422a1c27520ee402c135866d08de41b21b5c31b22aa1cac2b392a28693041c2a14249928e0ecc1b5834884831a54124824112651e763ce8d290d9e2e5a3cec6cd0d962db23cdcb9f29a11e66a9f860a8f2b4bcc3c5c41d0d3d0cfe19f83cc8f1307e40c5876a8f0b284cae247718d5e397cae2476b873e202c35747558e8a0fb432a845a8b8b1a3c2e2474181fa491238bc68b23c51b864b88d5e8dbb0e7c43042498492191a36dcc2b0d96314a36cc6c50d8e309a36bd52d1c0d09262da82490c9d0e160c585491336) (ReplayFast.packedGroup 6 0x12269e882b688930db418d8363278601fc231861f03e21cac9838449076641f2224c2a12c0a1122237c08d056d112630693c30ca2019c21e80dd07ca0d6426e85d31fde0c040738efd1eaa3c7c7a28f3d1dde394c0328043226d039e22480e701e23922224c30f0a2a212c42691b30fae10fc1558f391c9e4c4c7a1440da1864c72201c2230793099c8b286fa878f1cac1c0c55b07010e36465855527f50e062ac803486cf088c9af816712961bec13340e5980e32cc1cf8c5e80eb0394020807486b30fec9a9420f8e62083a180c911060239442638f4a861f1e443cb91b310a210fc28a86151df5002624480088617051c0e68eff03b63daa163c1cd029503ae075814a85573ed47c18e8f0c2a15d2142c5990b462bea141c74b044619f4318843c844f05dc0b88334843f138427284df213d042e11e9050813b1cf410f930c802f005c2b983c92095005e799857320fd002686f809d00123d4c86f816f20ed002600482830012252c113801708c611f4004809d02164c34142847d2c0e0cd2154c701035d0a1698686510446099c15e916509c201940bb816f1e023d3479a808b24fa5b6200bc0090446012c1f78283002e566c133930d01b60a149249573096a134415b428587de10744f584b485070b8c4a593bc844f005c42d410b9e8e05bc83740af89ca1c0428d409d801211f486f84630446027400b959b10b6099c8b2930d05c602bc7ed817720dd02be3288061044e13840578573088646cc1418ecd1daa042c76d4283abda3f2c0bb9062844f3ba484190b50ae657b40e0c4ef2ce9042e07996e2815f1ee441e80ae81d715ccb3a40af89c20b2204ed0df08fa027400b82232b36216c1339165057a0b8c15580f1039a018430a823d206a42048558089079213948c18e20813b0734004847d21be088c77490a3021a15cc00b959b10b6099c81d9055057a0b8c04480ef233e13bc85a40179296002686f800902ea41da004c009022a042c018802905060aa40e680eb067611f42318067029646843ea80171f3a185494c857503523a7c87187dc802f042c0e6833b02961ee441e80f1022a088c27080170ca20b2200bd3b51efe0702004c0670446484415480eb06760a0c23e90df08c60a140048227019a4e9c3288017013a428c85784e70615027604e817505520a0c23e823d20dd027606693a70ca2032c0468091011e0aa4075833b050611f486f8463015e02f418590a3013a0a84163430b859220e48899628859315cc221409d815e40d474f909d1f3a0b2426081ad2102490c04e42c7819a023c15480eb06760a0c23e830b061e0f1c37f96e10c2a3e7408891d282c306b445f401780ce088c0758009044e03349d38091011e05d49088283055207340a3833b08fa437c231831b027648dc1b1839d2c0a17c49fb8017058e08f481682bf20a63e242b9811102c10b1e046928f1d3e42742608906802f0234048808f002e3a9c8ba8fa4801303ac025817500ce088c90882830552073423e90df0e461d2c1ad80bb276a09a4a8680cd01ae0af4499924905424cfc09d922920ee0aac11e90ab206a42740048f9c85570aac82742858446019c06080c7050a089a154c16706623cb2142c74b274d03ae141817108fa437c2318223046e093c03780672b36216c1339165261a059c6b882bd05c605d41ed849f11960a147ab8f531e8e3cd40758f211e221394078870100ca073c04491ea850b41bc15482ab0ae60a12155c23d20a90aa611e9082850b0f245628c93175a083a141c17102ea3f12113c32f26a902ee9d78167017508862b390fe83c74b74247405389b2014a0f0d0c50e55075606c84b2837b14e438841af9a7e36ac6c285951ac506ae11082c70509069e0d381d3039a07647b041a7834e072c0ea8ef6834f3bb4775419183223c0c0e58ef28323074c0e68f6c831f0a4415b416b8d164232097c19d0ab60492096c4832d6e19b40198519018e09a2090c359264a4942087c1e9071a552207ec3dd07c6084400a40f5a12e40c4353908e81d718547a940e98dae43f205fc5a50b462d4a056c0bf010101ce03380492bb5018e17d906a809b013421a405f8e3e1ad2023c4af0861011627293e2802f40ec75382a520a9001e76c80472a86001c9848f8d021e01a48aa8339066a061c1138321008a40fc8df938110b63a54815900b008206bc110806300be01cc706801707ca00d402c87a720d1025e0f681e107be460200bc10f010e005c3d5812880e73b6400380472a864c247c68087021e455419c8335030e011481f91bf1d2a06bc42d900b270240ac110806300e60c8411387230e5201a402590ed0bce4bdc1f28933055241a202fc0e300bd01ce020806905420914a8b83e50ede1e4404b931b00bf03840564045866a0ce4003954322aa061c02393091f1a01a476c805f20c201cc12291652a2e402c1f2804501d203ac07780ad815a3832022c0471db2010401d80451d2a383483480f52862104404040e980c60a84087808700ea3a54157902b04421db400b87830f5647040948e0d025a02b60b58fc080eb043c0d7923880e70cd4003805f20c21c8c39483391db2011caa193091f1a043c07495a91d2a40ac02081af01ca0a9491c405f86723b640239543000e4c247c6810f010e0b0c0ea805f01d23a5402081af01ca063c81590cf26fe)))) (q (q (ReplayFast.packedGroup 6 0x2ec25e809d025a122c0b081710106002423180b30cd61984333813b065e3fbc0a590b3214a3f9484a8ea90e5615cc0e683e701c6130c6ed90b109ba16fca98414b816a08f4085d08b098e3a8205acfd7098e39fa059c09d025a122c0b0817502e2020c0a3800904461dd498693b504d254bca8680cd01ae02cc05a907881770274096848b02c205d40b880830012088c03380bb0296069c08580ef2a1a41e2077c4630446199c8528fe520ae425425a8573039a03bc1f390b109ce376a0d3c09d06a24594986866b0ec1042e05d814b013a04b40b0817502e2020c0a380090096088c0338191276a09a4a97950d019a035c05980b582160cec0ba821f034e045405a85c31fce08f485440b5816a0e4c8b041a781e6051c0d3825f0592138483842c980c2466c8db811123423e7cb148f6c84bf02240438f80843f05d40a3955d07fe1d1c03941918676051c23182230ca219ac330866702760cbc39584b507f2087c0c8810b01e6097c84f823d1fc1097e04580610f46466c41e81112b423e7a0adc6b30911052e04e93af10b60b54347894f20f902ee04e812d02c205d40b880830012012c033815b0cd61a3c330832f02960c2c12f885b2b320ecc05d425f865e1b44231822303a645943b041d389ca04ec328833b0e5612d41fc825f059201147cc8f9107d2074a1fcc08f219a0f1c13841d389ca03d47bc8f991f221c04079961c808b1394030808703a60444022919b077303c47da430b8446027433086d10106051c033959b071a12d4359854284bf20e48d99113109646342f180f482970584111804b013a056c345832f027604cc92482a10cc21a3c33586510da204b4245807f02e2020c0a3800908c6019c0a5809106ba566c2fc807306760e3425a86b307ca4e3c9e883b904be1374171843f1072444c8c696291ed10b8e28d9084844f3e4c7c28e670f663e820a5c6510da2088cab9814b011e0f1cb1781a08297089c17181d302950b8e7be8f9b1f2615cc277872b088659e441a82e31f41052e030808702220c2c81990851fb21cacb3c909909d60014421884523421e8c0a580ef0676216c825430b89de15cc13342e390820012133d6750299089e85090911f460c2c2b992a7022225aa0adc223261a54bc36889bc801b01842778573255600347e840f59f0608f47ae409d8106051c111822702c205d400482230096019c099813b0ab24924133809d0196035c01a93bd08961d2c141815b091a1c24376852b01e9027602585592492099c0b08223001204ec099807f00ce027401a844b091a1494295825f244e03d67f782b6813b05842ac817504ce00240a0809d0106051c06688f5277a1d2c374960b0e1a1204299867d1c0e03d44d38a1a81eb024c04880f5134e280c4d1840b1381099e041814704ce0e341d982672b320b8a130c83d04c10b8e041814704460e34132874b00960584099807f00ce0f0c1718091011a0fe2171cf0b006a037422590ca84cf012c0b082230266019c13380cd05c63c2ca5d80348ab3002448e4519815e595428c454387764f4228dc06120963a7484c8fd9058a13ac0e687b28a33139416287010dbd112685292a7212907463a6858f1c0e1ca4154416183a20582201c089010a022c74443f980120adc48e85f086c70f9c03242a9a96a559a085c10b1f71083e2b9857120990746111894b079104862b981af0ae241348508701215104762b981208107088c0258067041e020c0b3816f05520cd4aa1811d0636099c0c3955301ae0b8c0e881628107088c0418227a61a54bc0b5c74706cd05864a5930c8107083c111804b00ce089c041838d04ce03340b0817702e20cd4b03844b2a2d05861118009041e020c1c6816110b6099c15e959b044e19442318f0102d63c847ab80ef1e7e3d1c78883e7011201920b5c1cf1e69019603284ef2369058604182270cf61d82041c22704460024107804b00ce46448b28353066a4f0c0b880830902112caa9808f011a024c26d83011caa3c040b08ef0810705ac1419249011e0244046809313b60a847ab8e551e023d3478880831de1089e004820f044e01fc025806705c64ef418d836d066a05c448e867706ce19e424682e324920d8c1d993ea86c7123427c8363078603721b1c2a1011e024404680931de23cfc7908e551e8e3d34788875d1dfe019427382bf0f65089e03f820f06c61204113438d8e960d9a113c223044e4c34a97950d1379089e37f80670ca220243a195830dd20b848b2835307760f0caeb91a52786252c11383f924521c3c9308f111de23d5c72a8f011e8e3d3416581cb01c6019445b4363841e0024111848d2afa1c32107c20f261a1d1c1b18223041e54bc9868367863647e21b1c20f05534c34127c1671295083e20183670446012c345836d0cd6252c0a081712786099492486670cc21a4403f879f025a122c0048237049e01bc033844906c6023415882af087a0e34ab983592772083c15484df0a32291c2ce8a4c8a3314645148a8489bf3c7c30a8ef48553137c53c420f89be146c78a82a903f235bc6d4820f16250aa677e82a91e05146eb1986c5195d137e26f85199e1e3cbc35382a91e95137e7868f230d4e3c721b1c2230806019c1b184b581260d6421e436388060d9c025868b06da19ac18d836304ca4924333807f0f3e4c5c9dc83bb20fa) (q (ReplayFast.packedGroup 6 0x211c8d0886b00160b1a008c0110096001411180ad1296059c0ba8f26802302140258005044602b48768081018e4e9c3a5806701820a0c330807300120cec06f874100c2051c0088fdd1f6a3f34272870108e2131c0218517242a011442481d91eca1e3c7e3809923220d4caeb81a907f205f2008c04b000a16c411180ad0102031c9d3874b00ce0304141866100e6002419d80df01560044772817520e1004600285b10096020406f8223015a0cec00490ed018e4e9c3a5806701820a0c3308073015618540e6814700c20214272919b010e21ac3d080110f1a1f4442387f7253206a40418edd1da211c405740838096001411180ad0102031c9d3874b00ce0304141866100e605d405980830542494483340b3800a05d40258081018e4e9c03380c1044602b414186610e9643b43a085b106360e34047809d1ef20aac7cc82a5256d02ae0e68085021a22548cd84e5021501ce322894b06620daa006c577001a20d431d878f24920a84928400d898e010c23283e70aee20ac2074009800a43b4004800d0096020406393a700ce030411180ad0506198404185b10156088c0a382830cc212d4039838c815700240258005044602b4876894b02ce3d241628f1a813b088c0258005015a020406393a70e961d049af919106a6087c0be404187761d82004c04b000a020406393a700ce030411180ad0506198402085f10012020e033804b044600140568081018e4e9c3a580c106360f1c9e180c5219e020c39590c5072900264f580088107012c0028081044602b41b6831b0be2031c9d3874b1cda151410f89148083019c02580050102031c9d380c1044602b43288041017a02e419d857302a21ee441e844507ca10f2039c3bb02b5010604e82c505a2019c02580050102031c9d380c1044602b41418083054202f4330874b0ca2040487687410b62010478b8f1f09be46441a995d708d605f4039821f07ca0fc40ad8301071e039a020c2c505a202e4002804b0102040487687410b624d7c0b38e8d208a3ec47678615008206c4952409d800a43b404e8f2302de410a04ec2a1017a0b0c04e935f02de419204ec04b000a020406393a700ce030411180ad050619843a586510202037c3a085b11eaa395c79b846b23220d4caeb817d00e6087c1f283f11e9e0c0418793131e81020e02580050102031c9d395730013012c0028081018e4e9c3308223015a1d2c32881010192030487680670012020c0448f13057e3c8a044c04b000a088c12780ac8107001487682d105960b14786935f204d002605e80b9067615cc0a887b9107a111422183e507d611aca8983c7097642c41659038800b012c03384630106058404e812d000a0af405c80bd274e4ef4328868b0cce0cec9248009011a0ac415790e307ca00342b9970b087d00360069051059640a2006c2bf058a40da004c0670096088c0b08175013a04b400282bd274e4ef433586610cce1a2c09d832f0106051c1c6808f08c601fc245868f001a4924150833b0ca202f405c8171001202240558111231a03ac3d8908b1d421e3c92840ab9f3e3e5c08e8e68811302f405c82cb058a02ac0598573011102ce7c1835d1ef102ae088918d01d61ec48d0878f0faa0aac1ae8e8724a240ba047c3f92bad02260e08150801b0cec32880bd0172088caeb83f9011e0b2c162808906ba412c0068f84811f3e9c00690a481133df4819800d822203aa002c00d22ca088ca97809d0d1e00144a795988027076c2bc970b0c25001604781610446012c04e800d2a5e1a2c09d81412492199c330868f02ea127c328916506760d4c1ad848b02e2004c2ef861f025a020c0a3858b03b6002423180672bae087c1fc846f21c60f940558fef097a04840a887b10f72210441e8613011242640779085000a40ca055c2230282199c330868f093e194419d85df0c3e051c2c581db08c6100c05581910112074c0328511035d02ae84d868b24920a8432881db00c2118c077822705c604442bc8266811f0584111804b013a0034a97868b2492199c330868f22ca0d4c1ad82e10026177c096848b00fe019c2fc835d043e056c28394ea801b020c0a3800d276a0e34acd400d813a004c2ef800d0cd6199c3b3400d813a04b4041801303b6122c0b0817502e2002423182230eea4c34134950d0676035c047800d09c602242bc800f02a203cc07887b904c23eca044c08901e60ee2044c4e303b601840438f9f01ea3d947bc870101124822006d079207e41b427881db0af2003c0a880ab0f72468441e800c8027020c1118013261a54bc059408f8276023a007d617001e376a05dc1cd03b23f22059c14702d5023e99f9228802702740b081750096088c033866b0cc204cc09d832f0e56004c04783f9078e566c8b283930349004e05d84bd0166118c004808302c205c404e848b025a19443358661044604ec1978fef01c613940d381cd04be03c4009833b0791004e030808704da1e8c8cd883d002610fc7cc84c11cc509b6042808b1cc9021e04391aa84bf0584111809d065e1984335821e834f069c73c821f81261cac1fd8072834f130425f8e7481c712f40718fd11fc61cac0a5826c81c707340718e9d2b3a3a942b982670e5604449838e6681c7073404280e3034e42142778978834f021425e84c306c6428484c872b029716fc27e95308167) (ReplayFast.packedGroup 6 0x39aa096c0d10186483a090c0f111aa01b403380f3117a124446486230a5602ec39b80ad2886224444c886d104e123c20088ad0d7e1b3431e8017119e22bc11b88b50522514208ec6e32849042e38d8a0e81eb14cc05e40f3811e0de425e855f00da01a403380bd0a66017487c817b066203cca7e86491c0e168c2ca89ce81e714cc87c805d00d6019c38580f304a2168c47b40f38b4646e205ec06d00ce125434a94fe817702f405d892901e224f42cc85d1124903c61bc808e817702f42b680ba81cf082c8ac40e380ce01a40a0817a817b017405e89291b86249476b85a3127902f6047805d0b3a0de449e40bb81e224a205cc06d00d2557a047c11d06f6050405c80f501c6269405d808e8173019c034818104160dec07a814101c602b406980c30172249409080bd01ce0e7c08580f3129104860f980ad073a2182085c06d00d23c9c2b78f2a81eb038c87a80eb137d038e07190f5015a01b4034806701ea042c08e837b0302049c0f981210a92151c4ef89cf0be6162a090c3cd00da019c41088530ac6100424785330a5228744d086c9081624646f98a00823b01a40338ec0821703440358069073a0d7c49e839f12ba550c957813b04e2029c4e7810b0b2a0172085c0d1004625ca07ac5a300ba02e42cc808f86f604ec0338069030202b4068806d0046023c1ce80f50b1624bc1cf894d12e64aba07ac39d015a034c06183e112520e7c4a680f3a6164aba047c0ad03e60f3441188930ea2218404780f18bee24ba077c39f079903b609d837a81d705041bd40e380d2019c0c0806900ce05fc09d806900ce05fc0a090f5281e038c87c40e780da01ac2b99008817b01a405e85731e49038e05780df81be16942cf89a481bf25fc2cc897c817b01b4035806920123cc205dc06900d6159403685f713e902e63a38d80816b52bc99f40b38b460172056ced712ea02cc4b380ad0b3217444b140ad9dae02cc02e80ad12e902ce76b89750e8a4de42fb805d1d56168c4b140af8bee4de2056c59d12cd02ae036806b0c5e1bcca00409d8762526c1d3408f8e621ccc4944089aade0eaa039c0731c460da4851408396421b0457540658e4e1c8c39486832296581a030c6a10d0501168a387270e461ca40a0837522aa28148a485d90ad6175c1bd8045012203040668187083602243c988eb02fe4bf4341847d248901160a08a05228e1ca42b580590bae0dd48a485d90642172c0d285d100ca1c8c89d804500c2484401a84190106023a04cc6b30d720b7cad9408f80b21c9c12686a1011e1acc95a86f501f9023e04783dd2702053a047c087011243b41eb818281130f8c2d482b6810f0b7432b408380b209344e480b10106084425095110ebd020e4e485a9010501962e891470e520504032856a80e7237cb068e1e80cb0dd48a48141228e1c8c89d8a0500e6091c2eb8065010b31543658c2c81070c1410d933d056e1bb434e406586ea45240a08a05008a451c39487230642248c02c80730106175c209824700ca306c3658c1480cb169c03240738282281402c806506ea452449191470e460c84394804500e6020c8a3872322760dd48a484130832306c2d38c54810700d42f3806902fd01ce0a08a05008a016490e4065808a01940a08a0506ea45248a3832100ba248c02c80350bae309420c86cb188d01968a3872926390186251955308261032022c31f228d010e3a294e126021c34387875f077e482a020c3552ade4c0200bc39f11d226aca21401396de2df42cc8b708023440407686b2801b02fca8a40099b5633946a740058096088c0028081015a031c9d380090e960304033831b25e210f2005d2cd295d0026002804b0102002406393a70ce2199c11180ad0e821d2c08080c100ce0c6c1b682a90e561cf48618cc70c3e1d741c6816722a90026111804b000a02b404080c7274e1d2c328810101be032406280c121da1d042d8806705061984004807301120744005801108d6004c00b800d1e323be430a8518801b11ac2bb800d2366392c724884b0c2a02ba00bce57001a3d02009c4e108d60cec11e85730026110c8d9884b002e145402080b4802f088c30680171cfa00347e94041815e14547d984c71cdd00463a586510676037c0088efd1fa239ec7f2857307ce119c04284ef00260194abb8fe301763da4aeb80410b81004606081d10e96194419d80df019203140218011008201142b996290f7220f403084ef1f86468a030d09508ce1122022c6511eaa394c79e808508ce0d8c0e781cb1e664b9c77740118c3e00442b784ed19a6271423391a31e79010e19d860d0c22005c008cf5121663a942b984ef010a468a005c0670096088c00280ad0102030406393a7050602240e8874b0cc2040406480c50e82002c7ec80110c1a184485080178c16172c1e38cc7068a43d2008c04b000a0204080800b214a019c06393a70182088c05682830cc21d2c00884eb213202743b0401180ce012c0028081018e4e9c0608223015a0a0c044810100163d143a08fd9039a16c474e808500c20024330874b0676037c87691a310d6466c04387d1021a3e6c0fe8e211dbe06a400b817506a6023a005c0670096001404080c7274e030411180ad050602242d890ed0e96198403980090676040406f87410022393c73b8ea11d1e3a5c03081cd0c2a567423880af1096))) (q (ReplayFast.packedGroup 6 0x1a7c324409b8d3e2502047ccd129c633ba03cc6e500f101d6007863680db1bcc4c1406b845a09648c287230e3e0e5405b86b280d31bdc3b040678c6a4c0a02ec00f0c01014e2ff858c80771bcc4aa403984c653a2011c4692029003e007802306ee43d40114027848e245a012c3751171008e007837501d603b4012806d00d2019c0c0837b03e6049c01c858b0bbe009c4df88d5014e008c4ef895d0316456c42c94a0804f0094007837501d600e4013806906f6049c033818103e603b402e85a3124a23040538023135225248ad87cb11cd00e6abf8684804f003c035806906e2159405c402381a2008c05381a1004e003a012c00f06ea0092013c3b1255d0096007806900ce08540c04019863a53ba007c08f06da023c04d800f00320de44c840198136003c49080ad0e9e1ccc01380192a9a00943838751112222644068827007650bc4a18a0b02824f4c2d1859900ba480c4bf4025801e0064aa6809b004e248439980ad0ea2224444b8899101a1fb44138025130e014ca1780391286282c0a09379028e4f4a029c2e90136236c0618237045e42dc35f89891ebe262a01cc09b001e248439980ad003255343a88899104e2244406942f1286282c0a080de804b01b403482470c921c9c7bd81411c0e037a00cc09b001e009c49080190136236c05689010e66035406980d1004600943a88899104e35441ce839f12864cfc957829912e6461412c85bb0c15006604d800f11b6009c4908733015a1d3c061801900721d444488899101a209c01d82bb285e250c505813b0282029407993d28077026c0568247130e1a7435f898b043a3d7c84389428073026c03580671bee091c4c386bf13ce262a013c00f0136263c3a780d3018601ac03388db062600e40138df70d3e1af4055898a8073026c4c786c5130d009e12386c91201003e047800f004e00e4198824700a600ec4dd86c91211014e0368067092200f44c986cf121100e6007808f06f200e401d89be807300640128027049a023c196800f017602b406880230e6600e401d89b111c21afc4db80531366005c3658949132625bc2ed85cd0341014e036806b023900e601c803b81c617642e890f88073003c0294027807200ec013800f01c626ec36389928073034c01d80c3062600e4013800f015a0354035841d27ee17a437e80e31376238474989b3136e0bd4a1c40398076003c01c805393761b144d84027804e034406182190ba200ec00780bb015a26ec04781f311c20bd41e888231126239c1bc89be807702b4013800f0072230405d80f1137e1ccc035806711c203d402e90f903f20944174812c8073009c06880c300d2019c0a0817b0ba20862013c00f011e009c1bc85d9137d009e013800f017602b409d8a0b0bb22524473839f0ef1009e013800f015a176447082ed1211009e17480d301a2009c15a813b14164f8419b83c50e4608b2013c00f015a176447082f51375003e0298039001e023c056837902162872007c00f016603c401c82e9001e157c05d808f015a05cc47b82ed1232009c3478a0f04aa00ec2ed80bc80771a54500806b0a5612144d081c5037e102c7408f7300ea3b22013c06d00d6019c01380191bee125424982470a5610d201cc0f1001e01a4033813b007205ec2af80ae807300ec07880bb001e00e447b813b00da01a403389cf0b1617540bd80d500da01a438d80a7141e442c3948337046e039c41187eb216d039e0f980ad079e0e741cf895d037e4aba059c13b26b500ee01d800f0276023c1bc855f00d2019c0bd80af841655fa01dc06d00d2014c0578e0701e200ec50792ef0d16280435f80ab143100ee029800f01e206a405d80d3018623dc09d8255062601b4035806900ce3b1c7848fff1bf24014086803b0ac204a47fe87ab090a310480040af91ca023a029c00f007301a403380e70165003e05d806d00d2014c01c80af0242003c461858b028f17dc059400f815a1ccc007812da39e0f42007c5a300ba1ccc047806900ce07cc0bd83310ea2034c0618313015a07d40fb809b00da01ac034889711321dec41383cb074604b47848fff001e08f427690010c2e400a096c06d00d2019c19e8ddf1e363c1441b827309de138438188f28243166401c40af8072014c2d1805d0b3201b403480af11de238a057c06d00d223bc75e403980a602ec047803906f203440618121025a086405789cf01a6030c036806b00d223dc18982551e1215cc7ff412d824202b446a808f0136034c061806d00d601a403388f7062609547d68f091ffe37e40fc81f702f60cc47f485730b5656ea090ca1d021602b201cc053015a03c450e803902170bd447b403980a603c450e8a0f011e034c061806b00ce23dc1898039066237dc34586c5140100e606980c3062603c447b80ad143a2354507809b01a201ac034806702f607cc10c83d110421f2401c8561015e273c0858ddf1e123c6413986c51e0a3c843228a008217034c061831311ee01b40338573041e4124702861b1bea1254055864513f100e6036806900ce3ab47688dcf037206cc2b9803922fa15a2029c0f100a6048408540f58ba603d2029c0530243048429980b28243157c05e80f38b46174c02e4053824203c407980bb013602b4061806d00d6019c4d084910a56280447b8255091e04b42e9805d03f21b346f7887d00a6) (q (ReplayFast.packedGroup 6 0x86204ec6fd0ec901763a2860706990036055800d00ba027206ac1a104e208ec505404183ce010204ec0ab001a035404e8cc681a70ec4a4d837501a61d14136409d8e8a0dd404e40d38762526c18e80d300324abc1ba82f726925764a469543055a063411282d30406084409981bb006a0a64258828281ab02ac00683b10049003676b800d19960354055812f198e33246318cd1028e2edc0c885db14a207e443086bf073a0964666400d9dae0032008d2f120f5003e00780108113003c04442bd801e0f1a155c00f0701010e0078042813b003c04e42a9801e12d207ec00f01f90a960078580826b003c09a4241801e090214dc00f0b790a1e00783ae8507003c2184277801e1282139c00f087909b600783aa84bb003c12e41ff801e07fa12dc00f04b509a6007827682bb003c0ae4119801e0462133c00f1e15098600794dc80b7003c02d425f801e549a129c00f050d0106007804084a3003c9aa424f801e484200ac00f0029092600785b4844f003c9f3421f801e300a10ec00f12ad0866007956e841f003cab6420d801e554a105c00f119904c600781308403003c10041fd801e546a0fbc00f2a4507d600785ec83bb003ca8b41db801e53c20ecc00f0a3d074e00794de83a3003c45441cf801e24ca0e6c00f2459072e00793628383003c9be41bf801e4e320dcc00f0f8d06ce00792b28363003c897419f801e438a0a8c00f21a5053e00790d481bb003c06e4145801e148a01ac00f006902e600790c281671b94148814e801b02e406a81510166067c366869b028a00320d4c6d1034f0e74980419f8166168c0cf86cd0019067e15086bf033d054605c80b302a2168c3658cba816f1b949a282910e4e1c7c9648399016e1d7a0cfcb53028a338a0adc5db1462051452a40b99dae02e208fc00f023d02e605c80d5025e02aa0a8c6cb1989053e033875e825f174c07181610dca1724148934500ce1c7c3af40b98172035208fc5f725aa480c1df88cd0a72047a05cccef015602e408ec00f063a1d140f385f725aa53841df94f1023e4df206ac11d1dae0352073c635297103560a780d5025e039a0a7c12f0165051e1dd81dc825f174c05740e7829e02ca06fc075268902e62cc8cd4815702e446280aa8173037c66580b90b9a064206fc15b028e02e4055873b0b9a037c2a985ff0cbe4f344ad819f025d037e05c80e70156051c06f81a70172051c05580e70b92037c2ca8150834f1afc66b419f83d2067c2ad86ac81cf051c05c85cd197a069c66a865f01cd037e39d86e5045a511430285b901be4b220d3c0b90b92165467040ab817217340554047801e1b9473984ab04a6011c0d3843905161f1c8a28430834f1b9425582531f160a6c38f81a585ba08b2055c0ab199606463658cb4825f04bc2e3417d884e18bc0b5d1050d0d04bea0c907a815704bc05980e30172051c09780aa808f003c06d80c901b2011a0b0c6cd2c1d038e36580e282b7173c05c41479dae051a0a8c6bf19c5053e3628ce4828f051c0a786c5199d053e0a3812f0d8a339467d4147999602cc097c5c901733b5c05c412184aa0cfa075c7230e4e0c7c116912913c502ee0078807060a1b9438885310a421334ab780eb0d6502e60908ccb01721b345a840b98242332c05c80bb0ba6331c35f812f199904860908147001a1b340594147824202ec0a380b8825f003c0f387450dca04b412c875f025e07c43888531099a4d8c96441478166051435f93f90d350516372812d025e1c4426695cf0d3904be00783070d3a256c40495cf1ebe13f4af8412d8dca03b4266870c816702cc677412986da0ea2090c5d3017102ee76b811d0242035405c80bb0241049e3a38144824302e467785d30165047666786c5199503563628cfa81771b142e98ce4817302bc05c80bb01aa047466086bf1979047605c80af0176035436580e681ab1cec3728e73045a51141db83b500ce03c499e810b0bba13dc1bb80d4817702e405780bb197a038c39d86e5045a51140f8806705ba0f141bf800f0e7625ec3729445045a07c403382dd01e2042c30580c92c6e4e041b7410b801e588c998940481e30b7414d80c32b5102ee05c80af0176332c07886bf199902ee05c80af0d9602ea078c73b0dca08b4a2281f100ce037e16e90c7078902ee05d80f101cd02ee0738ce919b61cec372822d288a07c403380bb05ba1cd41e2837f19a902ee37294450bbe1cec11681f10a92431c05d4067a592019c4f140bb873a306c5de83c506320b74085862113c502e605780df196a32e460a8cc501761ba405c40f190121ba43a1862f01e2573a05dccbd0176038e35f8cc08177331465e8549197e02ec5da897b0dca1a744f380e30e19042e43992e5101e12641c1827f259102ee3978623063202ea079c62f2b9e54fc2c880f3096503d610b861e81e700cca2e40df8d96037a078c5910186575a076c00f0dca1c344f38e732c361acc95980eb8e3e08b206fc0af1996037c073c6c119d5037e3728cef27ae037a071c00f0e8e26f4959875e81bf1664670920319a9035600783ab076e02244ab820c81a7003c3a3824881a3164421340c38e4254c40a592d0817b1644aeb40af815e330c3628cbc81771dcc44794428173168c65d8599240632da059c5a319c102be36386cb19d902b61958159025d02ae32f8cc6814f) (ReplayFast.packedGroup 6 0x1afc35e86c10902128c68c8cff0482169465d44a38d82169c2d18cb50482519a209c54d028209744e586c10d7e50ac93485250b4e32f425184130e8a171412f85170c71150e1468639044d14de35f8c828a3f18240dc434d86a60d321e3c151049252e20d4c1a90cb10d7e1e385d30e661d4444b88710a3e0d7c2eb86c30025147e2eb84ed8d7e0cea1e3c3c709da174436186c1294616645b044ed878e0dc428f83c702821b04276803d16d1147e9ef83c78a3e0f1c29b85990d821af468845378a3e0f1c12e83aa878f0974123824128460f1c2cc85a50d8232da1e3c7330ea2225c43886c1078d0d7e12e82470e9e331c12087171a7e0a14a63835e84bb050412e451f8a3e1744a3385990d821afc686451f8d7e1b0428f452983161aba273c24711a20fcc505813304d2105c01a85cd0651128631384a0838b1c9c326872309ce55540439609038a0ad40bd870725961d82043c7232b8e021c3b04525935e265a291cc170b3e30ba276c4ed0b4e167c68544ed996e167465d43c79a0632d467e83c70c4a13b21e3cd0304aa2b72170c3c705c1147e68c859d1a19146e12388d11be60ccc20a842503b90f0e2998695048249948f491812a9e5514b5983c309d11466ac9848e8a2f08fc0ff424191a2090228ac2550da50ca6194828d0a230e64b0982708717105c0ee41d1871605440e844f3a29e193a01fc8d1048e00fc7bd8727063e073c326434b8d2a0d2a278c0551edd108e2118d54883310640ee44ed8876196a0d3c2e90e0e069c1e544eba2ca566c99f44e7818e0c1c32b82b489cb44b4a0944e38d7a1b0463d412f8c1204ba1d8cbb70b3e2f420fec8d10c921c9c0fe432b8d861b0459341fda96207f20aac32b02a90dae313836a81bf48dc06f40ab876202aa00bc72f002d13863aa94f283a30e2c0e843f18d1650720a4c68b029100e6319803884430fc411044df8e8a195223cc479043d0f0e301821e871718ac1e140878716021a26ec2251cd90e5e06b839683eb1c940fa44c789da374205fc0bf2a290a1eafd828684bb234412e426991a209a205fd519017e169c5b8436f86de168c2ce8a5e89874b542fb920d03da4bb2260c3ff0e421a0a25dc7490e4e12ec0ee44bfa43610d602b843486b71d0c1ad44bd80564fb2004c74f00110d6e133835a89771154343439187221d820e0c3bf077a070216dc3bf1fe60b6a25ad3010c0e0862255c39b112112863a182bc893f0524a52941c862b073c13442b185620c52248c18108825baa0fdc24b03f5122627b84f912a90f562fb92d507aa187a218c48908622f4a244c5a30b3a2f42240c3ab0b46369c3608d1e88fb2fcc2d18bd888df13dc27c875e88934b543e79202888b2f542cc8bde8887355c2cc8d788883060c0898180887f050419b443d83da1d8a21cc7330e5e2fda218c59917b9108e3658d0484830904123840d02660cda1f9c245027a282a162c31d058a550a1c0ceaf1cb23efc7ac42f98a560d2c20e83f324c646fc31582f886bf0d7c1c08d4a867735ac19d440f877e558a1f0c72f07c11036393831f0642102e0e78a108807168c57942838a920a0a1fdc423082607721fcc1f103da162a1f5c44128aa3292168c3b506a61c4c1e981b12bc20b42101c20303010fa6a6594d482931d240a443e783f2475a1f0c7310e662f8213bc27705690f5e1eb8b4f0d822d621ebc6c30d9e33020ccc141141503ee07d943082ab06640aa43cf8aae05421e4c3c919ee1b0c5ad43c98d7a1b245ac40af863202ba1e3c59f0b4a34e20e9c21103a50f0e20b864687730f0cb3b43b393d649c41d7c6f509650eae35286c70dc10e9e377870c87470f0437889bc871b04cc12443838d921b1c5b343818b3235b21bfcc7b0d9e2d2a193caf50b322bfa08ac11522490a1614283268013169c004437ba74a44fc2a04379892e4af40bd4377985e1674618411b823632342cc8c8086e32d8c2d194a286df29ac5304277a8620ada10dc9c3043609dc058436b8c5603a21b4c5310a4203721b1c6050ec50d7e2ce85a31a750d76019802104990d6e05c872a809b1554026435587860f041a9c5250a6e03721a6c20101ba06e4279434588961574339433ba9a63522193caed0b3a2bba187c01f048a0cdc0279554861721e400643018c2e1c32171c13d04990b8666a859919950b4e33c858a85a31bac2278680802b084c00a42cb864e5592129c2ab04a50b269788cd8858f0c6c4a5836d058b067c19942c38aaa098206fc31d026e25bc0cb80de857f12c4359416b82d64c5a057c281015d003676b800c81e31b94078822c82c3182c167406785ba019a035c6e500d5056e184914481c717842a58960801b0b0c00640af8936152c0c5913d0b6d00360ad80af001a17442eb85cb058a058415f80e2858b02bc00685cb0bae174465e86cf0d822d5467582bf816e1d14059423992b608e43cc415b801a056c1628c6882b7056c15f82c7001a05044a585cb0bae1b2c65c8cbb182a1e245da42c782b60afc6708c1b03f200340a085cb19b6062c4a5876b1779056e00685d902b506461b68190858b1b2c2eb8c6082b7294c05786cd0d7e1b2c0ad8a4e81e303c403342c3808a0032057c00d0bae02ba15fc5d100190a0e0c590c883771d0c133872a832305048aa41478e861bcc3b3412f8c0e0372055c3b32c06))))) (q (q (q (ReplayFast.packedGroup 6 0x62417983c3076216642d28bb8862b0c542e9830e862b174c12083b10d8216645e2430f8d7a1c620c4c1890ba607ca179c5d103e50a9e24f88d1048e37cc199813d071507ce15380ef03e6175c17986c303890bce2eb874f093e04cc09e8269083a18b20f9c2f301de07ca179c5d7054f03bc15386c104f50a9e0c480ef04ba0caa13dcbc30b462f1a0f9c6bf035107165948b2c831303bc0c441ab9746168c5d241a9a8ae2f520c4c6bf0d822f22077c1ab0ba606245b480ef035206ac2e8811d078653ea0d5c18901de06ac0d4873304f607cc3a888911132203441385d705e60a9c62581c517190bce3998751112e1fb41798b8d16260c3c11b8d730d92368423c8da6861f48dc2eb8a0b026604f4a27824927b90bce2eb82a78e661d4444c88270b4629945bb83e715e507ce13d80ef03e509ee0c4837103122da45b181a9028200f42d383d6835706242ed85d906e106a60c481a90ba64f7a0d4c73303521d4444c8827031203bc0d5827b14fa2e4c6cd81f923ae2c62150c1f90db909ee36693df171a175c2d194ca838b0e7c86082a7079506ae0c485db27bd06a61f5818981de1ccc0d481c50312091c12e849f09ce04cc09e8269083a06ac3a8889111322034413942f05e630da0d5c25d082632120c4c1c50ba607140d482a101de09ec18785d7074a1ccc3a8888f1006224440683151a9a312c18c839f0d5e43044538341142e06240d587f30b3218fa18ac1f910c20e7c2d18c36861f09ec07781c503520c541d283f3061e366c3628da71a9a16642088d6e861f1ccc3a88899104e07e41e8830f05ea100a187c5a31abe104418743a594ca168c53c43158bae071213dc0ef038a07ce64f85d707d107160d480ef0e660f343a8889111322034413827b03e62344123942f038a341461483f3141651442d28133051a0c5466041c581de06a439983cd0ea2224413d81f3101a22644138247285e1b1c0e28c3718b60904179c5a51839071639980ef079a06a413d81f30ea222444068899104e091ca178853038a23441f9831d14165144099828d049209a40e782f3120a16942e48cdc85e703bc1d583f929f5071617981c5186d0bce12388d10ea2226441383f314165144099828d04d2073ca2741f381de06a41e6827b084649cc0f985a31a3a03bc2cc811d1a1d07ce07786cb035249cc1e6827b0846168c6cd81f30b3235da175c16900a7154c3a2805284f712042e8814104ba1ccc3a88899104e225c43887ed112221b493984c31a3a349457381f907a2218417582f3073a0e941cf8809185234ac50586230a2a095411b859d290e18f413d84ef08d220da261d2730e661d4444c882711221f243658d9b163207e41e8886105d20e741cf880918a2172c6d68a0b255e508412a84eb030a16749998d7709921314980901d0e0a407a240c25d14b21b2c53e43cd81de31e41e6825d190a1b1c65782410827169463543e98b4632121e6c0ef18f21b2c65241a98bb606a20e2c5a3189506a62ea80ef0bb20fa41e680ef03521ccc3a8889102762264413880d0d8e091c7bd803f299a50bca4e81fd063e071462d43cd8bb203bc1e683e99a3a168c68243cd81de0f343658d9a879b176407785a308450d7e6a6830f8b3a34f20d4c5d501de176464285a3193d03be18785d3061e06a407785d7230e168ca3c41a98e6612043a88899104e2244406830f06be175c1e6849f09ce091c09e8133285e09a420e81a8879b0d7c187813b093d0d7e18780ef06be174c2d193c886bf0c3c07785d71429069e2d18c4681df1ccc24087511132209c18783e90bae069c1af84c30ba61b0c07787330ea2223c40184790b462cdc5c595c5153103be5198b71166a07e4077435f834e0c3c1f485d70e6612043a88899104e22444068241048e50bc0d4c5d31831069e1af830f09020fa420981a9246e174c18e87330ea22264413889710e21d1423c840f29120da436185a315322e2c12a86250cb21b4402181a70e2106a62ed85d30bae1ccc3a88899104e225c43884790d8628cc5b88a9516ea07e412a862503520f32209c30f07d2176c27343e9861e104c2e985d70d7e1b0c72e83e888270c3c2e98413061e12042ed85d70e661d44448880d0b9a138c35f85170b46311c2948d868a2f1afc2d18a7489c71ccc3a88891101a1afc5318c330a52350a209c35f061e175c1f98411863a48dc3a281e7081e104c95181b9082213642e28543056d12ae2a484aa8903120418785d70ba61d3c361962c8987176c1874481861e175c240849f027a04cc134841d0ba6319a24fc247066e127c3939204893f091c468833703fe1c9c9ed4481861e174c18785d70a6d104e2e681e70e8a0c7420794e127de03741b480a109b50c3e18784c316d10e36345849e861f104c399830f0ea2224444c880d10a6209c27185d111a2091c2e4942f09861af436083ab1a2a30ac18e83f314160e3448241f38e661d4444c88270bee4b541ce83cb10c20ba40f996050902187a271d27309870d7c209811d8bee04740659611090314cc1fc411d8e8a17dc08e82ce87f31d14b1194e725aa17dc08f926f09865b541fc430f89c60d7c209942d048e175424088d12a7a047c96a84c3241a555418780c50149128ea95858a89031744209c35f08260dc424085a716c512060a093df13ae0f5a209c35f0826) (ReplayFast.packedGroup 6 0xc840e8831f049a01c400683b10e461c9c039826d08220f8c1da80870422003c2b7407186ea0cd4391869f040601c423d875e84070dd42a14179808a0194030869f000e05e409981d082f30ec43a2817882ff523c1a44179808a04ac197806500c21a7c17e855e8257011403280610d3e001c1ba83b106720ccc3948723064215dc0e8858907c601c434f830a80cb006c01680c1019e106caf988d1090e1a84219848080c30ec43a4837500c2019419a833300aa0e1c0bc802f045215a434187070dd603f2032c3b10e920194108804080cb019439383e307be1c1c1c5406187621d24003837502fe04ac19a805502f2090c114822300c104ae1ba800702fe0ec4394872706420c74032832f0d420a9c125864502a204acaac84a505860d2410142c387621d2418a80fd0ebd080e39380650d421914aac84a910b646fc2b492c704220dc447d8a310d8629520bfc33300ca11cc3504179865e04640998260800f253c1ba83b124b2001c2b28375008a05fc34f93b702f20ce4aa1833511d64e04393832104061cfc2b382d5048e49c4a47832b05861a7c2ac42d586ea23ac19a85670d3e14ec2b04203a7024edc34f82d50496091ca47820308ca49c419583db0587145483a8cf1124e2efa101c69f0c8d05e6003817f0aca01141d882c300aa0cbc16c813304063ef41e3817884070dd41d8823f13ca00b49788453043a161c10142d9865e015409982d5048e3ef41e342d5885a11da161c69f0a760dd419982b311d61c9c17d864b0826100c1a383e882ff001c2b2837507621d2416183392a860cd442d872705aa19fc03282d90a0605fc0c181872db90b561ba8339066a0ec442d86a10496091c7de84bb258e08440c142c3800e15941d8850b0c4e0b5402a832f0486091c7de82c285ab0ec41ba83330a16011409e82d508aa10bc0ee8df308350b5600383b106ea1d2428583330e520b5431386870aee0ccc394857507bd142e02285650d42003421685650a760dd41f542b386663fd418f916282f3523c1ae845a800f01142b2853b06ea0acc19c81790d3e4c34a85800708272b4456d85a315a90f6e34f851282f30dd415983350e461ca419c80450aca142c123841b02f2577c136417987620dd415983350e4e0ce42b280450e46142c12582470836077422a857308265564a20853b097613fc0bc8211011105e61ed810902f20b9496c450b8a761a842168536856701142b2837505661a7c09e850b261a542c17d80270836159402282b306ea04f4285869f261a542c17d832f02660f1c1d845138a760fa2285c69f06ea0ec419988eb0e521c8c39381dd201e542c17d864b07da15e217dc53b085a003417d850b21250ace02285650a760dd41d88133027a0acc19785810836091c289458184c2053c289c6a10a260032159c13d06660c7c2c0820d01220234159841a8b030ccc39483b10e9211542bcc3e30aef05942c745758e921d742c440078a16001a2b9c45500c915be2b783350e521c8c2c4456f82ca162a2b4c74904ce1a1a2b3c403068d15962b2830986120ec4182841b008115961ba83e304220ec4af9804085ab0b543c94563861201022b0c4750019157e1fc800c8ab72d5c12a8b24879f504ca5c83ce8a2721e49488474853718a414d450d8c5e0b0a269c2430c4e0b0a234ceb91b8211a4730800109a606b475b42c3a7ca0b0c01a44d39d8611a476244bd897a272a23bc69d0a76120223ac47708ea11c471144779c3211dc849449d89a61c5424e87108a171434285851315d1143658a850d15c10e861ba820907410ec602283b0826b100c04983ef0269156629d83ea8437086c4e4454fa20a4e0c48a4351ab360d444f54545a37e465a2a1c3e9001904d60ee81348a6f0fac006452991fe15aa292cf5f13d61a7228bcf6f09c5145654886cf159d13be88286651229040e081956885bf0b7c14b44e38d6a1adc0498074899351dc9c183ed28d5108e95185510019086e403821a8093108c02442a580aa441c39582a50c560932262c98d12f6251448188bb1cb62602209c6450911008e0118412892312441ef44c3950e358462e83851b291226a6c8432870f216c1c3447386ea0ce409e8333063e11ca04bc491012e0f6a240c073001903fe27a8348810311642a84049867201240b8808101fe0f8a239c4f3054e105c20d820c864b4bc48848324812f060404b929c88cb093c1f782430865108e3a0896c882737fc6fd84651bf9104621684d9056d008e011847308da4042011c0232031100e02b805906710fe67598ee087d741dc707847320d50dc62a783711ff638321f4ce0f20ee11b483743e78e4e0ffa1e6c7270c6218cc09ac13506690ec61d883750a1e253c17990ed01fe0ce409e8080878729fc62a8bfd070a36321d8c8c5198d0eae24483a586924fc41f1438b8d0e575c42d872906650dc67b384651c110d0628085cd0c150cae16c86fc862b09b43ae95d685e70dd410a849100490bc65ce82a71b7900266728009199d07ce17a82f11525062668685991a0103be0778189126e03bc0c48bf103e6175c17941f381de06245f8831505e605040f989d70b4e2efa18ac18901de2fe43658bca861f0624077893701de06245f885d905e7168c5eb41f38b3a2f8a0c4c1f30ba603bc18781f3023a0bcc0c481f301de0c54a3d80ef03e6)) (q (ReplayFast.packedGroup 6 0x19321d6cdbb1b0a317c6b18db7180e0eb42a3842e875b2a2462f80e5180e0eb46cb442b995210ac07c446b8e4e0774214864c834b07a40d283fe83873134650839f17e5023e0e1808e826b495409a43ff8dca0ffc1164467981e311c0fc8a4088cb310c6278595187511866bd8d590b2a367a0d6c00d038606b222dcd290d8e36da215cc55073e2ff20d6c6971d32116c7ca81ad1faa05c4215847488b729c42cb8a6888af1ae435986f726fd114e50d88d712be246c4d18e5b13c1110e3a2839701fe037221ec55709c900067308ebb000110be18c881306ad10ae7b183f888330e3c3ac86ba869303b41a3834908271c7c4f140af969a29345d98c7d1926304c64c80af196110464688248881317f41e241eb947a2fac6008c05012a126c74d41e9a1a245bc3b04069852e44a4034406581ca0192010c0210e3e0fa40f4961b0d6a07543b241e98042007c37b86f5052e12cc35c41a3834607a40f5876283ab44a416e83c500660752203c6cf0d9234d2118c43102361dfc1bb404f93fe013c11843af83ca1ae435a8021075d100e3b083ffa5761d7a1f5c2d529310b3e90d8dcc81331ca4391809907de172425995af01b20b3a1f4c75726061aca0adc4b32b5e056a15fc4930abd0246271809100ea0afc01a43e78b721d7a0aec6e502ba0d1c388871f2a8e278a0e5c3bf03950f6e372852f0a420f1c4f1871f045a578c3af43c7a6fe44a406b83c38c1646120aec347054605721d5d30309661d9406c8ea2874b182c48943a180ea080c395803321fd080e03a803507fa080a1c5cb790b322dfa188c6f30e8600ec1888760870f0b641c385a316e61b246ab42d98d8a0b6436685a316f10dde1bb85990b4630f2029c5ff0e8a014c21e82ce870f36743648b8886e30e7c5f643498dca279c386954700660a8a078c6e50e8a197c07843478dca03c6078875e86730c64311925c8657313418ac5a318710c2e18586c90d9a329a185cb4b0d8a2d1a184d4291a650c0e5a1827105fb035c14c961285f7062c6c7400f801e2e843628b9685bf4e0c7b1870c85b31b343628b8e85ab10ac20c42c3a5e244248f242b38e421c7c1ff42578e520f9a10bc179042e36da031c63504ae018a155c631098109867f996108437086c849846b2111086e2388467214506260c486c70885085e36286cb1a690796afc82b48387070c0f28d5882bb1c7c0ae42038d720b7c35941e5880a102469441c3880e1024684417f8bd207dc04c4135866a1c9c39187290a5204d404c41798d8e1b14694408d863a077412b808c82bb5474359415b8dea1d920a7c08908de129426d412b8c6a0224093c6f5095a1aca089c461091d03fe3a286f51bd503e61e18d58812717fc93382ab2bfe12c435581dd28250236393806303b901c64d389c113e616544e840659ac6301c5448d97070a317a031c4a90d71018615185910919012602486c90d8e1b145b2404980922e543678d2680931b2c3668b6a801f1b243668db680070dd40248002800f4bc42c740038742000c10a800706ea56141d8400780060dd41d88007001e01c41f182170081003e184800780060dd41d89259001e001c2e98247070e1a84030950b0ba210b4031406186ea0ec40019259001e001c12386a10ba60c0c2e8842d001a0fac29f84f92405003e00183750672001c2e9800f07c6070c15d400f8006001c2e98375076249642e8800f11a2083a007c3750d4210b41598062800f106c1ba8003041e0ec2001c375076249641ba83b1000648fc0f2800f047e091c00388070436024c34e4007800648fc0078247047e001c1d8874d0636079403292a300c2024c4f44061811a0182049c31b29ae0572032c5d7000d018604980c1019e121c26d400f824e000e003800300c201c41d8800f093a0dd41f180650e7e010429880f709b501961d8800700060dd403083dd00e2044c4ad40618612000e0078045000e0dd41d8800300e2018439f80f900ca0ce419a87230e4e159c26d805103ba114c34f864725ee028404440f989ea0e92032c69f06ea019402a873f00e203e41f692210486083207cc37509b61584123854480cb1a7c038837507620ccc393831f0ace191c09e820d001a114c1d2847480c3000c038800f06ea0ec422a806106720cd4190856702a20192038c091011a0adc20d40618762003c022837500c2015419784d3244201961d5806480c30dd41d580708007003c022800706ea03fc095800306720cd48df83210ace136c1fa815100c9000e0038045001e03fc09580030e7e01848df805501f2136a095c01b011a024c20d84db11a2488207cc3ed2442116c123948e80c31cfc1ba83b106661c8c18f8567027a0834229834909b603e40444003801e0114003837507621d2422b834900e246fc02a832f00c208fc123850d2546000a030c32f00aa46fc22b83490e92018411d848904ce098426d85530afe4474081818080e30dd4199856709e601963508560801f0114003837507620194007807107c60f742b781138eba056c25a4071808a0194007856307610186197814f054a1cac089836a801f0114032806106ea0ec434f812b001e01641258245001a01cc0bf8202801f011403280610d3e001c1ba83b102f20cd419081d100e2003c101c3e321e615ba007c04500ca018434f812b06ea05e40039543066a) (q (ReplayFast.packedGroup 6 0x173419980550c520e8408181168707360c6d485951ac1040e4f5875907ba040c1ef42f185e20004118838301061b9409e849d06650e0e178838b03aa0e0a178c38b05e2075400084cb027a04cc0388249198e0bbc205c2430815132e2e684070b9a0be401781ae87b71b3c63d42f987b62a743678ae885e3075417882f907160bc40ea82310a16132c140451581de30146588515150d132e31486e50a6a049c2f48107099653e4388918122724bf494e450b83aa0e2c2ee42f183aa0e2c1c1838b0462000409e813309220e8407782f0874357ec03183a102a257f2248c4070716075425d438b8282000214bc75b0c3d07560ea8001027a0a5c7b7824d04520e2c2e983e993c64f7a1c5c1d507d10a5e118833283ab08c400081d508360ccc02a8243000604cc10a80250a1e102c24883b5076e523cb5941d58ba6075424241f383e629a20eac5c90c5200040a082310666115c28589e303aa0a5c1c591848a17142c20344e589ca2d32285c00104620ccc3148457026657ec09e814107421cb41a484b5896a1d444478803005e13e65a58b391732571459744b589321d44448881f005e1b3c68a8d0714b64ffc615434b952a166454b434987b60c9a118c00106620d2c1a482f7027a0504099823105b2173427c42d985b2003a118c0490a6e08c43ce42ed9b3e29fc0fc8ca8846303bc73986e500ea1ad413f811b00260bb411843498696000419882f70691025612a849b012a3a0a1a4c175027a04cc2e483e90ba6020c73986e50a6a01d41a486b52b26075434e91850a6656bc24743e98ba601221a5c00106620bdc1f480010662050425a850b0696331a285c00106620fa40a084b5026604f4a9e80710a2d12d603785e925e61a7c20e84bb080d0fa6000833105ee174c2e483e9096a1216077947e87d300042e98173028204cc198806f070f172431485e925e60b3c34f8415090a0fa430f400180020cd21c1c387001d017e2ca8bf4805f0e0c36486c7164e2ccc00b8b3c803f2c8435f8b1c8003142c1ba808306ea0004017850b0a6a0cdc372849d003e16e48c2875f2252017a29bc285162e2c042ca8af68a6b1b9496486b30e3e0692285c0010b9a142a28bc40b198d142e00085c9005e145c2e5850b28fd102e124840a8a171b9431489eb122a0a5c257850a8a5f2fd46d28771189d14a60778b210d862a7a290ca9f0d9e2baa28bc37501de1b9431489eb122a12bc2e582970a17031ca7c86e70d2a14f214bd37f2a7a0a5a017c0010b9a00ba282c69f25e500be01784068a071654689402f800217242e584ba8043200c282400186ea0004017802105f30be427cc08307871b94083869d0a561c44aa291810c16461416b8ea2820f1b944f3870d2a8a4604083936907850be604180d78dca0d1c38f89e30d6607548c284fd2606182c01980d7052d00861ba8001005e0084041c0ef0f3500862e983470e3e00844f18f6f066d00be00084f9005e020c2eb8281998e02be34a94a705f1020e27c8001005e0dd407780af0a06020c285828114ba1b04543428181de0a02285cc2d0d823172140c2ed0a160a043bf86c1179d142e2858c04805f0dd437281270c524bcc2f489eb122a436ca7c871127460a5c8c092fd005e058c0bd44f98ba613e228ac50b18b913e600084f906ea12d4a3f45139782165c5f3450b9b2a056c6dc45098a661a5438a91e9294e4604b5984e88a07139454f44f986ea03bc2e984b58dca24544f5862903aa4614ad7864d26fe0e2e30b94f8800300040078001071601242eb82d985b20cea1c5c5d3009200061ba833700020e2c2eb84b509e713cc032cd9700ca524c6d544f389e61b245a644f3898e1b24272cb3117362cec51b815b170d12d611b80ef07c218a422b84990ea2224440f84b516821b246488ca1217a325a25ac3e10ea2226441388970fda224440f84ad096a139427984f503f242f48eb8b7e89eb2e3c0e18d5089e72fa45c28d731b1d139657f8b0b217a2c521c5c38b080d131e3648a9e89830bd482a438b86ea03bc1c584bb835e12b63648012871718a422b828701364b34ab089d52a760eca04dc645263900061ba800100df03bc5ce4001866e174c1ba862908ae1744061872b0e5a026c03792cd000209d62e9840683e7351c5ed8d5d15ee30ec0adc18b0ee101be20a815b076500062e986452b2605dc2e89441261a08dc1ba8751112e1fb43bd800100de07cc13a82b9990e16646484275864e09f4176838a83e70f6c36486c703e609f2000c4632b261744306830d02f6123c15c93090a12185c01881632dd607243b286d1095a000413a84b5149509d675c83811b820c9c26382751da63edc44e8f86896b28ec5408a351ae628aa000c00114de166453344ad8d921b1c38181f383e62cf20bbc1770c3a123a0adc1d502b5127611d851689132cac12a8b82880f101c5b686c717410f6e36486c715250f1e29a937e824f1b94121862913d60f6c09383c687b705741ed89e329f24dfa0cdc3bf0335121e97883fd05551206379809087ef18bc37992a128020fdc2ae44098de655cc01d94bd0516102223dc3110bdd11de0fc8a4286e30dc462340d993fa1afc9ec409d863a4abc13880d91fe6027223acd630d7a3582239c31924490d5e3be835687731d1c1dc43ad8d8a0eb2238cc3b189e168460f442f859e) (ReplayFast.packedGroup 6 0xdda0c4c6e5048e18a448a82ef28660ec412b8f7a8177000402b85c9002602ec0d7818908c1017e02f8bda831317240c441af8026000402b85c9017604b209acbd50d8a2f6205dc8d1048e02142f492f30d3e109420a81e503fe0a3c09981ce80af004c0008057017603b409a846103131b140d7405f80be2f9a0a7c6c51b2d04d605d80010026015c076812d86761b1469f40ed810a177205dc0570026000437285dd017604b412b80ed0d3a14ac38882ff07fe1c7c4f186b3055a564c2678333029e0cda076c247122a133c2f44085848e1e542f4407d91a2091c31485e925e60ebc34f828f039e109420a813303fd015e0008057004b23ac012405780fa015c0098085026a000412b80ec826b0eb407a40a383e63222042c07d00ae174c042407d800201f405140258006085401283750a1e0ed41db821d028a17ec30f412b8a92532203ec8eb026a1c8c00182f306ea01fc03e812b03b904d6475800305e600941ba850f05ee01fc03e8219066a0ab437a813309c5028e02b80010ba6004c051813504ae07dc13c8188826b015c2e9801301da04d40fbc44502c31b2c3628bcc826b03b405180570ba609e40fb40ed80ae00042e980130dca0584006869d085a0b7c07689e70e1a04d41fc42798d961b141188c7b002e34b20fbc0570002174c009818902c20b8209ac3072b860a8a051c0570002174c00981f704ae04d405142578e4e1c8c1ff828b13c507de02b80010ba6004c051813502c200342d2852282c31b942e985330e220bfc1ff871f13c61acc156959307560cdc19983ef029f05d424741358d961b1461540a39866166461f40578002174c00982470c520ebc145828f00ae000c04cc3750a35015e12392f30bd2234402b872306420ffc03cc1cf0d3d015e12385e911a2174c7bd833300ae04cc0b98387039e07dc03c4013808a172c04c8723062e000412e85d10026040c04680a301ea038c5f38beb180228f42a588f90c4644ca071c0f902060b6419c810301c503e60818aad05e22c3207acd8d163a29fc6d88bfd02b632a2051c10318b22af45d48a451826315412a81f9067e1b141ce822d18bd023616a8c4e8027026439485d10026023405180f501f242e42ce892b07f64c7207cc0a307c21d442ce889101f2203409a40f582c203d40a7859d1449053e0c5859d065a2b1207ac59d15f1028e2ce80f4811b0234051814e811b0f840468aa68133172c000825d0ba2026412b804504f20cbc36585d7179d0cbe16a810306320b64178832f067329345388a830a960d5cae2432f82060b5416c80e383160cb465680e319250cb60fc876a85e32c7c5808a2d01c7188c07142d9863236445398c99161a09541cf81f9067d0b566518d8b162e29ec0c5852e84f31b2c2eb8c2c84af363458e8c5514fe36c45fe818b228e1dc465440998026011404c42318d961a8a04cc5d10132053c2ce85d70d962f120b0c59d1549053e36585d7178d02661f0809901461d44448880d0b3a03d407c81358d9604d42eb8c70826b005c357818b14d903e66b28017191503d62eb86cb1845028e1f080a3063203d407c8c9d1492323431182550a961c744b0877d0ae20d0a07cc39f002e1d4453b889103161a2207acc95002e3622051c6cb0bae309204cc08d0b3a2b1451282a1156902365818ab715f62c44a21854b0671004e000825d0ba201140094083876a0edc1a9933c8027004c046808317d90236046859d191e30fc00b8d74811b326c6cc8017188d020e2ce8bde80272bf42ce8b0e80030004391808d0106106c0518099008a1734009837504da0e7407c86cd16f62e1c5988b3b146e2e0407a8b908207040c5f387351801040e39b87391afd03e66cf8d7b1b1a178407c40f58bc20e12075d50b0a6d004e051808d00260114041c0eb011a020a075c099011a000407585d705b2028e2e98099813202349ef4099811a00040758048811b0004190831f0e460264001841b081a073c081832d0496054413683b5076e03d42e985cd011a0e9406480a3029d03d600080990006106c2068b6902060004196832f01321c8c20d826d09ba0edc1da832102a2000c3938457025627ac258875d01ea04d42ee40f58836051407a410380020c8404c8003063e106c0e793288133000404c81030496174c0b080ef0bae0a045ce4161abf60232081c321063e1c9c391864d0852105c0ee91090196174c2e68160813300043948723201e0c8404c8103046203bc03782570bba09e40b196eb06c509e61978cc7081a580c49f88d712be0a740db425786421c9c39185cb04f2114ca1a815105aa095c26493470ebd08c6081809900020c8439380eb2bf6115c0a884b1046212ec27942318002040c0eac32f065a04d2081c09900021c9c08181d500de08a61778cc683ab03bc393864d05aa172c229417f81de101a081c321063e1c9c391872901d64bcc2f4817f084a1a7a04cc485013200042e4872701d6115c2e8840706920f8425a40998002121439380990bd10006000823103aa0bc4001833300aa040c1c585d70b9a0f1c093824d0452278c1eec79b00270cec3668012824f049c057438b82060bc411880010666015420d838b1ede093411483e88743505c6a6438b80aa000c099840a820707541c582d909220e2c000823105e20ccc0ea85cd078e040c25d8b9c8207)))) (q (q (ReplayFast.packedGroup 6 0x25e17a877911cd021622a86f313b618bc3a281470af6504c12f824b08d501f607786f306220524901807d157e169c563407d8de6480c1f889eb04fe01f455385a7154101f63998751112220348608ab70b4e2ac2032c4550de64c12007c065001e03946dd8c0718be2a245918cb304aa1cdc3b883190316365c2e48675067d003e032800f00fa06bc06c800f00fa01942e680850d8a03d203ec06502f201f46de4065801e03bc032809701c6174c2e680850bae03f46558bb11822329c64b8c8702231cbca218623095503f623e87330ea22244447880d10060cacae286af05f62a02071c09700ca03bc03e80bb017b2ec46088279194d02ee05d87330ea226ac36d95c504f236ba05dc16117f5025e0328acb15762aac51580970ba6173458a87891615025e03280ef00fa08c458d406581de003c0328097017602142eb86c5190502ee04b80ef00fa020a04bc09700ca03bc00780bb010a0bd436284390ea2226441383cb07a20dc423381f9073e28e205dc09701de02c403ec00f0002014c03e40b18d8e1b1436c80ab9a46005c5e4409781de003c04b86c7158202143628ac8812f0194077800f012e173404286c515722aa45828b0f0f12289a04bc00100a603bc007807d0049019600780ef00021d142b6860d24064b542fb85c90ba61bdc93781a300fa03140e481ed0d320c4c13b89cd004a0194041c6c70d8a31d2032c2f51e4241647c49053022216bc2f58ff90299009636386a2801f01bc007802500ca03946dd8c0718be2c8c65986750f09019601284c7080e1b242e684e4804b01942e6800f004a020c04b80ab19560c2c6438bb1192e292c608944303160c64448880d103e0e24997827f093249c2055c47d0e661d4444788991006209c27c84f51aa2475c1cf8476812f175c032c00f004a020c000804900ca026404b837e81332cbc3678bcc812f1ccc02b81c3073e0c52041cacb15762c5455582a114550096041800f004a1b242eb81c511ce22644138097168a168c59f409785ea0f441e5839f166e07e45174083805e009600786c9004901962a686292bf60faca0981d50bd100965478a2115162a341508a98801f09d400092d5073a00940da800f0ba6015e3a8888f1132200c41384f91aa20f6a012c00f0ba600ba007c5d305f10006000800f004a256c40486e903e200ec1e295f3010500ee06382ff05ba09dc15b84d70e21009602b803b0002009406c862f0de63e2c10b4025812e00940078099000100ee000800f00ae025c0328003015603643a186f3084e00ec3b084fd076e182a032c001001e015c04b802500ca02643628460813302ac663402580ae000400780250311025e02b80010ba602646de40578002003c058809700ae04b2058d5cb01560ec407780698de601a41a89402812f000400780970132174c001927301571a2cae540998ba61d0c31786f30076109c2e494bd029602f204bc40901dd015e0008057004b1d0c31786f3084e1ad4acd86870b96175c2c8400f8002003c001841b004a256c40486e90d1e07c41684025804a36cc0008743001e00940f4841b0006189c34581fb06ea09b4af08d67089608340ee82430469009600780010e861bcc01d87612a7e02ac001837500fe084404b401393d62454345959b1445003e0128001001e256c40486e903e20f1416b8013198e1a3c38740139012256c3a181a51ebe03bcb01821f073a177c2fa842b0d7e130c49b400f80de004c012800100be1d0c31786f3062211ec34380690d16003a034c4ef0d41017e2568d3e80270004009806e804b0004012895b10121ba4b0181f100be000c1da868f06a61c4c1e981b12baa0f34227940080bf0094000880912b607c41e280db0ba2194a012c025173a015c012c0010e8618bcaf28069044a0c7c21f4013807617f437994bd078a0b74ab940018002017c4758013060a020c37780248107020c1ba80b0804b0dd407e4013804a026400980d8804b009404c80bb09da004c05d802506be168c1d0409980be000c04c8000804b0004012805f8176004c00080ef03e6056c02f8001002602ec0f9815b01de04842e680a3011a085423082190632038a10cc595188508560008013017607cc0ad8281024303bc10a846502420e7c6f042158482331a0adc0ef0206174c2e48d4103fe1454a1480ef0206350405181ff0a2a091ca9e84b9048209ac289815b042a08646bf859719e9086618c8625073621cc402885d2b8a32641418a4c842b31646218c45183e095424d84050876404ca79901682b730b452e8d2f18fa056c68b41ff81de2c8458f8aad157a28b45668b0d0c4a0c640c5871d10261aba0f9c01301de000406c80f9035f234424f813d026609a43c581d081f303bc6de40bb808a00042e585d10bae02ec009825d011a03e4a14851481eb03d462a40f9957a03e458e418984ba036208dc26b261a574a05dc01300af011407740138002004c02b85c9017639cc3728047031207cc1ce8083023611940908bfd0d962f3a090c103063204840d781f78d96140c69041af8d963422090cb1d1b620bb40908ca88237000405d8e730dca015c0f98013008e06242e481af023610c2041c0830005046e1ce8cc706760a141b780830236005c43086cb03f2346a010c7510d96223c0108d0283e71b941169007230906be00980570b92) (q (ReplayFast.packedGroup 6 0x3842f285b2809b2b142cc8ac280830c9c364834a807f0004505831d0d321904121804d0e5600fc17e90c5224900fe0009237063a1a640a18a0b04861904026872b00a6550c05c86450d3e177401f804102f5014e9a4952b0729013634c800114161c8404d804d0bb9014611586c9091251942db404d8002550c50586990c8a1a7c18e923716d200fc020817b26920e641ca8293077e1d6c022c1450c3d010603f848b04c2187c01085fb13d60a4c06e403f840a084c0bb8591053500be1ca81930ec5002688392f4800300042e78008804f2f3c12a8d2e80431bdc37a80dc8013000400485db004100961e783368043525c09d820906ea281419083e307be04fc02882b0802f005c68386cf16f1005e36486c716bd002600085db005e0024187803a8013002400085d90baa00bc2ed8041002e00946f081031a82008423284610d9634bc5e7862308e65712012c6e50e8a009c12c402195d61b2c58e40178002176c020802f0bb2175400b8baf0ea2224464186cb0099005e00085db005e17542ec8041007e009402280ab04f61ccc1cf80170042168c68d40458002176c01785d50bb2010401f80250d9606a436580172b29009635486cb004900fe022803f15462b945718add02222b7a01fc6cb00a62c3a017c009000204ec0178f7b048e1c8c18f8257010e07f415a82ff0e0e100a017c001001217542ed802f061e51fa017c0f101ad002600085db005e002410b402f8002176c004803f0c4e36f43a1802e807f00042ed8009042e0024000813b080e3dec123803f0e4e029a004c0010bb60022029c5a315e10026077800900831d0c317802f8de60c440688686801300bc0208008809b2eac63b8c7318de302418c812a808b2acc2d18ab6804b069c61940098012009405e40418012009405d402f800204ec0778041008a0be4017837e808b000409d80ef00820be401780990e66015c1cf8c2b0d9e2ce2020c247007e141201dd4291b69009e1ff80670ebd00960588082801308c40128b1a8007146c34f802680030004001803b00a6002201dc1e72be601041ba80c503a500260018001001203bc022895b10121ba423c8609078a00ec3cd40458006002407780450bae028c02d8515009a02bc35f80f4809b00240778001008a175c0518003023a0234026805d0b42003202ec1e7054e234424f8247027a04cc0b4826909b2138415d851f0b15016e0778b1f155a2c3439b854903fd013607785290a2a1b0c27240458006000408e85dd001203bc0018001023a1d142a68141201e011406580cd030e0a744af893f11ae0f140db4045800205044e5800901de011418480f4808b016c32183ea8013000c000874507fe096400482dd1ebd002600180010e8a0ffc12c86e500120b5c16e89eb13ce1c44295869c80131d141a383ff04b21b9401d40038012000c022804d27ee2294000800900060134228804506ea4fdc02e874504da02241db852d00fe0844af0848f07c6110420f821d0ad21bcc6d9404d8002002400180450bae1d14475800f0b9a0dd408d826d073a0edc1da81d9009a1a643a281a300c601940498c0715122c8c6cb84371b75024e23e80931502249c51540938126025c49385a31b45025e2d18b1480cb315c55d8927174d018e34c87450346025c031806501ca1b145fe40e581ca1b1453f40e58d3203946d28d9103160e143078fa481cb1a6407282551eea062c0a78d8c81cb1b1458e406580ca3572031c69900c6039436281a881cb039449386c52b2903962d186c5161d018e34c8062812f025c4758c59157a2ea462782552042183c30a90231f5e08440974097812e06ac2d18c48812f2acc61a892717450136022800900021d14475837504da0ed400183b703b2173420e8097009a364c125820d0c5652dc1fa84a52426038e03f848e812735146ad8af5086e2f62032ca6917b62bdc21b8d4680c704d403186c514c5018e3628d5315e210dc6a1404d8012000c022841d0b9a0004475800f0bae18a407685e900c6092c0ee83ce808b0024000804d008a019203ec4352c3e0cda032c00308a2019483d85dc80cb17dc00781870b1501160228008809b000400488eb00ca1a64022800f00061d141ba807d01fe181c26f846f0ebe1474246804d092901f63a2837b011201fc108849729ea10d40c140658012000c0008065012e0e34475804500fa024c2ee4097863e090c17b40938e8a154c2ff92670ec60b9437e84df09fe164a03ec0030e8a18a42ee85530bfe504c3b1831f0642043c04981cf049617a2032d2d5001e2344b01400fa5aa0edc90182e5000605141ea820e80130004007809700ca01f40048c0718be2a2465985d31b560cb40c585cd1b2d0026000800f00ca175c9fb807d01de1bcc901800880cb003c0008065012f025c042c0ef01b10196007800101f2189c3a286f306222454032868680fb003c000807d010a036404bc62f0de60c44a08408580fa0214007809727ee174c2eb86bd2d95025e03e8dbd010b003c313807d00021d14379831124060fc44f589150d0e09fc032808505ba0f14062831301c6131cad4854d18da18b423882f50efd01f600780010e8a03bc31786f324060c443439411029227ac48a806500fa02141ce82dd078a0314189809701c656a42a68c6c81c7091c32684d12a11025e04b85d70c59) (ReplayFast.packedGroup 6 0x4bc434386f900a60b6c01780dd0eba0dca02ec0010016011418e87430076016c194802b097e1444144959b246e44340ba8133027a00d413392f10d061a84247826f24020aea015c31d246e00ac09c835a80b7091c313825d022e10ba01dc0010016011403680ef063a3dec01d405387061afc23040458016000418e80450a220144019c4f100020c74288959b0e8648dc0cc8133027a099c39590ff00664bc498c830280a31d0c000831d246e087c31380410e5606641108d370bd20c0a022c00b0e860004505804508f220244ad86e929c200fc0799122808b0004020803f044a0114013c31d004e2d0a022c7430de603440f74041800213ac3a1831d0c4e090c39580230de617bc009806880472d0c17e90c48017000418e923700160fcc0118511028204cc1948291006a03bc02085dd00a2014c02d869d001a0b7c0479089008a423ca2c83a7264d016e28882890a660984138839500ae0dcc30f80dd02e2111c24740578eb61d740854053a8e610b425f83ed0a66098413883950eb21d6c388861f0a0e06fa028c1410bba04cc1f9831d246e091c13484110c924434217817300a21c2c130861f0bf606e2028d509014a13540de87570c3d010601181410016000418e8511052203bc19483f3246e04cc01a82892b36010434c801f08ea014c02881f708b5014634c8141063a144491b809d077e0e3c02881ad028a123424b844700fe0372029cfef2bee17e46fb4051877e050418e9237085a12fc1f681450eb612540b8861e8083091c1348411082a029a011c00b0046000418e8f7b00020104077803a808b35a421d8d9128fa36e2020c291082602ca011c0230bba008c000831d00163dec34c80f9063a3dec50583f3246e0a444b780b52c2606841de8031125a0104006845d008a063c83e93eb00e501167f780fb00e501060a2848d00c200f6b7686b68047000400580f914160fcc2e8831d1ef60a444b780b527e60ef4011889b20fa05ea011c2b7002b3fbc2c2817a801700540a085dd002a0504000831d0a22002c011830300660894886953d02e605d421a803d0d3a003422e83f8807b14cc0f1861e8047000418e80150a2204f4099800b246e1b9414a829300ea014401a86b3230255140e6913907fa09c429c82970729005600a85d10045005600a85dc804f0bf406a4023808201140008a0b28824c34005831d246e00f48c0954500a6449425b80d50342090c28491272916117c8768393077a076c031802700e61c1c0114027998a2f045ae8cf519be025467c40238046016c02b802680b72e6c12a8b3080af07ac12a8d5d0b2e35fa029c001007a5514505930d246e1b9402d822f05ce14e4109870d00a63fac1c780570a122454882805d00c7295c51e80631505017623483811782095467a403d94160c740289125007a0e4cb09803f077a076c862804c807b282c18e9125246e0894891829905fa035406386f10a124914388861d00a500560208001063a00548c0805d007a0e62031c25500450176000800b0ba200548c095450c16282c112948b0dca041cb0d8feb018615aa00ac00100820c7400a83992c2600f601f81a100620ecca3f40158002002c2e88a0b063a089400a912505320bf406a80c701b61bc401e9540802b000491b85d114161b9403589e705261c441df8014808300045059543001648dc07783e10dca016c14980410bba01441749545045e0b9c9d1853900a61c341ce8feb28c6015c2848c6480af0d74089869c80830004077800b0dca016c1498a0b246e17440358107077e010402b87112a8a3fac305875f0e424c7202bc3532175010600580ef00021744035839d0dca0f843a88899104e01048ab87108083041c372805b00d60efc1498040808b0114290404d8e2a1c443209500808b000400580ef07c21b9402285dd00a2016c02b804c80b727ac01f405785d2550c505829305ce4e8c3a88899104e27bc029d2af27e605ea028c6e513ce1c440de85270a66185c29281cb2309011637285d1020e01ac1df83bd00821c44aa2860b0ebe586c39089d50ad501065059237002b0d4c34e82870c8a15aa005c001002a002c2034017827a04cc91b8295008200d2005c31d0a22566c054813d02660504186923701de0a5401a83e505f201041988f6f002e4034820800b2a160b041f6817121be059c8378fc520ee08f479640178c7608dc186869f0c8a118c02883e10ea2225c3f68053002e02642cc804516fd014e17a903d1d1609f407086c71059010691b8133027a01d488681751bee1a6434f84150c990056024801516d100fe18e83992c26035200ac03f002a177201fc015007e18a43238001063a0a1c210872b0a9e1cb45058237080e0be485d8751112e1fb429d830d008202640228b8f16fe166c5ad40458d9e35cc696404185ea08ac36484c1209e09f4236855a802b00fc314864700020c7491b85d100821c844da80c3059e0e5c35981230dea0e5400a83bf0eba0112020c0012a86174401f86291416090c18e872b0e5a014c020840680a718a432387590eb627ac48a838f049e436c092816d0c3d01065059441046e0df4957818527e60104028c2b90d921b1c59e404180820c3402880170b3234443678b7e80a31d4444b87ed1122207c17a822b00a21b247908ed51d22411c13e84890116519408682cd067a))) (q (ReplayFast.packedGroup 6 0x4647b7872b054a18a408a400f80161d14000831d246e4b542fb83bf001e0fcc2e48017023e0e642fb92d524061d14148828d0026137c97884490cde089a009c4a30b11003e0058001246e003c2e4811d0002002c96a83bf0bee1d1418e80130732005e86293f30b19004e000800b25aa0efc18e8745291248dc2fb838f00260dcc0a284430382187c892943702da4432009c00b000248dc18e800f240644aca0985d32972004c379817e8027002c00092370ba617442fb92d524060c7434f89dd136a162c006807d04360fe4080925680170004069800b0b9e00ac0098017004e008a010c7050212082a00bc0130016000418e801712de06742e68037048a008201bc04f1415005e00585cd002d009e2e5800a802f0004005819b0026005c11d816309d648dc2e4802100aa012c013806b077a00dc017913902f500de37287430b8a05f2017c6e513ce1c441a9869c804f004c024402180020c7491b94af00ea009a00bc001246e282c09e813300ea0664005831d004e0a54010830d002d009e1c986b909c61d64a2540178002282c2e4813d0266566c14a8481002d004e00585cd0026091c013848480571724005402780161734000831d246e002c009825b0c521cac01582930496090c2e585c90942066c01386e500d6008448a838f095e04cc91b95432aae05bc663869506a613a2013c013004e091c20340278026009c005402b87261d644f54027848e172c2e4805e80270004005923714160664099813d0b92004c273826903ca0a340e78cc68027000491b8a0b027a04cc124800b0b920664114801280431b9404840138002282c00585c90332004c0138717198d004e0009237063a282c099813d04922da497985e906a20f6400980788017002c01785d900020c74a60802b006e00840114037847e000409b831d246e25bc06f80b5032e1d6401a807507fa00da017c0210056000418e800b29820d740178693063a065491b85db0dca01ac0838239077a1a741a987112a8a182c259961a805f002c2ed802100020c74005802b298208ec349835d09d617642ae807d00661a64663803d005e000418e839307320d7411d9237049a01d48838061083100f61ae8f6f005f012c01740338c5e1bcc2f7910f280100be34c80448057000418e800b2982091c01785d50bb200aca72402f8016176c01740138c521d0c379801302d500be000831d0016530412384070016000418e94c10bb20084123805e80431754005c0210002002c0178033063a144401e8001246e1b9414a8e1d007704cc09e80348067002c00084e7005e002c2eb85d30502000491b802f0016174c18e80210a221b940838293122a387434a84cd099e1c442f4913921da0cc42208150805f00bc000803b006601b40424033807600bc000831d004200cc288403b805e000418e80210a22002c01d8291007b174c07785d700a500ee0178001063a0084288800b1b660c34acd80010ba657d42eb8331002f005c29b402f8042000418e802f0e86016c028402f8002008400581af063a1444013822506060a4c1988055246e04cc10681d1082e3874254869f005e0efc3ac81d900b900be95782710326459c3b184db08fe0aca013d237026604f40e8824927ba1a7a010c00b00020c7491b8a0b09d600843a180270ba611e44ad86e90bae538416d860b0a02511c1b480c90d0e0034922863128b61542013c0210002002c013806d09ce03bc03680d8804f1d0c0008a0b063a010401f823b06ba0894013862f0e56175c2ae402381de014a010c001005e002c01085d3016e03bc01185d70ba602dc029402f8016000401080230ba6282c91b803f044a17e47b7802700b2012c035810705260efc34e83690a32136a011c001001600842e98a0b063a48dc2738243005e2d0c17e80af00464fcc01d8393077a0da4026913921da05ea01dd1232672036c37894be805f175c015c1070d2a331a010c00b005e06bc0428001001600bc2e981af0d32282c122831d246e0a444b780b52c2600ec0c2839d077a188431a803d00c600ac29b8065046e100403387e91042008415b806905d232b485b8bb28043028426880210d6d01a68ab82b680cf21b440f863d1b3e35ec8ef8d8c80c700f434c82370bae018c2008065998e0764246403dab2600f2031c3e10ea22244436863d067500be0008a0b001600ac017803f0d320d747b780590096174c022c953198d00be017806e8077584c01d81e0805f002c314802f0c8e1a7c00086290286282c18e80450e56018c8629307077e1d8a031d237063a0e641ca8293077e076402e803100ca2454253959301c6070202ec243058605440318e1c808b18a4505831d246e1c8401d8293008a0174018815503b2019448a84a72b26038c06e4065adda018e071802080bb4fcc314864702a2068425481df0566120c0bd4045863a18a401d82932a8648dc1ca8045077e1d640b781d90a322452022c72114160c7491b8395024a1d6470e815080770e4c3ac86b4805f002c2e9802b083a331a015c5d70017000418e92370016011401d851106520a24015802f1012256c16d80570bb900be000831d00161d0c022803b00b60ca401584bf0a22566c91b805d005e121c0cf402f8076017402a800100160114194802b063a1d0c02d85110512566c03680ef246e1a84099819f04ce) (q (ReplayFast.packedGroup 6 0xc92018c001129604cc122823f06da253c3a3831b06c217bc1e0953511a6099c164803a8057000400f894b028200a41238003047e0aa4099831b06da0ee43a386a100560994002842713b21984019872a8057000400f894b028200a4122823f00061d1c18d8031006a01c401540358002007c4a581410e8e0c6c1b683610266000ca2683f702ce0f0401482470d420ee432e86630cca00ce1678019091e076493940318052007c000874706360db41b0894b028204cc001944d07ee091c2e99272805704cc133803b25e2500200fc001063600a40018747005600c40138141026604f400f9248806300a401580050002000c132894f061a0c6c1b683b90e8e1984333872b032200644a5813d24921a2c663834f0ba6255406e80a90c32185c084402b8052000c00087470636009c0a0813d006243fc110835925e200ac155403186364d44946402b8006009c0a0802906ba1a2c663800106da0c6c3a38361004e0504001944d05960fdc2e98b68803f189c0118646800700041b683a900021d1c18d8003003e1a64014887f044600149d38367019a036c0ab825123ca0afa00fc00300021d1c014887f0486007a001c00106da253c3a3831b06c20b2c1b283c1004e04f40b380030d3200a4015823f05860afc47e8250805700043a3831b06da0d940b3813d0282253c186835d251a542c87f85c90a6d000e000874706360db41b2802702ce04f40a082cb129e000c186802b0b9200a412182c301d6090c00087470636190434f8645057a123c06080cf0b9a1502015c00106da000c3a3831b06ca009c0b3813d02820b2c014824300460b0c01592cd09260fe41e4402b804e04f4000836d0e8e0b2c18d802904860b0c0a0802300060d841e0836502ce0ee4320869f0e56123c010801903b22da2014c1d70001009e4a58000804b092415e40238c860b3a010d5fb0405007ea868760801f003c1a3401d8e0e008200cc029005a157200bc533091d0056295848e8027011c1e1401181020032007c6e507ce4b22005c35d049a587c31c804b02ba1a644a9802a800f0314a4a4001800248dc18e800b0e8a003c069813b239a530400883990726065c1de8015026e3dec11f8251026251a42aa92f1000e004c0b7812f013e0adc18393eb0d321544a7a800c802b000491b831d0016003c09d85d50d2600f407380110b9e176c07f84b325920122008c00b001e000418e91cd0baa530409d81950e8a48dc1129121002a04dc7bd8291055a0abc09894690aaa4bc490d80070b1205b40b7860700221bf4010834d0abd0056007800100160c748e685d522425304112813b0e8a48dc00a86930e4a15542ab803d044e09442fc804b003215f40b68016803305ec1038201025e079ca1b94f70055005e0e3838f0ec5005618e91cd02761d1491b872b2256480c89086930c5217e40088207025e579a008c1c7071e1d82007c00b0e8a000418e92370046003c2a985ff00220bac2c492f1058900461f98a0b047e1d1418e9237015a004401a400f8046002c000831d246e007c1cc83932c2614449f983bd0342007400781e70372037415b80a10029003e000831d0046007c28880191ef60214000801f00320c7428883990046584c0058745218a1cac1c983bd27e6003c91b806d002e16340bd812f113603dc0c7401f8046003c005874500020c7491b959b05220a34144802501a60fcc0a08133007603bc08c81bb297225dc978921b0c5616247f9812f04e20e54013910d055e0ab42ee84db0a62372434c950b003d009e0b48006804b00040118289051a0a44007800b0e8a0c7491b8a0b1ef609141578025081e079c9f78031243609442ab8159087a232c01384328063272c2ee836909b5009e7bd85d709790096000831d00463dec14880d30109008e005874500020c7491b8023073200942a9819d004e0bac152910c804f000418e800b0e8a00942a9872b00460e640ce80d3004e03bc3cd923702860922012c00101a60c740118393077a584c1cc800b0e8a48dc288803f27e643145058143004a134c32086430066005e0d0803127e61d1400b80e900fe04ba019c36b06f21632013c001063a008c0058745004e154c39586290cbe17340244027863a48dc288803d007d008e000800b004e1d14a70802301a603bc007879b267203bc14c823303320bbc05f80330d8619a2019d4611ac1008e000800b004e103c91b874529c2079c06e80232b36003c18e829500d61b9407380430ebe00ec505803d04760934128807b006e18bc019857b280100de3a286e50ebe00bc34e9311036605ec2c1848e804f002c3a28001063a009c1c780370aa617fc2e3872b0d624eaa01bc00101a601bc01380370eba566c0058001063a48dc14a80e7007600f4020862f28210106000831d0016039c14a9237004e0ef401b812f01a6003c3a28a0b007a08ec126825100f600ac34c849709264af488d817a80571a7c015403d8c52009201bc00101a601bcacd800b00020c7491b8295006e18bc379850d282204f40a1403780020c7400580e7052a009c3a29237006e1c942ab8227027a050c505869904a2012c0158497092611349c981c1020a05ea015c00d00560fe201bc001063a002c3a280272c421d7a015d2e90ac1009e00092af00161d141c8800b0e8a1d8a011c31d246e4434aa18055044a) (ReplayFast.packedGroup 5 0xed700024f0c000874706da000c91b83bb28ea4434aa183231a624eec0ce8223027a094c9da400380020db44a7831b0006001c0a9815f0012539ca34800b058e0ccc14e80050301002e0a9847902be0db40eb818d249100260008129000f000400183a306360db41dc8747001211e4005894b028204cc09e8333047e0034019800106361d1c1b683b900060e8c00484790016252c0a0813d001a0ccc374895b0bba001c30594470682491427b8422801b1ba44ad8809069e174c02b8617060212fc01680c10d1e1e7c008400b80060024374847900020e8c18d836d07721d1c014835d001613ec2e5800f0d1e0034a2d845928da093400d813d009603740c181050aa1003e374847906da0c6c01c82e30669002e001800908f200a41ae86e912b6000418d836d0772002c30580cf0a0251b4139400b8006002423c802906ba000418d823b0e8e17442ae946f00624a32004c00100060e8c18d836d07721d1c005894b028204cc09e8333048e4e9c11f836106ca0b0c0b3800f002600242e684bf057e1a7424783550e165812004c0010e8e0c6c1b683a3274e0d940b381410bba002415f80150d390026110921b0011004e00087470636174c25f82bf002e1a72007ce730dca00bc9c084e280170064007800b0b92172c1ee400f8002253c001800b003200a43a383a30b924dfc009800e801700640018001129e1d1c18d802904760d7400e801f0aba1cac88380090786002a00fc191000100761ae823b00020c6c3a385d3068e00242e8855c8033000400183a306da1d1c18d802904964e9c12182cb003200740c880710049007600c8001000600a40c885dd024e331a00cc0010e8e0c6c1b68003074600a49d383650596009c0a081670b92008c00c8695282900660018029004e1724000894f06361d1c125836d07464e9c16582430042174c054814100460d940b3816505860ee400e8019287a15441eb401d8c8209241fc84c48033588c3958647003200740de80dc800700041b6894f0636000c00f815302be51a40158035058e0ccc14e80052b0900d6001801f0002054c0af826306da00d4014818d049900d6000831b0006007c0a9894f02be00ac1b6935103ae00140fa829d2b0900ae90185f705a5007e00180010052007c2e4802b129608fc1228141026600ce03882528063006c139402b800600a400f85cb0b9200ac013813d1ede00c425d8052806318bcaf2402b8002000c014801f0b96172418d935100e2096a00fc029000600044a787470636007c4a5823f048e09140a08133055200ac0188265000a109c14f8033057e234c03b4033868a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40242 : (runProg 6 (evenMask 217) (s40242,get4 s40242 0) p40242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h54 h64 h76 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s40242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z7583,(R u1 Z4 1)⟩,⟨(R u76 Z785 76),Z4686,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨Z2440,(R Z6816 u52 52),Z2440,Z2440⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z7780 u52 52),(R Z190 u84 84)⟩,⟨Z1032,Z5048,Z1032,Z1032⟩,⟨Z1851,Z5610,Z1851,Z1851⟩,⟨Z2662,Z6963,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z4206,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,(R Z5163 u84 84),Z1217,Z1217⟩,⟨(R u71 Z2021 71),Z5711,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R Z7200 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4484,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1461,Z5283,Z1461,Z1461⟩,⟨Z2232,Z5811,Z2232,Z2232⟩,⟨Z3351,Z7342,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7625 u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4904 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨Z2507,Z6875,Z2507,Z2507⟩⟩,⟨⟨Z289,Z3881,Z7824,Z289⟩,⟨Z1076,(R Z5090 u84 84),Z1076,Z1076⟩,⟨Z1895,Z5635,Z1895,Z1895⟩,⟨(R Z2718 u84 84),Z7021,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5188 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2059,Z5736,Z2059,Z2059⟩,⟨(R u121 Z2956 121),(R Z7246 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,Z4546,Z647,Z647⟩,⟨Z1556,Z5310,Z1556,Z1556⟩,⟨(R u44 Z2253 44),Z5843,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3388,Z7383,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R (R Z7695 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z897,Z4973,Z897,Z897⟩,⟨Z1789,Z5556,Z1789,Z1789⟩,⟨Z2590,Z6898,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5116 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z5659,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7073,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4372,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1364 u28 28),Z5238,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2080,Z5759,Z2080,Z2080⟩,⟨(R u121 Z3048 121),Z7271,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u110 Z685 110),Z4584,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u127 Z1597 127),Z5452,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2334,Z6715,Z2334,Z2334⟩,⟨Z3446,(R Z7448 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R Z7736 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z5014,Z956,Z956⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨Z2643,Z6924,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z335 7),(R Z4150 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5687,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),Z7155,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,Z4428,Z531,Z531⟩,⟨Z1389,Z5259,Z1389,Z1389⟩,⟨(R u44 Z2151 44),Z5784,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7298,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5476,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2402,Z6756,Z2402,Z2402⟩,⟨Z3501,Z7478,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨(R u76 Z796 76),Z4698,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1726,Z5510,Z1726,Z1726⟩,⟨(R u127 Z2446 127),(R Z6840 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R Z7801 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5054,Z1051,Z1051⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨Z2693,Z6976,Z2693,Z2693⟩⟩,⟨⟨Z386,Z4214,Z386,Z386⟩,⟨Z1228,(R Z5168 u84 84),Z1228,Z1228⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨Z2914,Z7216,Z2914,Z2914⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),Z5292,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2236 u108 108),Z5818,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R Z7351 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7636,(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4917 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5538,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6885,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z298,Z3955,Z7831,Z298⟩,⟨(R u54 Z1083 54),(R Z5096 u84 84),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1903,Z5641,Z1903,Z1903⟩,⟨Z2738,Z7030,Z2738,Z2738⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4334,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1279 121),Z5212,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5741,Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R Z7252 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4558,Z652,Z652⟩,⟨(R Z1577 u63 63),Z5429,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5848,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7705,(R u65 Z63 65)⟩,⟨Z909,Z4984,Z909,Z909⟩,⟨Z1793,Z5567,Z1793,Z1793⟩,⟨(R (R Z2608 u118 118) u122 122),Z6902,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5121 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1940 54),Z5665,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7099,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z512,Z4382,Z512,Z512⟩,⟨Z1372,Z5243,Z1372,Z1372⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z7277,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6732,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3452,Z7456,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R Z7743 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z5019,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨Z2647,Z6931,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z339 7),(R Z4162 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5145 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5693,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2856 127),(R Z7165 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4440,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1393,Z5264,Z1393,Z1393⟩,⟨(R u110 Z2180 110),Z5794,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3317,Z7302,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5485,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6764,Z2423,Z2423⟩,⟨Z3509,Z7490,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7605,(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z4703,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1739,Z5518,Z1739,Z1739⟩,⟨(R u44 Z2461 44),Z6849,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,Z7809,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z5061 u84 84),Z1058,Z1058⟩,⟨Z1867,Z5622,Z1867,Z1867⟩,⟨Z2700,(R Z6990 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5173 u84 84),Z1232,Z1232⟩,⟨Z2046,Z5722,Z2046,Z2046⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7236 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨(R Z2240 u108 108),Z5830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3375,Z7370,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7665 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4925,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5544,Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4056,Z7836,(R u7 Z306 7)⟩,⟨Z1114,(R Z5103 u84 84),Z1114,Z1114⟩,⟨Z1914,Z5648,Z1914,Z1914⟩,⟨Z2764,Z7056,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z467 76),Z4344,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1328 90),Z5220,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2072,Z5747,Z2072,Z2072⟩,⟨(R u57 Z3021 57),Z7258,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,Z4566,Z663,Z663⟩,⟨(R u127 Z1583 127),Z5440,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5855,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z7435,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z7717,(R u65 Z67 65)⟩,⟨Z922,Z4992,Z922,Z922⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨Z2613,Z6911,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),Z4108,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5128 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨Z2825,Z7121,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u12 12),Z4394,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1377,Z5248,Z1377,Z1377⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7284,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4616,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5464,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6741,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3469,Z7463,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z160,Z3789,(R Z7753 u28 28),Z160⟩,⟨Z971,Z5027,Z971,Z971⟩,⟨(R u44 Z1829 44),Z5599,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2652,(R Z6936 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),(R Z4176 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R Z5151 u84 84),Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z5698,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2860 127),(R Z7186 u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4456,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5270,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u44 Z2196 44),Z5799,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3322,Z7320,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5490,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z6782,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,Z7613,(R u65 Z19 65)⟩,⟨Z808,Z4714,Z808,Z808⟩,⟨Z1746,Z5525,Z1746,Z1746⟩,⟨(R u110 Z2484 110),(R Z6861 u52 52),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z269,Z3864,Z7818,Z269⟩,⟨Z1072,(R Z5066 u84 84),Z1072,Z1072⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨(R Z2714 u84 84),(R Z7014 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5179 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2054,Z5732,Z2054,Z2054⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z637,Z4535,Z637,Z637⟩,⟨(R (R Z1498 u94 94) u125 125),Z5304,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2245 44),Z5838,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3382,Z7377,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7673,(R u1 Z36 1)⟩,⟨(R Z885 u26 26),Z4960,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨Z2556,Z6893,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5109 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1922,Z5655,Z1922,Z1922⟩,⟨(R (R Z2770 u118 118) u125 125),Z7061,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),Z4356,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5232,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z7265,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4576,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1591,Z5445,Z1591,Z1591⟩,⟨(R u110 Z2323 110),Z5864,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3430,Z7443,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7730 u52 52),(R u65 Z71 65)⟩,⟨Z938,Z5008,Z938,Z938⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨(R Z2635 u52 52),Z6919,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4131 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5134 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z1968 110),Z5678,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2847 u63 63),(R Z7132 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4408,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3255 127),Z7294,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4632,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5470,Z1649,Z1649⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6747,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3489,Z7469,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3823,(R Z7762 u28 28),(R Z166 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),Z5038,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1845,Z5604,Z1845,Z1845⟩,⟨Z2658,Z6940,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),(R Z4184 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5157 u84 84),Z1205,Z1205⟩,⟨(R u71 Z2013 71),Z5703,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2868 127),Z7194,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4469,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5274,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2207,Z5804,Z2207,Z2207⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨Z774,Z4678,Z774,Z774⟩,⟨(R u65 Z1701 65),Z5495,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z6807,Z2434,Z2434⟩,⟨Z3525,Z7547,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7585,(R u1 Z5 1)⟩,⟨(R u76 Z790 76),Z4688,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1713,Z5503,Z1713,Z1713⟩,⟨(R u127 Z2441 127),Z6822,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z194,Z3833,(R Z7789 u52 52),Z194⟩,⟨Z1044,Z5049,Z1044,Z1044⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨Z2663,Z6965,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z4208,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5165 u84 84),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z5712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7201,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4486,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5287,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨Z3352,Z7346,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7630 u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4907 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5533,Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R Z6876 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,(R Z3903 u84 84),(R Z7825 u52 52),Z294⟩,⟨Z1077,(R Z5091 u84 84),Z1077,Z1077⟩,⟨Z1897,Z5636,Z1897,Z1897⟩,⟨Z2719,Z7026,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5190 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,Z5738,Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z7247,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z649,Z4548,Z649,Z649⟩,⟨Z1558,Z5421,Z1558,Z1558⟩,⟨(R u44 Z2254 44),Z5844,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3390,Z7389,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7696 u28 28),(R u1 Z42 1)⟩,⟨(R u90 Z899 90),Z4976,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1790,Z5557,Z1790,Z1790⟩,⟨Z2596,(R Z6899 u52 52),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z4086,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5117 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5660,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7074,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4374,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2081,Z5762,Z2081,Z2081⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7272,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z689,Z4594,Z689,Z689⟩,⟨(R u127 Z1598 127),Z5454,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,⟨Z3447,(R Z7450 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5015,Z958,Z958⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨Z2644,Z6925,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z336 7),(R Z4154 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5142 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5689,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R Z7156 u52 52),Z2852,Z2852⟩⟩,⟨⟨Z545,Z4430,Z545,Z545⟩,⟨Z1390,Z5261,Z1390,Z1390⟩,⟨(R (R Z2161 u46 46) u58 58),Z5786,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7299,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5477,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2408,Z6757,Z2408,Z2408⟩,⟨Z3503,Z7480,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7592 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),Z4699,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,Z5511,Z1729,Z1729⟩,⟨Z2449,(R Z6841 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3841,Z7802,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z5058 u84 84),Z1053,Z1053⟩,⟨Z1863,Z5617,Z1863,Z1863⟩,⟨Z2695,(R Z6982 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z387,Z4216,Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5169 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2041,Z5718,Z2041,Z2041⟩,⟨Z2923,Z7220,Z2923,Z2923⟩⟩,⟨⟨Z609,Z4498,Z609,Z609⟩,⟨Z1484,Z5293,Z1484,Z1484⟩,⟨(R Z2237 u108 108),Z5821,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7647 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4918 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5539,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3958,(R Z7832 u52 52),(R u7 Z302 7)⟩,⟨Z1088,(R Z5099 u84 84),Z1088,Z1088⟩,⟨Z1905,Z5644,Z1905,Z1905⟩,⟨Z2757,Z7037,Z2757,Z2757⟩⟩,⟨⟨(R Z462 u12 12),Z4336,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),Z5214,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,Z5743,Z2068,Z2068⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7254 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z653,Z4560,Z653,Z653⟩,⟨(R Z1578 u63 63),Z5432,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5850,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3417,Z7400,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,Z7713,(R u65 Z64 65)⟩,⟨(R u90 Z910 90),Z4988,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1794,Z5568,Z1794,Z1794⟩,⟨(R Z2610 u122 122),Z6906,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5124 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,Z5666,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7100,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4384,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1373,Z5244,Z1373,Z1373⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7278,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5460,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6733,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3454,(R Z7459 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z5022,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 Z1823 44),Z5594,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2648,Z6933,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z340 7),(R Z4168 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z5146 u84 84),Z1187,Z1187⟩,⟨(R u7 Z1993 7),Z5694,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z7173,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z577 76),Z4442,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u90 Z1421 90),Z5265,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5796,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3318,Z7304,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2424 u63 63),Z6772,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3510,Z7494,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7606,(R u1 Z16 1)⟩,⟨(R u76 Z802 76),Z4704,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1740,Z5519,Z1740,Z1740⟩,⟨Z2463,Z6856,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R Z7810 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z5062 u84 84),Z1064,Z1064⟩,⟨(R Z1868 u108 108),Z5623,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2703,(R Z6992 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z415 65),Z4232,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u84 84),(R Z5174 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2047,Z5723,Z2047,Z2047⟩,⟨(R Z2929 u128 128),Z7237,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z625,Z4514,Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),Z5299,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨Z3376,Z7372,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7668,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4064,Z7847,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z5105 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1919,Z5650,Z1919,Z1919⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7058 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4348,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5224,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2073,Z5748,Z2073,Z2073⟩,⟨(R u57 Z3022 57),Z7260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4570,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1586 127),Z5441,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5857,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z7436,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7721 u52 52),(R u65 Z68 65)⟩,⟨Z924,Z4996,Z924,Z924⟩,⟨Z1802,Z5574,Z1802,Z1802⟩,⟨Z2630,Z6912,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5129 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1961 110),Z5673,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2826,Z7125,Z2826,Z2826⟩⟩,⟨⟨Z519,Z4396,Z519,Z519⟩,⟨Z1378,Z5251,Z1378,Z1378⟩,⟨(R u121 Z2121 121),Z5774,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7285 u52 52),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4622,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5466,Z1637,Z1637⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6743,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3470,Z7465,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3818,(R Z7754 u28 28),(R Z162 u12 12)⟩,⟨Z973,Z5034,Z973,Z973⟩,⟨Z1831,Z5600,Z1831,Z1831⟩,⟨Z2655,Z6937,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),(R Z4178 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1199,(R Z5153 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2007 71),Z5699,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2862 127),Z7187,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4460,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),Z5271,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u44 Z2198 44),Z5800,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3323,Z7324,Z3323,Z3323⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5491,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R Z6783 u28 28),Z2428,Z2428⟩,⟨Z3521,(R Z7520 u52 52),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R Z7616 u52 52),(R u65 Z20 65)⟩,⟨Z811,Z4716,Z811,Z811⟩,⟨Z1749,Z5526,Z1749,Z1749⟩,⟨Z2489,Z6864,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3866,Z7820,Z270⟩,⟨Z1073,(R Z5069 u84 84),Z1073,Z1073⟩,⟨Z1879,Z5632,Z1879,Z1879⟩,⟨(R Z2715 u84 84),Z7016,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5180 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2055,Z5733,Z2055,Z2055⟩,⟨(R u57 Z2946 57),Z7241,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,Z4540,Z641,Z641⟩,⟨(R Z1499 u125 125),Z5305,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2247 44),Z5839,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3384,Z7378,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7680 u52 52),(R u1 Z37 1)⟩,⟨Z887,Z4963,Z887,Z887⟩,⟨Z1773,Z5549,Z1773,Z1773⟩,⟨Z2560,Z6894,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z4076,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5112 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1923,Z5656,Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z7069,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4360,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨Z2077,Z5756,Z2077,Z2077⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7266,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z679,Z4578,Z679,Z679⟩,⟨(R u127 Z1592 127),Z5447,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u110 Z2325 110),Z5866,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3441,(R Z7444 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z87,Z3735,(R Z7732 u52 52),Z87⟩,⟨Z940,Z5009,Z940,Z940⟩,⟨Z1814,Z5581,Z1814,Z1814⟩,⟨(R Z2637 u52 52),Z6920,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5136 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1973 u118 118),Z5681,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,(R Z7143 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z525 76),Z4412,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z5255,Z1385,Z1385⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3256 127),Z7295,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4636,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5471,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6749,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3495,(R Z7472 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3824,(R (R Z7768 u28 28) u52 52),(R u76 Z178 76)⟩,⟨(R (R Z994 u28 28) u52 52),Z5040,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1847,Z5605,Z1847,Z1847⟩,⟨Z2659,Z6941,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z4196,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1207,(R Z5158 u84 84),Z1207,Z1207⟩,⟨(R u71 Z2016 71),Z5705,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2869 127),Z7195,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4472,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5275,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨(R Z779 u12 12),Z4680,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2435 127),Z6810,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,(R Z7576 u52 52),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7586 u52 52),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),Z4695,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1723,Z5504,Z1723,Z1723⟩,⟨(R u127 Z2443 127),Z6832,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,Z7798,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5051,Z1046,Z1046⟩,⟨Z1856,Z5613,Z1856,Z1856⟩,⟨Z2664,(R Z6969 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z4210,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1223,(R Z5166 u84 84),Z1223,Z1223⟩,⟨(R u71 Z2023 71),Z5713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2910,Z7204,Z2910,Z2910⟩⟩,⟨⟨Z599,Z4487,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),Z5289,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2234,Z5814,Z2234,Z2234⟩,⟨Z3353,Z7348,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7632 u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4912 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5535,Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R Z6881 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z295,Z3918,Z7826,Z295⟩,⟨Z1079,(R Z5093 u84 84),Z1079,Z1079⟩,⟨Z1898,Z5639,Z1898,Z1898⟩,⟨(R u54 Z2729 54),Z7028,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2062,Z5739,Z2062,Z2062⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z650,Z4554,Z650,Z650⟩,⟨Z1559,Z5424,Z1559,Z1559⟩,⟨(R u44 Z2256 44),Z5845,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3412,(R Z7390 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7700,(R u1 Z44 1)⟩,⟨(R u90 Z907 90),Z4977,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1791,Z5564,Z1791,Z1791⟩,⟨Z2602,Z6900,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5118 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1934 54),Z5661,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7075,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4376,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨Z2082,Z5765,Z2082,Z2082⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7273,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u110 Z693 110),Z4595,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1600,Z5455,Z1600,Z1600⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,⟨Z3449,(R (R Z7451 u28 28) u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R Z7740 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z5017,Z961,Z961⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨Z2645,Z6926,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z337 7),(R Z4158 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5143 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5690,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2853 127),Z7157,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4432,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1391,Z5262,Z1391,Z1391⟩,⟨(R u110 Z2167 110),Z5791,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7300,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4652,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨Z2412,Z6759,Z2412,Z2412⟩,⟨Z3505,Z7482,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R (R Z7595 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z798,Z4700,Z798,Z798⟩,⟨Z1734,Z5514,Z1734,Z1734⟩,⟨Z2454,(R Z6843 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,Z7803,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5059 u84 84),Z1054,Z1054⟩,⟨(R Z1865 u108 108),Z5618,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2697,Z6983,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u84 84),(R Z5170 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2042,Z5719,Z2042,Z2042⟩,⟨(R (R Z2925 u118 118) u128 128),Z7227,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z615,Z4500,Z615,Z615⟩,⟨Z1485,Z5294,Z1485,Z1485⟩,⟨(R Z2238 u108 108),Z5826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7650 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4050 u84 84),Z7834,(R u7 Z304 7)⟩,⟨Z1103,(R Z5100 u84 84),Z1103,Z1103⟩,⟨Z1909,Z5645,Z1909,Z1909⟩,⟨Z2758,Z7042,Z2758,Z2758⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4340,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1316 90),Z5215,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2069,Z5744,Z2069,Z2069⟩,⟨Z3018,(R (R Z7255 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨(R Z1579 u63 63),Z5434,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3420,Z7412,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,Z7715,(R u65 Z65 65)⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1796,Z5569,Z1796,Z1796⟩,⟨(R (R Z2611 u118 118) u122 122),Z6909,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4103,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5125 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z1952 110),Z5668,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7116 u52 52),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4386,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u121 Z2112 121),Z5770,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z7281 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4610,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5461,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6735,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R Z7749 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),Z5024,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1825,Z5596,Z1825,Z1825⟩,⟨Z2649,Z6934,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5148 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1995 7),Z5695,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z7179,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z578 76),Z4444,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5266,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨Z3319,Z7306,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4660,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z6779,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3512,(R Z7499 u52 52),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,Z7607,(R u1 Z17 1)⟩,⟨(R u76 Z803 76),Z4710,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1741,Z5521,Z1741,Z1741⟩,⟨(R u44 Z2472 44),Z6858,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z267,Z3861,Z7811,Z267⟩,⟨Z1067,(R Z5063 u84 84),Z1067,Z1067⟩,⟨(R Z1869 u108 108),Z5625,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2704,(R Z6996 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z418 65),Z4235,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u84 84),(R Z5175 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2052,Z5729,Z2052,Z2052⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7238 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z628,Z4526,Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),Z5300,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2243 44),Z5833,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3378,(R Z7375 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7671 u52 52),(R u65 Z34 65)⟩,⟨Z859,Z4934,Z859,Z859⟩,⟨Z1763,Z5546,Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z6891 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4066,(R Z7848 u52 52),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5106 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1920,Z5653,Z1920,Z1920⟩,⟨(R (R Z2767 u118 118) u125 125),Z7059,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),Z4350,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5225,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2074,Z5750,Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7263 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4571,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),Z5443,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5858,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R Z7725 u52 52),(R u65 Z69 65)⟩,⟨Z926,Z4998,Z926,Z926⟩,⟨Z1805,Z5575,Z1805,Z1805⟩,⟨Z2632,(R Z6915 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z4114,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5131 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5674,Z1963,Z1963⟩,⟨Z2828,(R Z7126 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z520 76),Z4400,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1379,Z5252,Z1379,Z1379⟩,⟨(R u121 Z2123 121),Z5775,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7286,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),Z4624,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5467,Z1638,Z1638⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6745,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3471,(R Z7466 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3821,(R (R Z7757 u28 28) u52 52),(R Z163 u12 12)⟩,⟨Z976,Z5036,Z976,Z976⟩,⟨(R u44 Z1833 44),Z5602,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2656,Z6938,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),(R Z4180 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5154 u84 84),Z1200,Z1200⟩,⟨(R u71 Z2010 71),Z5700,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2865 127),Z7191,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4462,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5272,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2200,Z5802,Z2200,Z2200⟩,⟨Z3326,(R Z7330 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z761,Z4675,Z761,Z761⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2430 127),Z6786,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3522,(R (R Z7529 u28 28) u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7618,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5528,Z1750,Z1750⟩,⟨(R u110 Z2495 110),Z6866,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z271,Z3868,(R Z7821 u52 52),Z271⟩,⟨Z1074,(R Z5070 u84 84),Z1074,Z1074⟩,⟨Z1893,Z5633,Z1893,Z1893⟩,⟨(R Z2716 u84 84),Z7017,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z427 65),Z4316,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5181 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2056,Z5734,Z2056,Z2056⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7242,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z644,Z4542,Z644,Z644⟩,⟨Z1553,Z5307,Z1553,Z1553⟩,⟨(R u44 Z2248 44),Z5840,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3385,(R Z7381 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7689 u28 28),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z4964,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1787,Z5552,Z1787,Z1787⟩,⟨(R (R Z2584 u52 52) u58 58),Z6895,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5113 u84 84),Z1129,Z1129⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7070,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4362,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨Z2078,Z5757,Z2078,Z2078⟩,⟨(R u121 Z3046 121),Z7267,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,Z4580,Z680,Z680⟩,⟨(R u127 Z1594 127),Z5448,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u110 Z2330 110),Z5869,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7734 u28 28),Z88⟩,⟨Z942,Z5010,Z942,Z942⟩,⟨Z1815,Z5582,Z1815,Z1815⟩,⟨Z2640,(R Z6922 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z333 71),(R Z4144 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5138 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨(R Z2849 u63 63),Z7145,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4414,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1386,Z5256,Z1386,Z1386⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨(R u127 Z3257 127),Z7296,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4640,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5474,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2396 110),Z6751,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3498,Z7473,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3825,Z7769,(R u76 Z182 76)⟩,⟨(R (R Z996 u28 28) u52 52),Z5043,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨Z2660,Z6943,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z4200,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5159 u84 84),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z5708,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z7197,Z2874,Z2874⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4474,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1447,Z5278,Z1447,Z1447⟩,⟨Z2228,Z5808,Z2228,Z2228⟩,⟨Z3339,Z7338,Z3339,Z3339⟩⟩,⟨⟨(R Z780 u12 12),Z4682,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2437 127),Z6811,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3547,Z7580,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7587,(R u1 Z7 1)⟩,⟨(R u76 Z795 76),Z4696,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1724,Z5506,Z1724,Z1724⟩,⟨(R u127 Z2444 127),(R Z6837 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,Z7800,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5052,Z1049,Z1049⟩,⟨Z1857,Z5614,Z1857,Z1857⟩,⟨Z2665,Z6975,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z4212,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z5167 u84 84),Z1224,Z1224⟩,⟨Z2024,Z5714,Z2024,Z2024⟩,⟨Z2911,Z7208,Z2911,Z2911⟩⟩,⟨⟨Z603,Z4490,Z603,Z603⟩,⟨(R (R Z1471 u30 30) u61 61),Z5290,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2235,Z5817,Z2235,Z2235⟩,⟨Z3355,Z7350,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7634,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4915 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3947,(R Z7830 u52 52),Z296⟩,⟨(R u54 Z1080 54),(R Z5095 u84 84),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1900,Z5640,Z1900,Z1900⟩,⟨Z2735,(R Z7029 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z440,Z4332,Z440,Z440⟩,⟨(R u121 Z1277 121),Z5211,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2064,Z5740,Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,Z4556,Z651,Z651⟩,⟨Z1574,Z5428,Z1574,Z1574⟩,⟨(R u44 Z2259 44),Z5847,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3413,Z7391,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7703 u52 52),(R u65 Z62 65)⟩,⟨(R u90 Z908 90),Z4982,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1792,Z5566,Z1792,Z1792⟩,⟨(R (R Z2607 u118 118) u122 122),Z6901,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z5663,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7096,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z493,Z4380,Z493,Z493⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R u57 Z2086 57),Z5766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7276 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z699 u94 94),Z4596,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6731,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7454,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7741 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z5018,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u44 Z1820 44),Z5591,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2646,Z6927,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),(R Z4160 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5144 u84 84),Z1177,Z1177⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z7158,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z574 76),Z4434,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1392,Z5263,Z1392,Z1392⟩,⟨Z2171,Z5793,Z2171,Z2171⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7301,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2422 u63 63),(R Z6762 u52 52),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3506,Z7487,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7603 u52 52),(R u1 Z14 1)⟩,⟨Z799,Z4702,Z799,Z799⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨(R u44 Z2459 44),(R (R Z6846 u28 28) u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R Z7806 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5060 u84 84),Z1056,Z1056⟩,⟨(R Z1866 u108 108),Z5619,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2698,Z6985,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z4226,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),(R Z5172 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2044,Z5721,Z2044,Z2044⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7228 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z620,Z4502,Z620,Z620⟩,⟨Z1487,Z5295,Z1487,Z1487⟩,⟨(R Z2239 u108 108),Z5829,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3373,(R (R Z7360 u28 28) u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7660,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4923,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z5542,Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4054,(R Z7835 u52 52),(R u7 Z305 7)⟩,⟨Z1108,(R Z5102 u84 84),Z1108,Z1108⟩,⟨Z1911,Z5647,Z1911,Z1911⟩,⟨Z2761,Z7055,Z2761,Z2761⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4342,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 Z1322 90),Z5219,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2070,Z5745,Z2070,Z2070⟩,⟨(R u57 Z3020 57),(R Z7256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨Z1580,Z5438,Z1580,Z1580⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3422,(R Z7421 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R Z7716 u52 52),(R u65 Z66 65)⟩,⟨Z917,Z4991,Z917,Z917⟩,⟨Z1797,Z5570,Z1797,Z1797⟩,⟨(R (R Z2612 u118 118) u122 122),Z6910,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4106,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5127 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u110 Z1955 110),Z5669,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7119,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z517 u12 12),Z4392,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨(R u121 Z2117 121),Z5771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7282,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),Z4614,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5462,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6737,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3458,Z7462,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3784,(R (R Z7752 u28 28) u52 52),Z141⟩,⟨Z969,Z5026,Z969,Z969⟩,⟨(R u44 Z1827 44),Z5598,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2651,Z6935,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),(R Z4174 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R Z5150 u84 84),Z1195,Z1195⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2859 127),Z7183,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4451,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u90 Z1424 90),Z5268,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2194 44),Z5798,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3321,Z7313,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4662,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z6780,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3517,Z7505,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,Z7612,(R u1 Z18 1)⟩,⟨Z804,Z4712,Z804,Z804⟩,⟨Z1744,Z5522,Z1744,Z1744⟩,⟨(R u110 Z2482 110),Z6860,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨Z268,Z3862,(R Z7817 u52 52),Z268⟩,⟨Z1070,(R Z5064 u84 84),Z1070,Z1070⟩,⟨(R Z1870 u108 108),Z5629,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2713,Z7009,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z421 65),Z4240,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨Z2053,Z5730,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7239,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z631,Z4532,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),Z5301,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2244 44),Z5835,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3380,Z7376,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7672,Z35⟩,⟨Z864,Z4935,Z864,Z864⟩,⟨Z1764,Z5547,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6892,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4068,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5108 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1921,Z5654,Z1921,Z1921⟩,⟨(R (R Z2769 u118 118) u125 125),Z7060,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),Z4354,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5228,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2075,Z5754,Z2075,Z2075⟩,⟨(R u57 Z3033 57),Z7264,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4574,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),Z5444,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5860,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z7441,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,Z7726,(R u65 Z70 65)⟩,⟨Z935,Z5000,Z935,Z935⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨(R Z2634 u52 52),Z6916,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4116,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5132 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 Z1965 110),Z5676,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2838,(R Z7128 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z522 76),Z4403,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨(R u121 Z2125 121),Z5776,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z3254 127),(R Z7292 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4631,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5469,Z1640,Z1640⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6746 u52 52),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3472,Z7467,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z164,Z3822,(R (R Z7761 u28 28) u52 52),Z164⟩,⟨Z982,Z5037,Z982,Z982⟩,⟨(R u44 Z1836 44),Z5603,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2657,Z6939,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2012 71),Z5702,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2866 127),Z7193,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4464,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 Z1433 90),Z5273,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2206,Z5803,Z2206,Z2206⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z772,Z4676,Z772,Z772⟩,⟨(R u65 Z1700 65),Z5494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2433 127),(R Z6804 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3524,Z7532,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7621 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4724,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1751,Z5530,Z1751,Z1751⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6867 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z287,Z3875,Z7822,Z287⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨Z1894,Z5634,Z1894,Z1894⟩,⟨(R Z2717 u84 84),(R Z7020 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u65 Z428 65),Z4320,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5185 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2057,Z5735,Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z7243,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z646,Z4544,Z646,Z646⟩,⟨Z1554,Z5308,Z1554,Z1554⟩,⟨(R u44 Z2250 44),Z5841,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3386,Z7382,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7692 u28 28),(R u1 Z39 1)⟩,⟨(R u90 Z895 90),Z4966,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1788,Z5553,Z1788,Z1788⟩,⟨Z2589,Z6896,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z317 7),Z4080,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5115 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5658,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7072 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4364,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),Z5237,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2079,Z5758,Z2079,Z2079⟩,⟨(R u121 Z3047 121),(R Z7270 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u110 Z682 110),Z4582,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u127 Z1595 127),Z5450,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2332,Z6713,Z2332,Z2332⟩,⟨Z3445,(R Z7447 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R Z7735 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5012,Z943,Z943⟩,⟨Z1816,Z5584,Z1816,Z1816⟩,⟨Z2642,Z6923,Z2642,Z2642⟩⟩,⟨⟨Z334,(R Z4146 u84 84),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5140 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5685,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u63 63),Z7153,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4416,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨Z2136,Z5783,Z2136,Z2136⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7297 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4642,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5475,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3500,Z7474,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3829,Z7777,(R u76 Z185 76)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨Z2661,Z6945,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z4204,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R Z5162 u84 84),Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z5710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7199,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4478,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1458,Z5282,Z1458,Z1458⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨Z3341,(R Z7341 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),Z4684,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z5500,Z1706,Z1706⟩,⟨(R u127 Z2439 127),Z6813,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3548,Z7581,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40242 ok40242)
