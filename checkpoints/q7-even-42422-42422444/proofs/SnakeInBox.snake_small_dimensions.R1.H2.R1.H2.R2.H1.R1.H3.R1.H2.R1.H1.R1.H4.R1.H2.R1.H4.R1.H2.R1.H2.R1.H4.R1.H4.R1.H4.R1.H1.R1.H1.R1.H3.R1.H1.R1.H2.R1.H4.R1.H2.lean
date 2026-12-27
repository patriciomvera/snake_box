import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s16287 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047175244) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 828750302432985110) (lf 11879620745) (lf 11879620745)) (lf 66526426865689) (lf 98965106901044)) (node (node (lf 79174300680324) (lf 5772050508) (lf 79174300680324) (lf 79174300680324)) (node (lf 132504104607889) (lf 972886383511928902) (lf 132504104607889) (lf 132504104607889)) (lf 62129856897071) (lf 125353386082390)) (node (node (lf 98966046916740) (lf 96766418878476) (lf 98966046916740) (lf 98966046916740)) (lf 140200686117051) (lf 3211535) (lf 1026904284635775000)) (node (node (lf 6375596055) (lf 882806691161735176) (lf 6375596055) (lf 6375596055)) (lf 48933166964745) (lf 3506533) (lf 109962706092076))) (node (node (node (lf 1597603) (lf 136355146842232) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 7969876227838769135638) (lf 129205167022243) (lf 129205167022243)) (lf 14966988961) (lf 12482936843)) (node (node (lf 1695919) (lf 15704178772) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 1974385) (lf 1026904284635299864)) (node (node (lf 48929945346069) (lf 12349423658) (lf 48929945346069) (lf 48929945346069)) (lf 35738356162593) (lf 3440925) (lf 139649519812636)) (node (node (lf 10625473221738958618640) (lf 8191291192222633558024) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 42336231399437) (lf 3539321) (lf 1144050656337657900))) (node (node (node (lf 11074183301) (lf 1116998268757917760) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 7674737335355692335136) (lf 96768634421388) (lf 96768634421388)) (lf 23891583012) (lf 1116998269764829248)) (node (node (lf 14026940553) (lf 139654083772500) (lf 14026940553) (lf 14026940553)) (lf 101717107974297) (lf 17114783975) (lf 864793393237590040)) (node (node (lf 119307817394325) (lf 7231790284410349322248) (lf 119307817394325) (lf 119307817394325)) (lf 14161600707) (lf 3211569) (lf 13422362652)) (node (node (lf 15235113123) (lf 936849886958714892) (lf 15235113123) (lf 15235113123)) (lf 16040845519) (lf 900803497418096664) (lf 139650056945716))) (node (node (node (lf 9731907717) (lf 128656282910792) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446959) (lf 7969930279830390702118) (lf 62126769446959) (lf 62126769446959)) (lf 1876169) (lf 131950455947340)) (node (node (lf 7748434236364146507923) (lf 16644915320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184537) (lf 140204243271870) (lf 1053952274168610840)) (node (node (lf 837756402512576650) (lf 828750301493461000) (lf 837756402512576650) (lf 837756402512576650)) (lf 47834058006599) (lf 3391821) (lf 15435874332)) (node (node (lf 15369412773) (lf 882806691967041556) (lf 15369412773) (lf 15369412773)) (lf 52232775721031) (lf 15704580124) (lf 1053947878135300150)))) (node (node (node (node (lf 1106053) (lf 131953878499412) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 828752501456273430) (lf 1351817) (lf 1351817)) (lf 16711884953) (lf 1116991672695062580)) (node (node (lf 81605370723245044590002182) (lf 15704162380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 972891881070067792) (lf 12148170915) (lf 12148170915)) (lf 140203907735759) (lf 15436144742)) (node (node (lf 47832447000599) (lf 12349243412) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117023) (lf 3326223) (lf 139648177979416)) (node (node (lf 12819112095) (lf 999900281473581064) (lf 12819112095) (lf 12819112095)) (lf 48933703852041) (lf 3408241) (lf 11543347244))) (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 7969930271034297679894) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14564335777) (lf 1523851)) (node (node (lf 2214731789) (lf 15301640276) (lf 2214731789) (lf 2214731789)) (lf 34638307581975) (lf 16175194321) (lf 774702704428941336)) (node (node (lf 18143619751945) (lf 14497022040) (lf 18143619751945) (lf 18143619751945)) (lf 106115691323553) (lf 3244321) (lf 139650056749084)) (node (node (lf 106113677861009) (lf 828743704692031500) (lf 106113677861009) (lf 106113677861009)) (lf 5436465223) (lf 3383707) (lf 128655344173108))) (node (node (node (lf 188423) (lf 1053967670015983680) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 972878685588357156) (lf 4228243495) (lf 4228243495)) (lf 196819964190790) (lf 13422362631)) (node (node (lf 7674638256168252833928) (lf 2080854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136902151184567) (lf 2039929) (lf 12483493912)) (node (node (lf 6789122479188201341064) (lf 5903633718300100444168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1613893) (lf 3473717) (lf 125351037075484)) (node (node (lf 55528894275619) (lf 828744804740546580) (lf 55528894275619) (lf 55528894275619)) (lf 14027448521) (lf 128653062103064) (lf 1080962874132299828))) (node (node (node (lf 106507) (lf 13422477384) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 7305793455477668479024) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1117024664420122824) (lf 688139)) (node (node (lf 29139004497941) (lf 139653682069604) (lf 29139004497941) (lf 29139004497941)) (lf 105015911211163) (lf 3195139) (lf 83568655695896)) (node (node (lf 18143888187405) (lf 7969714090555602108424) (lf 18143888187405) (lf 18143888187405)) (lf 127007083520195) (lf 3342673) (lf 128658162090012)) (node (node (lf 8412526040113556504708) (lf 999900282278887444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1540282755513507862) (lf 136348502523932) (lf 12214517814)))) (node (node (node (node (lf 1597573) (lf 17047175254) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 882806692101259286) (lf 828759099600830600) (lf 828759099600830600)) (lf 1576312102153994270) (lf 100064618512438)) (node (node (lf 1695889) (lf 131948912230476) (lf 1695889) (lf 1695889)) (node (lf 6863008549520194945170) (lf 7969885260326791331908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 140203773485263) (lf 1117019160485757030)) (node (node (lf 6715326495144419672198) (lf 118757322850326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551866527) (lf 3277079) (lf 8855464059666025971736)) (node (node (lf 14966579355) (lf 7305793433487435923464) (lf 14966579355) (lf 14966579355)) (lf 7969930299079227113608) (lf 3539313) (lf 128654403862572))) (node (node (node (lf 4630814725) (lf 128655745974336) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 8191075029336124031002) (lf 26941055082509) (lf 26941055082509)) (lf 15369789603) (lf 17047175307)) (node (node (lf 5435957257) (lf 2080852) (lf 5435957257) (lf 5435957257)) (lf 7010591510958326464662) (lf 2023651) (lf 837768496938385432)) (node (node (lf 10330573011789929414664) (lf 5460866824533992112136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 869299194036617376) (lf 3309861) (lf 12482871324)) (node (node (lf 864779649745617040) (lf 7305604284502109274124) (lf 864779649745617040) (lf 864779649745617040)) (lf 14027448519) (lf 9060401163) (lf 900818887158333492))) (node (node (node (lf 1237127) (lf 139653681774656) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 936849888703545382) (lf 16040468655) (lf 16040468655)) (lf 15503777959) (lf 1035937874518523976)) (node (node (lf 10403094675) (lf 136355146301526) (lf 10403094675) (lf 10403094675)) (lf 12953526453) (lf 25233924184) (lf 864774696976515096)) (node (node (lf 7969822190145161576584) (lf 7305586267904576503816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 55531042054213) (lf 3350935) (lf 688156)) (node (node (lf 10773348923200854310916) (lf 828747003763834900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16174948497) (lf 12483354652) (lf 125356405981236))) (node (node (node (lf 1269899) (lf 126457259802696) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 891817192172601406) (lf 132504104607919) (lf 132504104607919)) (lf 129207851638955) (lf 15704580180)) (node (node (lf 46732801122309) (lf 139654621642872) (lf 46732801122309) (lf 46732801122309)) (lf 104466155389082) (lf 3178761) (lf 83568655761432)) (node (node (lf 2214846491) (lf 7674593206973476683784) (lf 2214846491) (lf 2214846491)) (lf 1035941177416278150) (lf 3490133) (lf 17047568412)) (node (node (lf 15503646887) (lf 7674737328758622568468) (lf 15503646887) (lf 15503646887)) (lf 48934106603593) (lf 94563637493767) (lf 1117021362663129142)))) (node (node (node (node (lf 1335435) (lf 2080954) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 999900282413105174) (lf 102816082665643) (lf 102816082665643)) (lf 1827025) (lf 1116992772206690358)) (node (node (lf 1433735) (lf 17047568460) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 8191327254005001420868) (lf 169328347742228) (lf 169328347742228)) (lf 9372026984762366017742) (lf 139654620831864)) (node (node (lf 819742003734659206) (lf 118757993938976) (lf 819742003734659206) (lf 819742003734659206)) (lf 9371810785588751483038) (lf 3490073) (lf 139653681446936)) (node (node (lf 1318945) (lf 7674737322161552801800) (lf 1318945) (lf 1318945)) (lf 1053955576127045770) (lf 3424633) (lf 125355869110316))) (node (node (node (lf 13221568645) (lf 1116998268757901376) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 882806692772347936) (lf 97318390243469) (lf 97318390243469)) (lf 15772442787) (lf 105562176667712)) (node (node (lf 10805715085) (lf 1080990361923141716) (lf 10805715085) (lf 10805715085)) (lf 9076653869361651826838) (lf 1728691) (lf 8412526029114077249560)) (node (node (lf 119307280507029) (lf 7674476113383164837896) (lf 119307280507029) (lf 119307280507029)) (lf 13624713411) (lf 3244331) (lf 131953878499356)) (node (node (lf 12013838499) (lf 828759097855049740) (lf 12013838499) (lf 12013838499)) (lf 14966972619) (lf 819738704125280280) (lf 98961684267060))) (node (node (node (lf 9739988966106397196292) (lf 128656282845256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 7674728331454972461094) (lf 12819226791) (lf 12819226791)) (lf 2040039) (lf 139651399606344)) (node (node (lf 12013723795) (lf 131956697071716) (lf 12013723795) (lf 12013723795)) (lf 16711622837) (lf 140204310388959) (lf 9150449835259330035736)) (node (node (lf 1270031589404983306) (lf 5903651732698609958920) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1026930679425286276) (lf 3473729) (lf 17046339612)) (node (node (lf 12148121765) (lf 828750302298767380) (lf 12148121765) (lf 12148121765)) (lf 186922882998292) (lf 9060384796) (lf 17047126068))) (node (node (node (lf 42334217805837) (lf 17047289928) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 936856486981271620) (lf 132504104607917) (lf 132504104607917)) (lf 129207784521898) (lf 17046339591)) (node (node (lf 810731505810817156) (lf 108860778528776) (lf 810731505810817156) (lf 810731505810817156)) (lf 35738356211743) (lf 3293449) (lf 1080947480969510936)) (node (node (lf 2080595991) (lf 7231916385199915925512) (lf 2080595991) (lf 2080595991)) (lf 48933166964805) (lf 3342687) (lf 102266124795948)) (node (node (lf 1450151) (lf 8191291198819703324692) (lf 1450151) (lf 1450151)) (lf 48934106505241) (lf 102266662084660) (lf 128656283746376))))) (node (node (node (node (node (lf 286725) (lf 12482953300) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 7305631311597431685142) (lf 1450149) (lf 1450149)) (lf 66526426767385) (lf 12080021515)) (node (node (lf 94567664820362) (lf 688204) (lf 94567664820362) (lf 94567664820362)) (node (lf 8855301943827497320592) (lf 999907981276201030) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140203907735787) (lf 136348502523990)) (node (node (lf 98966248267908) (lf 12349177868) (lf 98966248267908) (lf 98966248267908)) (lf 106115691372703) (lf 3244303) (lf 128653061701656)) (node (node (lf 6375858207) (lf 891813890416492552) (lf 6375858207) (lf 6375858207)) (lf 48933703852101) (lf 3539301) (lf 1053952275510788140))) (node (node (node (lf 7158066364012550996100) (lf 17047568570) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 7674737329858134196246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1777873) (lf 12483387476)) (node (node (lf 7600842271574581133446) (lf 131948912230484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 99517749035156) (lf 202317723713616) (lf 128653061226520)) (node (node (lf 18143619768329) (lf 12752191550) (lf 18143619768329) (lf 18143619768329)) (lf 175926223028272) (lf 3490077) (lf 12080021532)) (node (node (lf 10625612834976808763408) (lf 8191327221019652587528) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 44535388872717) (lf 3187075) (lf 102266661601332))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 7969885240535582031904) (lf 3288719403) (lf 3288719403)) (lf 125909249589412) (lf 109960223096904)) (node (node (lf 11879587985) (lf 15301640278) (lf 11879587985) (lf 11879587985)) (lf 136901614297269) (lf 17114783927) (lf 102264782553112)) (node (node (lf 119309428007061) (lf 7305577260705321746440) (lf 119309428007061) (lf 119309428007061)) (lf 15235342531) (lf 3260721) (lf 128656282812444)) (node (node (lf 8338730055520019054755) (lf 972878683977744396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 83571944095768) (lf 98961818550324))) (node (node (node (lf 10268844169) (lf 1080973869248577608) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446957) (lf 972878685991010346) (lf 62126769446957) (lf 62126769446957)) (lf 2040049) (lf 136348502523980)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 16711622809) (lf 140204243140798) (lf 9150485864056349065240)) (node (node (lf 18143888236565) (lf 7231844327605877866504) (lf 18143888236565) (lf 18143888236565)) (lf 56630687899719) (lf 3440973) (lf 1916956)) (node (node (lf 15369281669) (lf 891813891221798932) (lf 15369281669) (lf 15369281669)) (lf 48934106488855) (lf 15703703563) (lf 109963377180726)))) (node (node (node (node (lf 1138821) (lf 17047175252) (lf 1138821) (lf 1138821)) (node (lf 1515697) (lf 828753600967917590) (lf 1515697) (lf 1515697)) (lf 136903761928345) (lf 102266796302390)) (node (node (lf 1187975) (lf 131948912214092) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 999913478834339920) (lf 12148170899) (lf 12148170899)) (lf 140203907735727) (lf 1035953267681312868)) (node (node (lf 84022336846697872777953286) (lf 114359142055956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911309471) (lf 3227925) (lf 125354526933016)) (node (node (lf 14966595743) (lf 7231979435594699227144) (lf 14966595743) (lf 14966595743)) (lf 12101460473106039095364) (lf 3441009) (lf 139649520074796))) (node (node (node (lf 1409392645) (lf 1053952276852965440) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 828750302701420570) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122060287901856) (lf 15704998027)) (node (node (lf 3288473613) (lf 1917012) (lf 3288473613) (lf 3288473613)) (lf 170428463505446) (lf 16175194289) (lf 774702704563159064)) (node (node (lf 48929945329673) (lf 108864805060676) (lf 48929945329673) (lf 48929945329673)) (lf 106115624272048) (lf 3277089) (lf 12214255644)) (node (node (lf 10805780625) (lf 7305577262904345001996) (lf 10805780625) (lf 10805780625)) (lf 7449747535) (lf 83571943604235) (lf 139650460450868))) (node (node (node (lf 319495) (lf 1144039662563393600) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 7969786164642314584102) (lf 7449600047) (lf 7449600047)) (lf 16040911047) (lf 13422362635)) (node (node (lf 1543675923) (lf 128658162090070) (lf 1543675923) (lf 1543675923)) (lf 12416639129) (lf 25233924184) (lf 128655343943704)) (node (node (lf 7969714099905612644488) (lf 6493929528659879837704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 55530505150531) (lf 3506485) (lf 15704096796)) (node (node (lf 55528894341157) (lf 7231799298206673846292) (lf 55528894341157) (lf 55528894341157)) (lf 16174948559) (lf 1116976279532273688) (lf 139650057011252))) (node (node (node (lf 221195) (lf 128656282927176) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 7674728336952530599984) (lf 11879702701) (lf 11879702701)) (lf 131407411962059) (lf 125353386082388)) (node (node (lf 46731190542357) (lf 1144046262049177700) (lf 46731190542357) (lf 46731190542357)) (lf 102816351084699) (lf 3449251) (lf 128653061619736)) (node (node (lf 1279039888305635348) (lf 828753600028393480) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 927851487757353094) (lf 3375445) (lf 139653278367772)) (node (node (lf 10846928735012479320070) (lf 7305793440084505690132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1540279456911376406) (lf 810742499986800684) (lf 128655074967606)))) (node (node (node (node (lf 1204359) (lf 15302344804) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 891813891356016662) (lf 1400875) (lf 1400875)) (lf 17114587343) (lf 100064618528822)) (node (node (lf 1302667) (lf 17046356044) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 8191246189211708604484) (lf 1482805) (lf 1482805)) (lf 140203773485231) (lf 136355146424440)) (node (node (lf 711652314142883974) (lf 12349292570) (lf 711652314142883974) (lf 711652314142883974)) (lf 140200551833775) (lf 3293463) (lf 1144039659879039000)) (node (node (lf 12819095703) (lf 7674728314962298044424) (lf 12819095703) (lf 12819095703)) (lf 1663051) (lf 3252619) (lf 1116987273641623596))) (node (node (node (lf 9463472261) (lf 105558888316992) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 972878684917268506) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15772475619) (lf 900825487650652224)) (node (node (lf 3288604689) (lf 128658162090068) (lf 3288604689) (lf 3288604689)) (lf 9076653869361651925158) (lf 2023635) (lf 810731501447970840)) (node (node (lf 10330573015638421438472) (lf 5682227753418909384712) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115221553312) (lf 3227943) (lf 12482936860)) (node (node (lf 2617548835) (lf 828750301761896460) (lf 2617548835) (lf 2617548835)) (lf 14966989007) (lf 83571943637016) (lf 109963242962996))) (node (node (node (lf 1368199) (lf 1144050657679835200) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 972878685722574886) (lf 11745452199) (lf 11745452199)) (lf 9076870067985174806694) (lf 128656283328584)) (node (node (lf 12013707411) (lf 17047568470) (lf 12013707411) (lf 12013707411)) (lf 106115288703129) (lf 16712130777) (lf 864774697110732824)) (node (node (lf 7969822190145161560200) (lf 7674521149379438624776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 55531042086981) (lf 3375425) (lf 125351037141020)) (node (node (lf 11611185315) (lf 7231817312605183361044) (lf 11611185315) (lf 11611185315)) (lf 1080978823360086160) (lf 12483387420) (lf 15704948788))) (node (node (node (lf 1400971) (lf 15705112648) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 972881985465417790) (lf 12953460909) (lf 12953460909)) (lf 130857656139978) (lf 15704162315)) (node (node (lf 83418980732527781374738436) (lf 1144050660901060720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 102816283967642) (lf 3211529) (lf 10201235480)) (node (node (lf 2214846487) (lf 7969741112153366380552) (lf 2214846487) (lf 2214846487)) (lf 1035941177349128326) (lf 3539285) (lf 139654620708892)) (node (node (lf 8486322024707295297670) (lf 7969885233938512265236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526426882133) (lf 94567060373548) (lf 105565599203392)))) (node (node (node (node (lf 1597579) (lf 128658162794596) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 7305766419586253045782) (lf 129204361732267) (lf 129204361732267)) (lf 1826977) (lf 109963646132296)) (node (node (lf 1695879) (lf 139654620708940) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 7969930297422576746566) (lf 99517816152213) (lf 99517816152213)) (lf 9372026984762366017710) (lf 774702701744455704)) (node (node (lf 1253401) (lf 118758262374436) (lf 1253401) (lf 1253401)) (lf 9371810785588483047582) (lf 3162395) (lf 810742494416699420)) (node (node (lf 35736342749209) (lf 7969885227341442498568) (lf 35736342749209) (lf 35736342749209)) (lf 128656686538890) (lf 3449251) (lf 15704883244))) (node (node (node (lf 10000375941) (lf 139650862317632) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470564) (lf 972878685319921696) (lf 96768634470564) (lf 96768634470564)) (lf 8634112179769926238370) (lf 1026926277217255488)) (node (node (lf 11879456909) (lf 131957099724884) (lf 11879456909) (lf 11879456909)) (lf 9076653868811560468630) (lf 135255098540210) (lf 1144013271599579160)) (node (node (lf 119309428007063) (lf 5682263782215928414216) (lf 119309428007063) (lf 119309428007063)) (lf 14161584323) (lf 3260715) (lf 17047175196)) (node (node (lf 15235063971) (lf 7305703363693911605260) (lf 15235063971) (lf 15235063971)) (lf 16040714443) (lf 102264783036440) (lf 12080218164))) (node (node (node (lf 79791760533807327459983364) (lf 139651399123016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 7969876236634862157862) (lf 16040452263) (lf 16040452263)) (lf 1892553) (lf 9060384844)) (node (node (lf 14161207443) (lf 136354743648356) (lf 14161207443) (lf 14161207443)) (lf 136901614280857) (lf 140204310388927) (lf 900803493995544600)) (node (node (lf 86871821664394) (lf 7231817306008113594376) (lf 86871821664394) (lf 86871821664394)) (lf 1026930679425286276) (lf 3522881) (lf 704540)) (node (node (lf 11611185285) (lf 7231844334202947633172) (lf 11611185285) (lf 11611185285)) (lf 1531272257522401300) (lf 9060401180) (lf 1144039661758087220))) (node (node (node (lf 81000833945388945089052676) (lf 1053967670552854600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 972885284000301124) (lf 12953460881) (lf 12953460881)) (lf 1071985919098699946) (lf 17046757460)) (node (node (lf 83572884127876) (lf 118756383326216) (lf 83572884127876) (lf 83572884127876)) (lf 106115691405495) (lf 3195149) (lf 1116976278525345816)) (node (node (lf 4228112411) (lf 7305703361494888349704) (lf 4228112411) (lf 4228112411)) (lf 40136939708425) (lf 3514795) (lf 12483657772)) (node (node (lf 1515687) (lf 8191327227616722354196) (lf 1515687) (lf 1515687)) (lf 66526426882073) (lf 102266662117428) (lf 12482936908))))) (node (node (node (node (node (lf 286739) (lf 1523796) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 7969714098252183502870) (lf 12416491657) (lf 12416491657)) (lf 16711885001) (lf 1026919680147488820)) (node (node (lf 94567463469188) (lf 125351037141068) (lf 94567463469188) (lf 94567463469188)) (node (lf 12282405043) (lf 936859785516154954) (lf 12282405043) (lf 12282405043)) (lf 132507192090831) (lf 15301640199)) (node (node (lf 1237015) (lf 82473304375316) (lf 1237015) (lf 1237015)) (lf 140200686117047) (lf 3260687) (lf 1080947480969527320)) (node (node (lf 10805829787) (lf 936849886690279432) (lf 10805829787) (lf 10805829787)) (lf 44535120437257) (lf 3457383) (lf 1144024268058198060))) (node (node (node (lf 872488965) (lf 139654084378736) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 7969885235038023893014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1777825) (lf 12483354710)) (node (node (lf 1187857) (lf 136347495612500) (lf 1187857) (lf 1187857)) (lf 101167217803412) (lf 202317723713584) (lf 139648177504280)) (node (node (lf 48930482233367) (lf 13154844740) (lf 48930482233367) (lf 48930482233367)) (lf 175926223028256) (lf 3178785) (lf 1026919677798285340)) (node (node (lf 10805829785) (lf 8781623031379431981064) (lf 10805829785) (lf 10805829785)) (lf 1495239061920104516) (lf 3219847) (lf 102266661666868))) (node (node (node (lf 1105927) (lf 15705047104) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 828753601907441700) (lf 3288719399) (lf 3288719399)) (lf 1892455) (lf 109960223162440)) (node (node (lf 14027071633) (lf 1917014) (lf 14027071633) (lf 14027071633)) (lf 12953526455) (lf 16577781943) (lf 102264782618648)) (node (node (lf 119307817394313) (lf 7674512142180183867400) (lf 119307817394313) (lf 119307817394313)) (lf 14161633475) (lf 3391797) (lf 5637767196)) (node (node (lf 1351717) (lf 5682272796012252938260) (lf 1351717) (lf 1351717)) (lf 62127843418185) (lf 83571944112152) (lf 12080283700))) (node (node (node (lf 13490135177) (lf 1117002666804412488) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446929) (lf 882806693846089776) (lf 62126769446929) (lf 62126769446929)) (lf 1974473) (lf 17046757452)) (node (node (lf 15944596496403) (lf 17047683192) (lf 15944596496403) (lf 15944596496403)) (lf 9150449853405433594008) (lf 140203706269886) (lf 1144024266716020760)) (node (node (lf 18143888236557) (lf 7305631303900850290696) (lf 18143888236557) (lf 18143888236557)) (lf 56630687883331) (lf 3457357) (lf 16643981340)) (node (node (lf 99517413499013) (lf 936849887495585812) (lf 99517413499013) (lf 99517413499013)) (lf 52232641372183) (lf 131950455947292) (lf 12214501430)))) (node (node (node (node (lf 1204357) (lf 1523798) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 7969786155846221561878) (lf 1450121) (lf 1450121)) (lf 136354006106264) (lf 102266796335158)) (node (node (lf 1302673) (lf 17046339660) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 999917876880851032) (lf 12550856883) (lf 12550856883)) (lf 140203773485287) (lf 1080989263955099748)) (node (node (lf 84023517438318590189256710) (lf 12349259798) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551866551) (lf 3162391) (lf 136349643374616)) (node (node (lf 10671579287) (lf 7674701293364533772296) (lf 10671579287) (lf 10671579287)) (lf 14564270277) (lf 3457393) (lf 94563772039212))) (node (node (node (lf 2483134469) (lf 105558754033728) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7231844337501482516506) (lf 1417261) (lf 1417261)) (lf 15772459235) (lf 136351925198968)) (node (node (lf 2214731785) (lf 16107044948) (lf 2214731785) (lf 2214731785)) (lf 170428463505430) (lf 16174948529) (lf 9150359763266782461976)) (node (node (lf 48930482233353) (lf 118760544075846) (lf 48930482233353) (lf 48930482233353)) (lf 106115624272032) (lf 3195173) (lf 128655074705436)) (node (node (lf 12953329817) (lf 828747003226963980) (lf 12953329817) (lf 12953329817)) (lf 6375989319) (lf 105562176487435) (lf 105565196386356))) (node (node (node (lf 581639) (lf 1053968769527627840) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 882806693175001126) (lf 11879702699) (lf 11879702699)) (lf 16040911015) (lf 13422911560)) (node (node (lf 1812127763) (lf 139653278367830) (lf 1812127763) (lf 1812127763)) (lf 16711622839) (lf 3080313) (lf 1080966175351767064)) (node (node (lf 7969822190145161576596) (lf 828744803935240200) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 46734412161093) (lf 3522869) (lf 131948912148508)) (node (node (lf 55528894275589) (lf 7305586274501646270484) (lf 55528894275589) (lf 55528894275589)) (lf 16174948553) (lf 94567060045852) (lf 12080300084))) (node (node (node (lf 352267) (lf 1117002666804428872) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 7969876242132420296752) (lf 12953460911) (lf 12953460911)) (lf 131407411962027) (lf 126452897726548)) (node (node (lf 46732801155093) (lf 1080992568865325158) (lf 46732801155093) (lf 46732801155093)) (lf 104466155454634) (lf 3482023) (lf 1080947480969445400)) (node (node (lf 1279038238836817932) (lf 7231871349203642138632) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8486430125394151096454) (lf 3391829) (lf 128658296324124)) (node (node (lf 11745419427) (lf 7674728321559367811092) (lf 11745419427) (lf 11745419427)) (lf 12617996333166656798742) (lf 819749699241558060) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 1917114) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 936849887629803542) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 17114587295) (lf 128655075369014)) (node (node (lf 1433739) (lf 16643981388) (lf 1433739) (lf 1433739)) (node (lf 20669964324) (lf 7969930296323065118788) (lf 20669964324) (lf 20669964324)) (lf 140203773452495) (lf 136355146457208)) (node (node (lf 819738705199775878) (lf 12349341728) (lf 819738705199775878) (lf 819738705199775878)) (lf 140200551833759) (lf 3326231) (lf 1080992563630833688)) (node (node (lf 14966579351) (lf 7969876220142187741192) (lf 14966579351) (lf 14966579351)) (lf 129206509461699) (lf 3375481) (lf 139649520140332))) (node (node (node (lf 10000343173) (lf 12885590080) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 7674728324857902694426) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 15504007363) (lf 105562176585792)) (node (node (lf 5436088337) (lf 139653278367828) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925142) (lf 2023603) (lf 810731501582188568)) (node (node (lf 88520954929301) (lf 5903588682303826657288) (lf 88520954929301) (lf 88520954929301)) (lf 4765294659) (lf 3260711) (lf 1523740)) (node (node (lf 2886000675) (lf 7231844329804901122060) (lf 2886000675) (lf 2886000675)) (lf 16040730831) (lf 774702707851493400) (lf 8412616116499787612212))) (node (node (node (lf 1630343) (lf 109956800544840) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 999900283486847014) (lf 12819226795) (lf 12819226795)) (lf 1892581) (lf 1080973870792310856)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 136902151184565) (lf 16711884985) (lf 105563317338136)) (node (node (lf 1269787) (lf 7969669054559328321544) (lf 1269787) (lf 1269787)) (lf 125357748953282) (lf 3408193) (lf 15704162332)) (node (node (lf 12148056227) (lf 7305604288900155785236) (lf 12148056227) (lf 12148056227)) (lf 14161559698) (lf 105562176487452) (lf 131953475846196))) (node (node (node (lf 1663115) (lf 131954818023496) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 891820490707484740) (lf 11879686289) (lf 11879686289)) (lf 130857656139946) (lf 131950455947348)) (node (node (lf 99516071190675) (lf 81372987424776) (lf 99516071190675) (lf 99516071190675)) (lf 1564735) (lf 3227913) (lf 1026904284635758616)) (node (node (lf 4228128799) (lf 7231889363602151653384) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 3359063) (lf 810742496564248620)) (node (node (lf 11879637157) (lf 8191246162823429537812) (lf 11879637157) (lf 11879637157)) (lf 48934106603545) (lf 94563637493771) (lf 139650863153216)))) (node (node (node (node (lf 1335443) (lf 139653279072356) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 7305793441184017317910) (lf 129205167038635) (lf 129205167038635)) (lf 14967054545) (lf 12482936839)) (node (node (lf 1433759) (lf 704596) (lf 1433759) (lf 1433759)) (node (lf 101167217918116) (lf 8191327255104513048646) (lf 101167217918116) (lf 101167217918116)) (lf 8855513644349823500462) (lf 102264782159896)) (node (node (lf 18143619768341) (lf 12349390886) (lf 18143619768341) (lf 18143619768341)) (lf 9371806279240076607646) (lf 3244315) (lf 94563637493788)) (node (node (lf 35736342732825) (lf 8191246156226359771144) (lf 35736342732825) (lf 35736342732825)) (lf 44535388921925) (lf 3473785) (lf 136350985551916))) (node (node (node (lf 11074117765) (lf 12885606464) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470540) (lf 7305793446681575456800) (lf 96768634470540) (lf 96768634470540)) (lf 1876069) (lf 128655746457664)) (node (node (lf 14026940557) (lf 136355146301524) (lf 14026940557) (lf 14026940557)) (lf 106115288719541) (lf 17114800375) (lf 7084369463003828371480)) (node (node (lf 88520954912905) (lf 5903624711100845686792) (lf 88520954912905) (lf 88520954912905)) (lf 15235326147) (lf 3309867) (lf 105558753935388)) (node (node (lf 11476983971) (lf 882806691430170636) (lf 11476983971) (lf 11476983971)) (lf 14966972615) (lf 102264783069208) (lf 1026919677798481972))) (node (node (node (lf 9740205138888510980100) (lf 109956934828104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 7674737338654227218470) (lf 16040583343) (lf 16040583343)) (lf 1974501) (lf 125353386082380)) (node (node (lf 12013756563) (lf 17047519332) (lf 12013756563) (lf 12013756563)) (lf 12953526425) (lf 140203773386943) (lf 900803494129762328)) (node (node (lf 102265185853578) (lf 7674539163777948139528) (lf 102265185853578) (lf 102265185853578)) (lf 125357547602052) (lf 3547567) (lf 15704178716)) (node (node (lf 15369347237) (lf 7305631310497920057364) (lf 15369347237) (lf 15369347237)) (lf 186922681532436) (lf 229387) (lf 139653681676340))) (node (node (node (lf 81000834017446539126980612) (lf 1080992566852059208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817457) (lf 999906881764573252) (lf 16174817457) (lf 16174817457)) (lf 1957999) (lf 17046339595)) (node (node (lf 98966248267922) (lf 81373255860236) (lf 98966248267922) (lf 98966248267922)) (lf 106115691405487) (lf 3244301) (lf 139648177963032)) (node (node (lf 6375596059) (lf 7674638242969750470664) (lf 6375596059) (lf 6375596059)) (lf 48933703852103) (lf 3391845) (lf 139650460385324)) (node (node (lf 1368201) (lf 6051252714582900473878) (lf 1368201) (lf 1368201)) (lf 66526426865737) (lf 900818890580885556) (lf 1523788))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15704997972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 8191075027137100775446) (lf 1515685) (lf 1515685)) (lf 14564270233) (lf 1080962875676033076)) (node (node (lf 647199) (lf 126450682986572) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 972888582535184458) (lf 12550840499) (lf 12550840499)) (lf 132507192090799) (lf 15301959780)) (node (node (lf 47830433718291) (lf 87970862596116) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117039) (lf 3293455) (lf 1116976278525362200)) (node (node (lf 10805829783) (lf 972878683709308936) (lf 10805829783) (lf 10805829783)) (lf 48933166948361) (lf 3285391) (lf 94563637755948))) (node (node (node (lf 1409359877) (lf 139654621249656) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 8191246163922941165590) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1712289) (lf 12483387478)) (node (node (lf 1140957193) (lf 17046356052) (lf 1140957193) (lf 1140957193)) (lf 1499191) (lf 202317723467824) (lf 6641602569237720039448)) (node (node (lf 48929945346057) (lf 13289062470) (lf 48929945346057) (lf 48929945346057)) (lf 175926222913568) (lf 3211553) (lf 1080962874132037660)) (node (node (lf 12953329823) (lf 5534689831825006821388) (lf 12953329823) (lf 12953329823)) (lf 1495239061920055308) (lf 3416479) (lf 12483723316))) (node (node (node (lf 73735) (lf 136352327729216) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 855785095276511268) (lf 3154468903) (lf 3154468903)) (lf 61029808136231) (lf 109960223178824)) (node (node (lf 14027202705) (lf 16643981398) (lf 14027202705) (lf 14027202705)) (lf 106115288719513) (lf 1144050661371723958) (lf 102264782635032)) (node (node (lf 119309428072601) (lf 7969660047360073564168) (lf 119309428072601) (lf 119309428072601)) (lf 15235375299) (lf 3424565) (lf 622620)) (node (node (lf 29140078338083) (lf 5903633724897170210836) (lf 29140078338083) (lf 29140078338083)) (lf 12396576851988690042896) (lf 1026904286984699928) (lf 1026919677798547508))) (node (node (node (lf 7379382255801213173892) (lf 139651399188552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11215908654132681342992) (lf 972878686393663536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2040009) (lf 9060401236)) (node (node (lf 29139004465171) (lf 1053968771943546980) (lf 29139004465171) (lf 29139004465171)) (lf 105015911276715) (lf 3162371) (lf 83568521478168)) (node (node (lf 15944730714125) (lf 7674566185375712411656) (lf 15944730714125) (lf 15944730714125)) (lf 56630687948871) (lf 3178833) (lf 2080796)) (node (node (lf 125906229502117) (lf 972878684514615316) (lf 125906229502117) (lf 125906229502117)) (lf 1540282755513507910) (lf 131950724382748) (lf 128655074951222)))) (node (node (node (node (lf 1335429) (lf 15704997974) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 855785094336987158) (lf 1515657) (lf 1515657)) (lf 1826911) (lf 900819990092513334)) (node (node (lf 1433745) (lf 15704178764) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 7674737355146901635140) (lf 12282388627) (lf 12282388627)) (lf 131407411994799) (lf 1117018060974129252)) (node (node (lf 100615985504407) (lf 107762206408726) (lf 100615985504407) (lf 100615985504407)) (lf 140200551866543) (lf 3227927) (lf 1053967667331629080)) (node (node (lf 12819095707) (lf 7969849198544423469064) (lf 12819095707) (lf 12819095707)) (lf 119310502109321) (lf 3482023) (lf 11543412780))) (node (node (node (lf 4630683653) (lf 12885524544) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 7305631313796454940698) (lf 26941055131661) (lf 26941055131661)) (lf 15369789635) (lf 136351925231736)) (node (node (lf 3288473609) (lf 16643981396) (lf 3288473609) (lf 3288473609)) (lf 105015777091735) (lf 132507124760752) (lf 1144008873553002520)) (node (node (lf 10330573015638421454868) (lf 118761215164496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115624206496) (lf 3227941) (lf 105565599039516)) (node (node (lf 12953329809) (lf 7231817308207136849932) (lf 12953329809) (lf 12953329809)) (lf 14027448523) (lf 9060384779) (lf 900818886621462580))) (node (node (node (lf 1122439) (lf 1117021363334217792) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 891813892429758502) (lf 12819243183) (lf 12819243183)) (lf 16577781959) (lf 1026930675263766600)) (node (node (lf 10134659219) (lf 131957099724886) (lf 10134659219) (lf 10134659219)) (lf 136901614297241) (lf 25233924184) (lf 139650460221464)) (node (node (lf 7969822186296669536392) (lf 7231799291609604079624) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 55530505183301) (lf 3359031) (lf 17046274076)) (node (node (lf 10773132750418740527108) (lf 7969669061156398088212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14027399313) (lf 98965106622492) (lf 139650057027636))) (node (node (node (lf 1155211) (lf 139651399204936) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 7674737344151785357360) (lf 16174686383) (lf 16174686383)) (lf 131407411765419) (lf 15704162311)) (node (node (lf 46732801187861) (lf 139654084771952) (lf 46732801187861) (lf 46732801187861)) (lf 104466155454618) (lf 3514795) (lf 139648177897496)) (node (node (lf 1279039888305586188) (lf 7305658325498614562824) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1035937878814244998) (lf 3473749) (lf 131957099724828)) (node (node (lf 12282355879) (lf 7969876226739257507860) (lf 12282355879) (lf 12282355879)) (lf 1777753) (lf 900814492534374444) (lf 1080992565644099638)))) (node (node (node (node (lf 1204363) (lf 16644522104) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 972878684648833046) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1827033) (lf 1080963975187660854)) (node (node (lf 1302663) (lf 128658162090060) (lf 1302663) (lf 1302663)) (node (lf 20669964308) (lf 8191291225207982391364) (lf 20669964308) (lf 20669964308)) (lf 140203773452463) (lf 1117024658043895920)) (node (node (lf 819742003801809030) (lf 108862389141536) (lf 819742003801809030) (lf 819742003801809030)) (lf 7084410014100092207262) (lf 3408153) (lf 1117021360649863192)) (node (node (lf 14966841503) (lf 8191237149027105013768) (lf 14966841503) (lf 14966841503)) (lf 113263322349706) (lf 3408249) (lf 1116987273641639980))) (node (node (node (lf 11074084997) (lf 128655746039872) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 828753601639006240) (lf 97318390292645) (lf 97318390292645)) (lf 15772442819) (lf 105562176651328)) (node (node (lf 9731940489) (lf 128658296324180) (lf 9731940489) (lf 9731940489)) (lf 9076626847213796245654) (lf 1859763) (lf 98966247473176)) (node (node (lf 101715094462613) (lf 7231754255613330292744) (lf 101715094462613) (lf 101715094462613)) (lf 13356277955) (lf 3309863) (lf 15704997916)) (node (node (lf 11476967587) (lf 7305631306099873546252) (lf 11476967587) (lf 11476967587)) (lf 13893198023) (lf 810731504870522904) (lf 1144024268595068980))) (node (node (node (lf 1122313) (lf 13422395464) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 7305793449980110340134) (lf 16040452267) (lf 16040452267)) (lf 1974503) (lf 1117002667811340360)) (node (node (lf 10403111059) (lf 15705342052) (lf 10403111059) (lf 10403111059)) (lf 12416622745) (lf 136905708208312) (lf 1053947876122034200)) (node (node (lf 10404098780955983101962) (lf 8191029983444245594120) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 109964384813188) (lf 3440961) (lf 131948912214044)) (node (node (lf 15369281699) (lf 6125039689778361270292) (lf 15369281699) (lf 15369281699)) (lf 186922882998340) (lf 109960223064092) (lf 136351522422836))) (node (node (node (lf 1155085) (lf 136352864600136) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 909834889216999492) (lf 16174686381) (lf 16174686381)) (lf 130857655943338) (lf 136348502523988)) (node (node (lf 99516071190661) (lf 12349145096) (lf 99516071190661) (lf 99516071190661)) (lf 35738356211759) (lf 3260681) (lf 128653061685272)) (node (node (lf 6375612447) (lf 7674611221371986198536) (lf 6375612447) (lf 6375612447)) (lf 44535120453701) (lf 3318163) (lf 98967589650476)) (node (node (lf 1368229) (lf 7969930269934786052116) (lf 1368229) (lf 1368229)) (lf 66526426882121) (lf 1116987274648551468) (lf 13423296584)))) (node (node (node (node (lf 1597587) (lf 128658297012326) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 7674728322658879438870) (lf 129205167055019) (lf 129205167055019)) (lf 14967054497) (lf 12483354708)) (node (node (lf 1695903) (lf 125351037157460) (lf 1695903) (lf 1695903)) (lf 101167217918100) (lf 9372026984762097385646) (lf 10200776728)) (node (node (lf 13745439023113) (lf 118758396592166) (lf 13745439023113) (lf 13745439023113)) (lf 1581121) (lf 3277083) (lf 128654403534876)) (node (node (lf 35736342700049) (lf 7969930263337716285448) (lf 35736342700049) (lf 35736342700049)) (lf 44535388921869) (lf 3506553) (lf 1144039661221216300))) (node (node (node (lf 13221601413) (lf 128655746056256) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 7674728328156437577760) (lf 95119165653132) (lf 95119165653132)) (lf 23891583044) (lf 1080969472745799744)) (node (node (lf 10805715081) (lf 17047568468) (lf 10805715081) (lf 10805715081)) (lf 12416639157) (lf 16712130743) (lf 1053942378563813400)) (node (node (lf 101715631349909) (lf 828743704423596040) (lf 101715631349909) (lf 101715631349909)) (lf 13624729795) (lf 3391789) (lf 128655745875996)) (node (node (lf 12013887651) (lf 909828289194442764) (lf 12013887651) (lf 12013887651)) (lf 16040714439) (lf 864774700399067160) (lf 1080962874132234292))) (node (node (node (lf 9740205143286557491204) (lf 13422461000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 7969885243834116915238) (lf 1450033) (lf 1450033)) (lf 2040037) (lf 125353654517836)) (node (node (lf 14161240211) (lf 16108044400) (lf 14161240211) (lf 14161240211)) (lf 16711688377) (lf 140204243271902) (lf 109961363914776)) (node (node (lf 102264984453258) (lf 7969687068957837836296) (lf 102264984453258) (lf 102264984453258)) (lf 125357748953220) (lf 3408201) (lf 15301640220)) (node (node (lf 12148056197) (lf 7969714097152671875092) (lf 12148056197) (lf 12148056197)) (lf 1531272257522401300) (lf 125353386082332) (lf 864791189650931766))) (node (node (node (lf 774698310208405636) (lf 1117021363871088712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 936857586492899398) (lf 16174686353) (lf 16174686353)) (lf 62129856897103) (lf 1106006)) (node (node (lf 810731505810817156) (lf 82472767504396) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115691405471) (lf 3162383) (lf 10201251864)) (node (node (lf 4228112407) (lf 7969786148149640167432) (lf 4228112407) (lf 4228112407)) (lf 44535120453641) (lf 3457381) (lf 864785692092792876)) (node (node (lf 12416589989) (lf 6125039690877872898070) (lf 12416589989) (lf 12416589989)) (lf 48933972287513) (lf 98965106884660) (lf 15704997964))))))
set_option maxRecDepth 524288 in
private def p16287 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x140e55384ca837f06fc0e084ba848701b4121850689cf012c0d984e6830709240c18502839f06cc0e74b45831e0ba40b040c38186062c0514b4393ca0e144f04b41877e0dc211bc24d046e06de0db8222806f00dc033465d9682190c1a8865c96830d4c1a6864e967f1294276859c967b0e241c28a208a83047c2a04269805a09a229bc07304aa028a024c0490a6d1506065816702f2055a0a2c0bf028a019a134c39f046201f42a08268876f063406b811886bf0edc1af4b3b831e0ba412a83168aaf151c2ab424f849e0c7259cc57d08812cde13983328207076414e40fd8206003407e4b3584aa0c6a170c2e109ad0d7e19f836c86ab0d54008835e966700fc19c83569663153414a4b2f896e110a596c28705e52cae2be843e9653079c1514b27850e0a8a592c2d305492c8e14282a09643087417945998b32133258fc3f3163b2c641ec4b1b885a11ca58cc5710b3e132a58bc27d06652c562cb84ca88630d2421f442f886210bc0114b138916028a578caf106492c46131823482db03bc0b64b0f843a11d2586c21d05d92c2e139832a96130ecc1e880a2960f01bc05c80a2960b00fc0404b03886611ca536c37b070229b2580c03301012bfe038841301462bf6009815a95bf101c2154ad585960462117c0af048e06d4117453989e2017221cc43915bd14ce0da8247042e14e429982a915a9147e066851e95f7130c26f451186860d0425d410b8552032c56a851102152be6142829c95ef01440c980a295eb124426f4ad9890611da012c0a7004a01622d3c2ff0145169607d810301a60a722d1c4850145149e067811889f7068403d84fb0a4d0ef61de83708b2710b423c450b8a1613f22c7cae90341161e1d8836a8b0b0cdc1b5457f89aa10322b0c00515b1097612e849e8a3b00740f44157821a14740ab433d8ac20c5a117c22f004a0cf22bdc193022d15e61df833706d9158612e84de8a2713d402c433d842a144c02c433b867a0cec25d42b9819e044a158c2b1096a0ae2282c1730a0907ae0b981ea80bb011c02e4059808e016202fc04700bd016e023805a80fb01a403e415780d6055a0acc06b02b10436024810c82170124085407b80d201ea10bc06d042d15762d385608a7f169c29f452f8b2614ba285c5930a1500162d1800489cf168c273455b8aba156a2a6c55d0a9915c62bd85708a4715ec29145778b1e16122b2c58f0ac915a62c7857e8aa315442bc45318aa215a2296c5770a6114ae2c3852a800f169400344e98b4a14b2003c4e9000d139e273800695ab012c56a4acb80e62b2a564c07315910e5e03a8396810b01bc042439980ea0e620f9c05303e508ae039822a844701cc111422580e60892113c073044d06f603981bc845301cc114436d80aa0db2088c05102210466028811880cf013c033408180de020203fc06f00fd020e03780828227014408940df80e2037a0adc07102b5057e038815e86df01541b7437180aa0dc255bc33f156d0e3e01c838e953f014c54f4535826e2b7209ac18700a204d429a4adf886e008a56ec0cf022b014408a453b830e045e02881168a3f01ac28f437380aa0dca28fc159042e14ec28f40c5818a0f4a001c17f0005146e2d1851a8a0b032c08e810a86bb007c1ae40898a0a0222137c26f01452b5e2c8855d0ab60c9a56ac24715a90e6e03a839a8a6f022456e810c8a2713d429c45098a12022227fc08909fe168c278805c83d7011c091810c800b13fc0444003808e144c2bb853703d600140018ad68a27011c27c851315bd1476287851c8a7b15dc29e4af380a2065408945018a0202222b3c089078e159c27f4ae395e20c9a10ac06d042914ee2c3853a847301bc05d823915c52bc62cc855695df2bbc07480ed0ea92bbe37b80ef0d45166e195813f065d13be27785708b33166c2cc45078a0e02222b6c5a70ad907d60fa82b295db082c1974adb866602e456d4aeb876a028a570c0b715c1163604680930b1914ce2c9853295d314a427ac59309e92b9e04f831c95cb0a54569cad309992aee01a8aba89f7169427d4ae3807a01fa570c06f006601fa281c50301110abe0c98051055e045a56fc0590002042a2a0c4fb0b4a150255ccab90111143e2c9850e95bb143c2c985029573141455c810a95b701bc2c6450d8b46143256cc52503410576038815c8a6b033c08845118a22161c29a4ad78216016428685a309e12b560da81ea8b1b00ec03f44ed89da16320b0c07102c113be277859e95a7165c2a2c5a70a8913ae2cc84eb0aae0c8a568c25f064516a6142829e8aa712fc16484d6855b0c9415685530a9f16a42a74acf82120ab2566c4bd09c1146627785188aeb16a42ba45478b36151a138c28104e2028a21dc01d003e10ea565c1c104ae0892564c25504452b1e132819f064d2b161f883d69587003400f835695830bbc1798073036e09541124abf86020bba555c33f15552af6168829c86d701541b54abb809e02fc09e80669573161c28841bb850e0a720dcc1b9037612ea55bc055076e0daa55ac0d507a90e3e05f804f028a0e3c0334ab3819e03ea558c4bd09ad2abe06182828acf168c2b34aad84a2127a555c075076e0e5a0dec1bd04452aa62668aa78882165c2bec5a70af92a961e483cf01452a8e1fd84ce81bf037c0ad4aa184c6129a54fc1bd04a607ca119c2630465) (q (ReplayFast.packedGroup 6 0x29e450880cb0852242c51c83e503d5144e2a888f900aa144c21384250b1d245e13183268b1f163c1c48387151d163e54883851535144e2898055122d144e47c837500aa014428989970b1e05cc511838513f228722c7c8f9027e04a405680270b1d27b604b8afc8a27144c0b9805100aa05dc20c8a268a2723e409f8129015a009c4f685130a5127b647c813f025202b40d08997812e004c02a813f12ce056c49a496781160024040496580da06d400344fb82d213ea03dc02b015201ea4b1c055009e24e64b1896706ee259249bc37712e124ae49c8377126d050e4bc837712f904fe0a18551027e0154027892b130626041bb8423130924ae0a18551027e004c004842313ea24aa4a9c051009e253c4a0c37712a5196e1ba865a9257013c5b98944828704fc21181428a17004c0048100828724ac1c2850b027e015453f89f1028624ca2c7c58f00b124ce009800901f501f6118807c925715442858055125515fe1f285c48a170dd409f89330afe0dfc1bd8551027e015402889591422142c0918429147124ce09f855106f60dfc499811b0286142e1bf837b0aa2142c1ba809b01160154029805112b2284452683d3000212b45324933884627b22a8c37513f1145649f89e306fe2792208c5150aa2104209fc3750136022c00a8009027e25044cb893300aa013c4f5c9eb13060e1c53a49eb87020de44c0499792820dd402a804f130e2a044fc837b14f525061ba8015002600241ab8941132e040416b80fa936f13bc1eb4941802600244a0810101f60b6c54e89438cce0ff4341494180aa013c4a08943070e27aa4a0c38106f225024cbc055009e251c4f9837b13dd04fe285840f132e26dc0098009085604fc07d45b186fe24ba000c3ad008a06041f285b1015e0914002804909e2000402c49b780aa26dc4fb89f3071227c24fbc38106fe27da4dbc055009e26dc4a149fb884e05424cbc05513f6265c1c0837f1511265e540838914fd142e1ba850b132e29f41bf837b07022cba5bdc20b14f52cbe4fc8a9908322a5253ec50b132e0dd402a8a7d165e0e1c1c489f9151d2cbe02a837515360e144fc8a90926724cc1e94a7d932e142c20c8a7c95a718dc1318674953b0fdc1f8867695171a5c131864094fb0dd402a8a9d070e29f24cbc50b06ea015402789971516266c4cc838313f22642545c04f06ea2a2c549c99f06ee27e44ca4a8b809e0dd41be837913f2264a4fdc055009e260c4c3837d1309265e2858419132d26765698296932f0dd402a804f134626741bc89f9132d142e4fd850b06ea013c20b8989028615fa32dc65d0cb60d3c3354a8389862cba4fdc50b082e27ea51eca3d06fe28fa53ec01500120d5c54949fb80aa004c00489fb13ea2a0a4fdc37f0846004c0048a8b13eb050c07d490b94f2107453e450b8a1601540278943121627c41c489f3082e27d24fcc01500120d5a485c0550a1610644fa450b8a160e041bf89f90832242a4fcc9fb084627e2517c12507c617124dbc94706fa25124d8c2d70201256653f893b86f629e203dc16900f524d649a8a2f02ce26da49ac16902c626c2499c45d06b123e6027805511f124c62fb860903961a3a47ac5450529142e02788f481e703cc49e893102ca24ea079c0f3126a059c4ac40f382d2058c499407b80f6142c0794b79934a260a5a6c27906650f6e1ed856f969a15ba5bbc64501de175a5bac04f13012dce02a8b7306fe0e144f54b7380aa013c5b8c94306ee25025a3c051009e2d1a4d2c37f070a29d2161c4bf05860ab2223c055009e2694223899a92af0154028804f1346255c1f1899c96df261c092894c968f2cc45a3893f00a2013c5acc11d12992d1e0288b31009e2582598cb31024604a44e44b3193b2047c5004a15823e2852318c545052d18be3178630965f014c028830d051a0aea4d3c1e7165e0a72156c05300a20a1415b417b82f205ec1564033806602dc033436d877e0db2491c339072d1d4e26184e088d701b4035897705d225721a3c3470975055e0bc80cd02c604740ab4399877611ac1a383988e4b1c9449186a101da1d4a491c0e901de1bd2392c6b90e4a03ac3e346318b66170c07785b68c5f18bc2e780ed0bb118be07580e90bfd18ae59585968c4f12fc16684d68c472d6414b460d89860c1427145fb869e10fa29bc1890a6d174e1a88b2a8b7b151c14b435d801a0d72299c03f0109147e2208b310b050a662a28298855701bc03981e7047d091e0ec82a4803316f431785fb0c1a2d1c00c82f5099a01cc03885950a9e248448689130556091c0da81790a3d006631885fb168e025403980190ba607cc490891d121a14cc49145d389821384246862a8b7b18345a3806f002e002c03885d30c4e2dbc204862301f616f40758109084a269a5b7c5fb09ae12f43184b6d81d62d4a5b5c2f509c12da61e284a296cf06b41994b6586a610fa4e8c35307ad26a64ec89d102ca26a25b1c0ed16bd2d860778b5f852e15345aec5a109952d6e2208b598ad215225abc06f00e609e411e4b5581d20a5a2fdc2dd05a216f42fd85d301d20a5c2a585710c462d4c31349c583962aa24d3c9c5134e05944e34b5387ea0f625a8c3d9169f0a5c2b9c54d0ae52d362b4843e826f01d40398ad8826b04dc09a832c9697076411f4b4984020cca5a3c01701260462553c483095d) (ReplayFast.packedGroup 6 0x11025a2c34f004d2c062c1857d0ab616241918b0109492cee0fb82b695af2b5c2534b2f84c62a8459783228a2f151428b4b35959a0f0424c43a5878a0e92597c4ed0ab12cae26084e0960311f417a8acc8cab000432a4aff85e62cd41774afd869a2b1257dc27b065d2b8e25a84e095a30b740a94acb801e00841ab4ab984c613aa124c0010b81000e50b8a53130e299c4f38a7304920aa408f80af000507fe19681ff065d2a76038807305e125d64ba8a9295330c041964a97951617da549c30109c529f622f88e494eb0a3418682ee94db0a3418682ec94cb03bc14b4a4d96c21dc21b0c26309490c660fb8318828f051c1b04a3f838a2b9251cc2f305de28d612a8224945f12dc1764a2786c604245094a2184be13ae27584cc86370c6c176485986a60d4442c4a1586a62caa262c1f1098927e607586ba86c30c041b049f7897e0b24159457387e215ca4fac2f515a127c613e832a8f6f11943db49ef84fa12ba137c27f04dd26e625e84de936f072c28f49a3807a02124d0c1cb05290d1e1a28346932f0a3417d82ee898b131418c498f81c62c724c6c03d0101262e1a9862b099515fe1d7857e931326dc265497781de26724bac4b5157d259e0778653852e194c2a5496586a6009a4b1c30d0986138a4afc35307b525760ee823a86c30d84271495b830a062417842998532132a4acc2c50561255e000865892a7000432b4633800218ca0b0c01d02c1250e57184ca926f09dc120458187ba15c42c0492b8982114a485cb610ec523e61f983fd10d51bb61f888d08d4b0ad4346c18d01ae056a2b9c57307b1051e18081468ca715c41ee44ef84e613ba2d6c0ef01da1a922a0c3e50a810a6614c85968b1f0d44315455781de0a5c2ab83268aff0eec25741b5836a05422a8c351158914be13982408a2703bc5a8450f87e62d82286c68d0002118432a4505835a1032280c279095d13f60ee844289f700042fe44ef83ba0902256c0010bad126e0008644828f139427184c1028d126625e84e288df03bc236cb4f07bd060e07486c481530004329402b815200aa025c04b030511ae0c88afe821705fc085407d805a01f20e7c029039d10460c8815a84a711b456541bd84a606f21eac3c106db095c0514361896a0bb219ac25f065d090e12184ef15450c6614682b2848703b45a94215860a1d4a0f5c28705dd06d608b852702a5055e05e8082828f0eec12b846f0939050e1f983ea827f1c4437683530df102de05b8b00821b112c1b640cb86322bec18b40a78932028424d4089843a08ea036c01106d5009e31584cc8003014401380010a2601b41c0837506f627e4510406d80a2013c1ba895506f227e44a74027884600041ba851313f2009a017c4fd0a5e0742013c05112a60dec1bf8a1e800300bc000802709aa0dd4206402b805613ea017c37513f200ba02cc2a9064500be00084230a26016402784ad02860004013813f005e0224122814712c602cc0a3896302360b740b980cb008a16b405381a2805f013c02c8513000200bc1d483ad082e2682017c04f00b212b428981430002009c0a3896306420c7c086892b011209140598173023604fc0458045002600240178377131601b40d0816300fe256c1168b4512ea06d410a853d048501b60b980cb009e011429480a70a1e01b4035850512ea256c1538b3a805f051c4b183210112091405981730236032c02780451326263419a802f02ae029c280896512ee0684027801302c62d144ae4157863e026404b804f08d60b2c18b410d8a260164044804f095a050c1228001004e051c4b180b302e6046c09f80cb008a01a40b481a1014f14a4292850f000a0d84086408980a6013c49b896c80b30164211800080b3144c09f8001004e0dfc1bd814706ea025c00989f9082e056c51f8a97146a0f940ab404987aa12ea000c3750a2601241bf838106f600044fc8a948003144c09f8049023e013c07180510002052c2bf841906ea144c1c0837b13f22a62000c551084204fc024811f0a260dec1c0805314b62a645bd800114d9012609f80490242144c1f180270b8a0b8c4a14049827e144c0718051009e0164053814b00920d842e2404980b2013c09f80e300a2029c0a585ab12d2014c4b980270a2607ac15382a9131e05cc029804f12e6032c022820b12fe09140598089009214ac1f289570132025c045804f0346068418f816306362bfc4af41eb8b5605cc02780cb008a104455c80b303d5029e1ba804f0a26029c54944ad8416009a208c053009e25cc12281eb841625fa053c0590a2604fc065804f0842268c0c083ad07ca10442864059809e144c09f811d12d215444ca8377084e267a013c13f009e009c02c80a7023e04844c340a780b2144c028804f129a0e0450b4059827e038c0138b47009e144c0288059129a0dfc2148a1480b304fc013811f0aa2013c09f80e3004e2d1c2898b7506ee10a44c24027809e009c1ba8059130a144c1bb89f9130101660138513027e038c028804f00b210a42108987029e26241f085c480b3013c0288027129a144c09f80e30292258451785c5130e0f9420e8988804f009c05780a700b2259c4dc405986ea026c0458059095a0f4a02cc51306fe0dd402a89f912b1009e09f802700b215440f5450d83020f9408641eb89e21434289837f06f60e0409f805114f6))) (q (q (ReplayFast.packedGroup 6 0x1b6c1f986dc825f042409741c38442070a12cc21104b207ca549c2d509af0a7425a84d683eb0c140fa4a478186138a522c30101862a4a0d4c1a90f69162e2c584a291eb072c47a4a09948a291c1548a088f6b09ec19944958982104c24a84de81870cb419580c309c11ec6007801d01f51ebe3da87af06a61ec25e5c48304292f26169829c978f1304271433d867a138a555caab07220ebe1d783968a2f0b64081442f885e079c221418581a206140ad412f81d204bc28b829695d714441b74a95843a08fa49bc1db126d168e24184e081af0bec4cb80d7058a0ad2243c4870b4528ce27f804117650b0614282c101ee0a82516c4d1025e14642cf47c983b226ba0fac28509fe0af40fa832a8eaf06ac56f4727803e004407c412b825603ac076872682571d5c07487c8824f049c3a880e90f89049e07580ed0e4504865198121139204ac4a64121824e048449f49f78eea0e144cd494b945a27da354c94b0d51280623e8bb08a5b0edc17744f987e627420e8c21d08f105860c28161139e02c6068815a814f029c24f83bb08f100a60d980290162074429684f893530b2c198499f885a110a09dc13b0225031e063899e84570bbc115499f84a22baa4cac01100cd25860c9811881b7036406d40b1816201723bac775132a0dfc54a477586ee0dec4cf471b853a16a402080fa80fb01f44d446a9947625840938a00825b049c095812d138d1a9e2cc86fc8d371a6c353871d01da1c6a353c0e901d61dd234dc6a90d3603bc35349f980860402394c2f3031e0bb22d6c1a5085516662d689f90e51042e08f810a818303042cc4ad582a62b540a54b4b87e60f62037c06f00e62d2a5e2c071003125fe03c83a6926b24d44bf4bc3860200625c7c0950126006418b4b2d953a0062038c07300e22cb25b7c021003e0a425b5c07300ea164a5a8c21d01122cd611f80bb01012c060ec823a817f02fc01b4af9817a0ebc1e94acd88021ad2516c1f9065528ae0f98210940f06b45a8414d8296083c0a649f188021c024eac2d113e1062e0c5818512e926d61808b3509322b345c78a989367098c58049ad81a6008a262c3051615129e180832a88230c3426242f184c61294191847d16d508c601d8084832f0714554417d878a129a061c3c1018505e60c8819682e305e40b8817d140d037610e82f105da0374208407d935a01f411849af857e2be24d6c169046126ae053849d0782138a0b3c3b106e1058e4d5816702c626d24d5c9af02d228b24bfc9ab13ba05944ea42319366058c4d6407d82ce28aa017c58b094d00b60168231005e01f22a1c52b0a85252e5b7812d0246285a092c125025a048c5064125929604944bf401b80360d620dfc1bf04452f061dc8922977f06fc5644bbd811a027c1e94195832a045a538c021003e0a4419d4a4f949e0aa4538418d81ae06325ddc117022a02340068066977300cc108463181da18c25dbc6d9004603d414f4bb587720e5a356c78d0d5915fe2bf848508e52ece15e85a889ff0af457c422784f20cba023c04709fd07061138223038211ca5d8c42d08e92ebe24184749717097c5c5455f8ada157a5d6ca53055229ca5d5c433161d2ea6000864695d32ba402d4ba786920f0c1c8495788ce255a52ac2dd02a114e602a8053149e0f9452a44e78052139c29c4ba581c626725d1c08104812e76587821d145d01f6055807c859f12fc1678b9c82f705c40bd4ba180862b0c07d4599806a019a24bc4c1092e13822c5c5990b152e7e25e8b9d8812135a5cdc04306ad2e66145829e972f06bc5ac4b9585ea2bc657884cc972703a45af4b1389122c4a5c8c3f316322d4a5c7c32b018709440614b5986120c1c0514a8d835e0cba519c9e7130e047c50b45419502285c4e189871466279c2a08a8c966311d40de845281c312cc25a80e094df12dc25882b490df0fcc4374a6b890e09342574a1f966225845ac893e940b01c403982f282c30584111497d80ea25f20cbc19705dd0936126825108e9277e1268222831b063408949cf850e0a7a4bec3390045251e19c857f072d23e647c89df128e048c4e7496984f2090247cc8f912aa04a450248f9823a047c4b448a584f208ec197886d84aa08aa1a2c345072d20e64be8a6b06f629ba06dc0db09751c1e23c848704451b66144828b00451b4e0ca81508da31b44369432194e6299c1908a3a81ab131c25d40d381a6035425d45a7851e0aca17ec2fd0b4d1b4e36c88388da31b441f986d108021b4a37fc70707e6100437f4841914a23e23c9c3fb0df11b4641983fb0da11c1e37983fb11391bee3c987068dc71bec37183ff07ea21b236cc84107ea1b6250eca1d07fa10043704a1d90c2100c37b46f187fa100c378470388061c0a3c6c78d07e61004355478d8f1a0fec35448f991420fec37b48a587e61004381486591f221841fb88a08f2f1e5c1fe83f310d11e5e44e83f710bd1e4e3c9870307e21b823c9c3ff07ea21aa383c8a10dee0fe443046fb914a1bec1fc88648dc71b8c1f887068d5b1e4c3cb83f50d59253e50f894f06fe28723f0c7e10dae042441f4b8d800217ba5c5c1c504210cde19b836e97130b4458b4b878212285a5c2c10906c60faa5c1cb7505392e0616a832c96ff10241704b7d882613925bdc10912192dd60ea81df00452dce0e28abc96a30b7458b4b4f838a) (ReplayFast.packedGroup 6 0xc203820b05d6014c0288a4b00b2283204cc00305ae021c2328099099a165c2a2856d052e2d2c300409984be0bac04c85cf0bca098c57285cd015f07142e880890bc1026612f82eb000603bc30382630bd617e43e982070111021e2328003010e0b8c00182eb0bd20264057819905ae155c30440af800602bc16b8608815f0144027801300120a4c0808407029502662f484450236000c028804f0026002412f8a8b0bee0b5c080860901de0a5c2a585450a46155434c80990caa052a04cc2eb0bd2026c04c819902de05ac192807702aa0bd431684c505de127457140878006116c171869080b70b5c001404b87e62622022c4070c26011430c84650c2e0bac001808b0012082c266859d09da012c1e18aa1010217b430a84c50c15012e2cb856d00aa013c1c883490c7e1842022c2e3000718dc00185c3008a000c3334045809e0144251840702a2011405780b30006026404585ff055a184402d83e3010e012c30f405b8332016a059c0030cf502be02284a3080e2e940a7408780aa01445098a1707c2286202dcb9505d50116001810b0ced000e31b84a302160bac028804f0006011430485cb00b6101c0a7815101c606641928055009e15542ac856d09da0f741a4839107860f3434b866315420d4c2fb89a70d1d016e17a862d13da07aa022c0030c6e01142db8013001203ec4e785ba808b128c203814f01c62c7c251840704ce013c0288151012e004c02282f50c4a056c0f5404b88d607aa022c63305d5000e31b84a302160bac32d80f101de038c1ba805300a2000c1f784070b96171426585a10ab6011420780b3015a012c29c8a0a8097016c27b852b0b560154028804b010e0eb40d08a1305520c92056c0ad015e250a025c05b09ee13d4295804b064a05dc0d040b380aa0144027894d07ca260a022c3ef099616842ad85950aea013c1f383e9008a0c9419181730166068429484f500b623da022c5ab00a60144027804505ea05fc15482b112d614e42dc841f083a0bdc51b8a51015a0ea42b0400386ea053c2e580030b890aa6029805105ea0aa415885b88007014402783f30996285c4c385a10ab6000c0b980ad15d20682001c05300a2013c4a1832504be0bd4001465b852618dc251810b0026002432d865d04ce171407f83f313cd099e02882668cbb042c25186370cb60a4c02882670b95196e1f78b1d0cab101c2e546419392278c1f289e88c7b2eb450b46378c6e046c009800901f62d1a31dcb4b0cfd18e60dd862c8c6f025c045811b0361153620083fb0ccd128e08584a30936254c028804f0a9a092420686a88a9b16440718051009e05441f78b1c8947126c0cc810b12a60bac2a68001099e128c2cb84fb0ada186c4e786470c6b038c5a5463383322bc22c8c051009e052450f82488947132c2cb854500a6013c14a8b8b12850f8e251805500a6293c15483e314a5128e02884a3141e0f8c539454d8a9a0ff41fb86668a9b191c1f986448947015402980510945042e4ab845908be118c23382eb0132022c029804f00021954327854d0422097c141863309f618d425e8ab10216105c26f410b813602640298051009e11f424e84a5043a16242c885450ab60a5c48688f7123a248408583228c6b119c000861a8c67118c17584670caa000422f864f0a9a06ec30d454d838a11042c1854d052a13ec0ec89b31719175632e865b0c89128e5278a1a855b130c15642eb85d618cc25184670c8116fe02a80530866123449544a3899a165c2b684a30c7a18e42df847d0136005431a863713a218ec1cb8b1a8b7f0fcc31b44a38c7213342cb856d094616fc31b85430ba9128e02a86330c7213342ce84ed0b2e15b4027840709460f0c1c883490c6e18fe1f983d685d718fc2328632837f12ec17581be8b330c0454e8a448abf2d6452341a985ba06a20a7c04f00a2053a12bc47308f2095c0df4133833e250c05781328a8703ac5a5451b8f5e1f1c1a687bc8303137c18e417187720d12082c10502e605c40c08a3089fb10b427e43d187a212ba014c92f123e23ec48d83c50051056628d8158898b087411e44ab87e61e4a1eac07307a9123e18082ec857b013c01a89ac8187183418282bd01850f3e2558bb087170fc4562855f07150b36166872a8037002c00d43bf87ae0d244cf43898b321a9c3ac80e90f9504b60ce812d1279099e0048013009e099a1c3c48f1605099e080814e834702cc133854303450a3e56189f8824f049c37980ef0d6d060e14781830d610a3e07480eb0f49060e0c1873301da1a720c1c0ef0305096e05b821083e72a7c0f9825b1761035e14780d687072f0c5964381879e1d5a13cc2c5098909a613c823a817b02f458240ab815609a21bec6db0dc50db62398479077e0db205cc0b916090d6601f833906b10de61c1877507020df41bc8992870727dc1c48387070626621c4ca8f071226424fbc9f7152129fe5bc8a7e8adf12c425b8aea89030fcc2b7426184c21204252490781d6241a5e9c2c5148d28b60848a2c97a3174c58a456f8ade0f5a5e7c2e3173d2f362b785508d4b130c53a828d061a1a9259fcb3f099925660f88958972303ac58e4b8787f62e1a54dc0eb172127de4fb8a9a92bb09cc4ae485d891a2c0a378c8a708021c2236ec47908e6095c24f46db8db60fdc37846db8db60fec200885c8db7)) (q (ReplayFast.packedGroup 6 0xbd419182630f020874587847700b310dc5da4053899a16742768045105221cc3fb8b3f06c2097c3c0821d01122c040e28ae50f65011600087f706022a740228415082621cc029887700b213842d1847d092621d40518b3f035e0cd202cc001008a21cc20984150fee0c0454e84b5091e087c05181af15f5014e00087f706022a7416f89b480a3087c247404f84262802022c7f70602126442f886910ee1d041f98b1d01d603bc36f81070f65004e2ac84ed06c10026174815c8007036c08940018006013c16f800917520004004c467009d0006029804f008a0b0c00085c10c1e042432285c100a2004c00480fb0bae03ac482404580a6000402285c080ab0dec52c405380b6013e04b80090026016405480f900a62d1c028804f084a0482029c05300b202a402a80ac812f082c04b40ad8b6e18bc5af40538012004c02c80a901f2025c2f486830c12082c02c85cb012e000c0298051009e04845a383ef03320ca4158812f0c3102a604b800305a202a410182a481530164499409b87f628b202cc09b012e02b402c80b307de038c10184cb0b2e15b405781bb0c76187a04dc0a902160fbc04d40a98152042e04b8203041618e402880970416014c001804f14aa0ca41588619040609cc4a98a0908c224c2054c0030d3202a4316410785a603960d6832c815f000c0d680ad00a2013c2858148815b0b740014097815e039404b80ac81ff079c12040978006014c02782d108c2084404b81c500aa132c2cb857d0ada03fc22085c70cd6150c34040ff8882177a057c0e5015a000c05780ff099a165c2b682dd0b6e17fc30085430b9d03fe029804f042211840e28aa90c0902be05680e5099a165c2a280ff08c213342cb85450bbe26842e680af155103fe14a8b5514ca07140018053009e170c16e821081cb0394083868f01fe0714498862d01121a4a083c461015903fe072851f0c11039600182d10d32129c31640ad92a603940568003002600245b380fa81cb000c000849b05ba0b4412485fd0486191a056c051009e02cc00085c1015a0482059c00300a2013c0d68148815b000c282833281530b4c4e781411531026e30486770a2617a204cc0eb12bd025e0018051009e06b42038a5481170dec520405d86a22f3202dc40900b3000c028804f035a054202ac54d0b8a0fcc2e140458236126c000864700aa01440278013001203fc27d8591024203b420f8640802b0a1c247400380b6005402c8003080a17a2001c04500b2004c00480fb0006017431785d1010f081c593405d80b2176c02285b31546165c2b68b530bb101660228013001203ec02d801507de101402c85cb0b8a170c26585970ada2d2c31785bb164e07140f08aa90b8d016602d8015012e022c02281b10026002407d840505d601641f78003000201540298051009e067402e866d0b5e19dc333808713fe252450189c7015a0d9407284e7040e27f2043c2eb1546167c28c80590cda16bc0228013001203ec04b808b036200541f7800300020154029804f0212041c30882bf0bfe18bc14c8133127a275c4ee836509cd0176175819d012e022c02281b10026002407d890680b7005402d800305b20114206405b8006011400a805b05ca000430d80011506196202dc4d50005016622d80b2802b000404d808b002a0164043865100ba0f4c02d4087802a116c344405d88b2116c32b405b8002005402d845508c2194202dc055009e016c1c88349099a165c2be801508b6021a02dc4c900b2000404c4059802a000422b84650ca1005602c8015008a000c175805500a2013c02d80a90b961a3c232820b0d2e042c2fb8a9700b9042e00182070416022c0048ba28153119c02d405d825a049456b8555078615f4218839080b70054001895305b213ec022824905d6025c0458051009e004c004805c80b30054230845f12a5005602c805b0a1a042c000864f0006000426685a10ab60114124820b025a17bc00a800906ae13f4054410b80b2011408584610b8d042e2308059021504b61758051009e098c09289168217011404b808b036219ac200804500a2013c009800901f623e202dc0590002119422e864e80b3016402d40f187f60674516405b899a165c2be843d00b62d9421f867508ca175202dc00100b6190a02ec1b1095a03e4074812d11f1016e232866080b30bac00184cd0b2e15f421e84c9088a011402a804f0942110421f81c500620d2402d82e50526016412f826504c611a41c883c30b1601742a685b50b9202242dd405d88fa000402980f100ba13cc27481cf123d03c6029804f088e25ca02cc4a1087a1324222805908d1016e250843d0992111423484cd0b2e15f421f834900aa013c1c883c30b1611f402a804f072215f402d867b16ca199202dc4c30832137a022c0030596000c000804500b60b8c32b405b8002011402d84fb16ee267204cc09908d102ce00080998cb216fc05440458006081c022800300a2013c00980090165021e21f868a808b0664232804500060b8c33b82eb099a168430f855b064e097c04380890ce1021e56985f280b301540278027174e00ba022c087013201142ed82eb000603c402c82d70aae180202cc3ef0006014402780130012066402c40f185d6000c028804f002600244a181990167101c02cc9b102950116043804507e6133c2d0855b0132) (ReplayFast.packedGroup 6 0x37c26584e70b2e00c402388cb142a223a023c22b01be132c27380310b2e011c3878a150dd5011e11580df0996139c01885970ada150c243876880630dd4265859f0a32167427685770b2e15f40ec88b30ce61bdc45088b7100e2c9c07184651176098421f84410062011c1b3847f0891139e2cb856d106e137636b883f0a861cfa256c40d125108ae26885970a8a1f4c5778296833f2a7c10840d9822a045c1db857b01b2007404e822a830f18d4593413182622eec5c34131970e045c56e81870751026e5a784ac808f042404d81310336067c02344ad8d4612b439b44cf8476090454f8bb8898b1d0c2ba86a30eda2e143ae44b3899211a2256c0a50135014e143805285030c041404009831e0022164c2c912950aae142871a84270aac10944ab878a2a8224ec0430b49126e56e8b9902290fee1fd83f308021b1a1fdc6c507f6200a243c74b13161d5206fc0df090e050440a448781be116c0ec8487164e038c264837d163a22aa18dc7290635121e22a845b099200141be849a81bf115422b80de886b121c00242bb864e10d436740df81be237a0e0c4a30575037e06f845b000a127441182d7037607140e084a387ee0ff4453449d81be11aa243c3f708061c2221ac19d0e750c46243883a81bf130406f8285057e07c4159830d1029037e06f8bc508710bc60ef80430549037e260881500e20a1c18882f105ae014c0dd84351582037c25d42f188b61304002849d09962114178879a893b0fdc38142f18b42156c2ce84ed05e1126e40d84cb0b1e201a247c8bf07e6234a245c4b716e61102243c75905c61e52235c8bf0e321dc454d88d2888f228408486f686230c440bc8bc680270b5c0bb80128383140c4744013838200740094445835a041c1698065086110e616881cf898212540e7443182a2054c4b0405385ae014c4e7442f85ae06b408381b50326295220cc1df01ee2c92202c4ab1146100438243f5835a2b421f3c27305f90f9603e86a082a7054c067815083a7003c0e98ba283cb079407b8b2684df137413743e3916a10043894271851209c21f0c403172505fe0bf832e839f090c13281cf0f6908f611e823a87ab0aa421543cd9762164c1e3c491072d0f0606980fa86170c4c2458752856307844d7410f821e0c2c158404b80961f3a11ec98d04790ea64c389e7025228ea13fc4c3062a09fa19ac33513e2227a1d1c2770111072e0e5869a87430e8435983fb0f850e861f98acc873f1bc41f983fb0df90e7630683c104290db60d78365858a09ec198434585f60cb219ac3fb07e61bd2160c1df05810ca60d787b4864b0a1c55e82d103be2b044e7830f81a203ea17ec2dd16cd0bde2008b90857721bc433413382662c0a0c6c68d057502ce0c681ea80b3120c2d180b300b10bae4d584e085d3130412a42e3833a245a001c00305610b0e135827501450ab6272818901950aa6048809f0361000600084e085330a64154839f073a26f2154ca77074626fa14cc9c1150a0e8453c4281860a2e3c0e8427f882a138a137c41504de2a340d042718f620a8a137c28104dd035e26189970c1a035c20a815a84df05ac0d08b7c830b0c040f582d3153206144e74267835e028a00ac30103d6005414382d1094e2a64081826d02c102ee05d8082800300041ea42658002157a12ac0010b310926000836c848700045234235800209ba109c001085d07d60008486818f000406341d180022d620e7c001172d07060008bb6834300045894199800225f20bfc00105f905de00086d882e700045ba4171800214da0b7c001161105ae000827081470004051415580022a92011c0010045053e10184ae82970714054414985b62e7a0a0c28705ae040a099cab708a5036e26180da825f038c591412d8802262a092c4b5096e0a242d18ac9175d042e2198b3081b700041828bd28187130c0fa40b384aa07040568bbe80b32b6402c8bae815f000426180c2815b12cc1a2817115e9021610e8a2f03a100f60428533007a267a054c2d7037500160028878814b038c5934097800210e2029c0f5002501162468baa802700045c1400590e6004c25e8877000a11f4241805310e9001600984b110e61fdc002821f08e9001600088730fee004c2588b0f0f02011441484bd10ee130c3f184c110e221a432586490c9a02a404b84e5082a028c05280ad04c62ae402984cd005e092c17c847f0b2e168428480050a7e156c2988525064e0f1c239847512460e5c109801f046a046403c83a3121e04240d040ad800202a4326809709ca1054051887504fe0f4204bc001015221cc3fb801309622c3c3c08045105212f443b864d05ea0c4455c80a3012e21d2054c8730fee004c2588b0f0f02011441484bd10ee024420984e505ea2ae443a857f0e82082c42b808300f2240a009c8730fee02a4009841315e902a6187805b89261382009c04510521fdc02d8877015221d405680af00262ac45cf841f10d21b7c4b184990fc615ec5bd4013800211f40cc88730fee082c0098781043a13144ad8b068027004c48b40af80b621dc056841b137102b602d8877179e21a436f804510521d040ce885f122a0fd426a89188153016c231887680b70004022882910e619343fb805b10ea120c2d182f50622028c04bca2107a1016e022882910e61fdc26685a10ab6014c23e84df09c2)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc12e80cf06f108be55b8b410ade11ca067c099027a0b4420680cf0656134c155822f06de0a1c28842ab85a2026a12ec09905a20ccc214825902ce27ac0c24259813204f4168807f04b20a740dd82a5042212d42d28451089a00ec297810a84b304f403f845505a2077c0ea81d904ba0964002425d88660d6c19c8479003e0e1c11180fb139d096612c813d08b2103403f8379156e112c5814259827a115422c837d081a0b44194835507a60ec40f3c18500090266168813d00fe09f413d827304da080c27f827102920a740dd82a5133e12d425b89df0b4a004412e825908d22a4c04c81e7055d026604c828109220c24209818084b32f1413e8459081a00141bc81f9177a096212ecab7021a11ea04cc9df0132097423a413d85a20fa427f8bc905120eb409e82aa849f1164100413d80fe10641f48bc905160a2416881bb04e6277c1f5813d08d212dc25a84b909fe093c08343eb933e06642c9424f84e6277c5e282d1039e00141f5824f177a095c55b809a87d7066423c43e985a2080c5b343df813600121eeca5f14b60ddc53043db89fe0a740dd832b096e062421384af14d6120c18e42e1817203fa157c0a708e902ce15780b2817f11d423b8075012d01fe03f80bf05c22e241688abb05490eb613e845704010a4e02183c0840b010c1ad40bf852601fc1708205017e2c5a1b3c1af03410b861b3807f05c2109c22b807f08ba27bc5a0800506aa0de21c5c37900090d9e149807f08c61032170cb8900fd0a4e503807e845f066c04c837083cb21940f2405580aa08ba03fc2d100fe06ec40a407f863e0a4c0f0807e81bf10c4196407f81be01fa16dcbb314660c3c4cb42d5803e004407d42d38b4a0a92155c2d316cd037e26480df08d1098624d8285015d0966063858708a508be4b8896d06ee25ba02ac055070a0dfc52b405580aa2972115c97906ee25ea109c38506f6288a100c2590655026e53f809b127626120f3cb81083e12620cdc3bd168226e20cac57b032a138a0c2c19b14f504f61698b67059e102426b8201085d026e4d28377130102660508ae680ff1f4c04c809b00fd02be14e829f00822aca04dc2d108ce1a5404d80af11e1026e04d846711a21c5c3f8849b16f5026e2338821030a23c203fc099013601fc09e81e590fe1bb445e413d87de0b4c1708553152612d414f813d085d06a61e2834d12fd01fe0d4807f015220820d4c07f08d21a5421c88f080ff102403f413d827a2d220cdc98706f62a0203fc2d305c212d414f80f71526046c0d48517040607dc10481d500fe299c2cd8a53130e270c1178a3514c5026e37d809901360b442564149893a0a9204dc0cf02921fbc38a88bb119e21f404d810907b215ac2ba83eb06c61164476414985aa033c24d845f06aa05243f38861088e22cc444834f1421052616a845f06aa11640a48897119621ec0cd83c5069a0e2a0a4c8591249033e16a84ff17660a1425f82ab019e2cea04cc84f08ce0264415883f07e220da04cc14901320b6c2058ab110a1026636b873f1062117c4248099106d05260f2814910a1079639f845f0dae20ac4248837030f0d4407583da82eb100c1fb8700829720f41f9883482871e7c47582e30e2500ae0ba802a8063050c0a58031015220520a5c8d7006207940a584cd0b2e15f40c3414b899a165c0a58b38830f061c3ff41e5899a165c2a281e50fa6079c26685970a8a271438f8a650f21079e3b48a65116507960188143045613342cb856d102a079c0f28b2701c603d4109834907ba22aa115c4cd0b2e050c2b6822b112e22243ff8b39038a2c9c0718b4b111d08ae2668597028600c42be8141030f201c5b2881a82871d8c26685970a8a1f4c53288aa81b30fcc58c80d8826322d41f988cc8153078405440d983ce0f5c5a5834901c6110c25b8b28814b0b5c1234031908200c204dc71501d61dba026c8890bf62182023c277099d00c601887e70d7e1fac54d872c8063132c2cb856d0062228406c886b111e0d341eb4031808e08ac01880df099616542ba85970ada22ac02680a5013603662308030814b078426585950aea165c2b684c90a8604240a18461081a04c422e820b014a0d8c3b640a58f061fe443e8b2704c62b74506404d81be1f84426814306c611844154047918a08ac265803103c2011c2cb856d09921184206804d01371b8457e86ea809b0424098820b1602036448840478dee20dc02388a0806308ac06f84cb0b2e15f4052804d0062026c370870f06a2009a04dc4c9081a132c2cb804d0b2a15d42b681090262050c10381870135066e473836310f5026e0028363103d01364658503038a203c4c78b26806308ac26585970afa02942b680310e1e140c36581c5030d00c611580df0996165c2be8595006202941ba83670b42156c2ba859d09da15b42a1810902860fa402683ad08ca1da43b685e30e3e026c3b78a15158e066c130856715410d9e26585970ada1372052c8b30dee20dc4508441038a011e4038b270eaa038c07840318456076406f84cb0b2e15b4018804706ce21ac465835107be029440743678456037c01880470996165c2b683670dc2154438743678456037c0188047099616542cb856d0a861312023c4cb0b2a15d42a7859d0aee1bdc4508861116e111c1b18449159e0fb423e82f5081e139445f40318456) (ReplayFast.packedGroup 6 0x124c111412f962a15f440d8441100e07140978b1c81e3041c07580790376071401280cd95520cd2012c0eb00f206ec08389a3002a00c4143811b07de273c0e1821f1206052c078879700ca23dc0c48161004a149c48984f1121a05ec0668158820f03ac03c81bb139e038c0e2810681e31f941f987e881d7204c26685970afa10fc40283530ff90166241805909bd01e615f80eb099201e416b846506fa204c402898b0ff903ae15f801500f20b5c40983fb16ba132c2ad85970ada03ac10080f081d7202407583d8840308044c5873105ee1b0a100c6c50e660b8c3bc40f18e5e1b0417b87f28167201439a82f70d9101e616b8015040e2c9c05980e304621bfc03c84cb0b2e15b41ec87e50de61d44078889c80f31b5426585970ada0f6439e87df0efe20cc416810900f223fa060c355018105e621b84c1091a14440fb892a8287050c22e8201028600dc16c846502f1088623280048403050c232803705b20b5c1038b2701c60df410041ed9472055405841c385e61ca4058408b927228f41c2808a82ab02741128728828700dc16c801502aa050c0e188248287070c01b82d9104e088401b814308aa13342d0855b0386082c23080d505ae07b407f8b331636030c5824221802a1fd40e1c14301aa07845938043002a10b414381c316d6118401b82d715860b540114143802a00dc16c814302a907b63be82630575050e40c81ed028508161a9858116c907b6143801503b20874044826b0635070e0e1822103da0c6a0a1c03705ae0b6400a820b040e2c9c071823102861dcc3d088f310a6226c13180791201050e26685970b4215f42ad8143040a1bf418888c0840b2c745b284010ddd050e3b58143109506d61cb847883270d7c2bc847281d71ce440480eb0d99061636981b482f3001440e880b104e06145e840cf8d52033a06ac1e1133d030e0478091093d00de40c8071006e014c143817908ce035401b8179080e119c0328819037601c40298141050e064c263833b0722030c56083b713f5030e01b881902f2101c032807100a6007c0a08287002a0624061419388b605e60c98819050e01c401b80530a22007c00a844f040a059c0bc80c2840b10242634193806e20640548355037601c4029801f050e0054104811f03260e2a0bcc1790b59064e21380c302a2064c296411f8846047a06ac34101a9080645883d90ae2167c26588e4831309240c4843083cf2cd411d419f816e067a0c2c82707fa202a069c4b1029103464cf819904ad00de00a803701a20a1c0dd89cf03be0c3c06982ef02f211940c2846711c906160dd818905ea0a1c08181e1038a119c00a818508560f0c0f386ad0da22cbc20241e78a0623720c2c1bb03c20fbc03fc9cf01c60714281807e81a300dc23386cf104e202c200873b104e2e44405407f963a22d2030c09d011a01fa01bc0d1006e018410482d281a70a1c4e7830f15fd034600a8819050e06ec4e781df030a034c23180fb01a22bfc177808d013e05e40c483d30855034e40c8287002a273c0dd81df030a03ec0688aff020616341798ac108b20b541b781e1040a134c069847108460a6404d885a830b206414389cf0376077c0f08015081a03ec16a820501a22bfc04f836b06fa079a0b9cb1d1015055601888f0818f02f45de80c704810306060818482931c1c23940cf864218f435e40c382b62bfa03fc2831455005606780c300fe093c0678015102a033c1688bc5065210e400a820103c2077c12e817303aa05dc14f8149096207640aa84db159211d20aac155082612442724149848609941e083070612104c0a4843a84030974067801505a22f141948439054a2af425a84b70512099415e820104e6277c1178814827f04fc130425d819e00541688bc50652007c00880fb053e12d412e881484c31c1437c84810e21097621b8265030312441ca8472829312440c041078a062c7445440cf80fe0b440678065080e06b40838b6702a209b40c982030291093e203844482c30584346815084930a1c17682ef043e0edc0b081508427088c15740cf85a2033c0f5c9cf10310556194832b03fe09b40d380a2819f033c16d8818819f0974104825d178a076440c832503be03ec06882d1053607841ae807f05e6087c0f58155003e033c10184670666098410982991129084e03f825d03be2f1407d801f1032076419280d105360bcc0f0835d05a20ca4101833304c2087c0f58155019e038c212824f04920e7c16884cb0b2e15f42458b1d042509862128aaa84bb0b4412cc1bb1031093e104839083d70bfc0f540d586d20d0c06a422f896e12d424884df077211ea01bc03700ce00d41524213853222120b2c34f06a21e1a0b1c4510421047e1aa83de823b026408f8939023a08ba079c93501e60dec0b188fd042605944e9412392461b7208fc11f0246084a11cc38506fe29a2117cb711289084e4ed837b13b9048e094812313960dec4e6414989fe06ec18e413d94522cf44aa4099929e084c04c40cf84722b6a04cc94112a101fe03f82d101320a9414e84b7006a12d41e0820d16cd0266104807f85a201fc09e82610132033c5c489d507b606240f081df084e10941aa84af08ae120c5a083790dca048407d8017065207d2067c099027a0b4403f8259019e13fc1388149049e267c23440cf83c20d54002807f04b2)) (q (ReplayFast.packedGroup 6 0x16842ad882f00f629244e18a5313ce026c0d98211005a09345578323064e0ea4015407b841601ea04bc349012d01860008031133e0d241c6842d032614cc057806109a2165c2b683d710aa2204058888680c3018426885970ada0f5c45c88a310c602c61b1892680c3132c2cb859d0aba13b403040af8416025c03dc07b111622443a6850f0f7d01ee26885a10ab6165c2b6854509920b9408d83d70e8a1ee43c388551102221c416829701ce245c1b1826300f626ea04bc4d10b3a13b42cb855d00c213442cb856d07ae22b2030c031012e11f458d8393074a0012007c99f085a2b2c56180610926003c11183ea813707f41068a5314ce06cc016409796d20012046c18d05dd021e41d88c10f2a2234255886680e3277c1e7406f8996165c2b6898b0e9e224c5b686ee80c32ec458d82230142248a02dc42d006d0166254837880a7016c114403b96d600ea024c3b50766139201dc4930922028a012c307092d004e05d8157095d00060098001004a00ec15f841108b2239201dc00108b2050c01d8001004a0a1c03882d70282014c0dd89cf004205e40f6403b807600040a184c1004a0a1c00982d5156a12ec21988e0807700ec012c00108b20092021c839047208aa01dc087139d00de02484428003000402181bb00b2018401b82cf007501860008043139e06ec0ef8287020601640e184bd15622e7c1e08253082e26e202cc001008606ec4e781e100260232000c043000200dc030806f00b20962037c043000207aa030c0010026209a02cc03b03ee12fc14282b70272189a01dc4bf050a02bc59d4035842602840914001804a010c5cf8000802b11e42398493036d000640a806f050a010c04b829b051603ec01a803b00c2090413a826b047e24dc16a84b7096a0a4c00980150002027c1b9881708ce0164002406180de025c0218015050a0a6c144828b01f600d40928061096e12d41498013102e119c558819b000a0cf420e809a814b0f3419c8592812f010c04b81e1004a119c558819b0412047a04bc043054901be04b82d501c601bc40987fd040a201204bc29f0087004c02182d911c1000618b80010679010e1038043164e0b5c16c801305aa01bc046c0e3112a236c10288ae80df03542308b9a80b7088c564805a80870b64012400f8022003c2498491044606d2014c15d031e06442714025902e004e01280150f9200c40a1801308661304246845b005207e40994029804a076400a87c90062004c22a806f0286115c22d800500860a74123848d10ba10cc260824115f20d6401d8177067e114c0fe809a802700940468277004a02340ec8043053a12dc25a8247005200543e4803100de050c264809701ee004c0c082c3082a06942718469041a101c2184097804a076402181bb0165023602180250f920764120819f1601010e01280150f9200c40ec8043011a2d4401d8a94811b0b5c059407f83ce11e423a8011078d010e01281d905ae2c9c0594029804a076400a87c90062118406a834908ba01bc0a18029008602340dd829d05120a2c0f98199163611f42488097018e029412f82c300fe02a61f784150b5902960ec825b01fd025e00a80250f9200c406a81d90052023402182d280ff132c2cb859d0ada13b4252807e811b005401287c90062035423082d7174100a601281d9002a1f24018846101aa117412380a5041607ec107802880ff0f5c4044029958603fc1708b05017a0234088843d045a1324206837d11f201fc01486f901b21c1203fc6e701b21ba202cc3d30135009601282b1004a078400a803108c2035402c80a917422c9a02cc025002a00c402c82d708c203545d08025002a00c40f0842d01aa050c00a807f0545012619d804880ff12e425a825706720e5c5e0809f067901e626c8bb508e5016601281e1002a00c423080d502862b2c56180590542010c1f581990446124c58d4059802a00c401281e108c203545658ac3085a12e425a82f101a10096066845700f2009403f8059050a06ec0ea8155139e02c4560408f84fe068203fc0cd08ca01644328079004a04bc02cc0bf00f2023c02c80d3012e13241be807e817f1194066409780b200944d181df019a01e406780f50182034c0388053021e025c24281f5046a018c25481ab0191025e04b810f017e11cc10f8395014608d41e840d3811e2062067c02500f216a2060c1f700b102761a683510e91023e066802509860c2c24181370b46137c18a805902de053a02cc9af004b033403c84c9002a050c0188483004a05840a78059139e108c23283cb06fa00141b880c080b301e40668015006200940b084c903aa050c00a805901a6041c258801f175e04540de81b7046e2b242328209011e02741be81b1019d05860668143002a00c403c81bb024a0a72069c48301a6016425784b113be2eba083c483029e01642588baf083a2b2427240d380b20ebc06940f19696230a065cbb5072e139404f80ca819b0334078848f020d03c607880790d4a033440a415989860c4c0f782b2819b01e40788107019a06ec0ac88b107e623220acc4c3061a0c62066c0cd1031052e400820510150336083814b02b2071406641598296041c078828500f2005459184c309921b44356840504fe0ae415a82f51571052e03c80f1058226bc0ea85a901ea0a1431484c3012e008c1a3847308f2) (ReplayFast.packedGroup 6 0x125424680a906120c04140804900c6058c0854011800200ac3e387bd002200ec002402b80561f2c4b287c080430084000802c8043000400780210e4a26743e386b908022c72010c009001e00ac01b800100420e241398089029500de0008009001e00d4015c02b015100d635d87cb025a1f02010c9c50119002600483e700020084016c02d0fa500860048273001e022407540138e4a2d7c58e87c680170e240b9808908d500260008009001e002c259803b008d002e00989290016003c0098425004100ae18080ea80432a64075400b80260004004800f004206b401583ef096601941fa81530202002c0c281ad00ca05441fa8adf07020f2409a8b6704da2bda015c021002600ac20389288057132c2cb800f000202c401e401385ba00040078047007e00d416e8009001e13442ce84ed0b2e151423e80010056129401b80eb04be12442498301002500fe16e8021801e00040104035806a003c16e8001007e105420980470086012613d826d0706028a023c78d066a27141d04043800202cc01b830109c2004c25a8050805704fc095802a807f139418080b280430e7c010403585ba00040078079006702344e287d88043132c2cb8545007a01bc05d400988ae0022009cb2d00f60cba004c27d00020c7c0078013045a2d5c134896908ca0f9c54f8047006600d400280fd06aa0134241803f095209bc024832f085600740108309001204ec086811d01320154021808b020a09140d1404d96ae14041e883cb03a213942108226806b0f9c232843507ce132c2cb85450afa000402d80af07120a5a009c4650002003c002801308060fdc50386b50d56271438040138172003c2648013140e120c244839b0952001413e84a106aa10345a0805903fa2b8410783dd150e29244e18a67151209140554013940e02e400784cb0b2e15b42a2800100261c9407882970f8d004e2be80050026174c026401386aa000407e800504fa04dc553801307a20f2c0b381d109ca10542108331006a083c0ae80f3013902ee1c482970f9502c62be80bb11ea02c205dc7c10bf60012058c0b10f0902e613e82fd08ca000400784350996165c2be8545000a016c05788f5016317ec3c5403d807a22d2057c0010f8217ec3db405b8e26016c3b580e90fb5027621f834f013a1d12054c48d16550296163834481430d4c3d2409f916a1c4c1f18b62812f1dac3ed88b502622d82046c6af0f1604b43ca4079916a1c4c3b583e30996165c2b68543119901c61a7800480b70a5c3ed403d8ed62d843ed403996de0d1a01ac16b02fd00461fe834d1311003e22a801111560044007803d1009004601a800f0022000401c845d00e2016c3d48b610e6d01c6261830d14da0864175405b87e6203a01cc00f133e00f41a4898907e6203201ac035091e00e401a800f07e62044247803d812e267a01ac035117e00e6007899f012e202a01ac4cd0b2e15b400083bf007900b6577899c801f118400784c903ca00e4007c461133e2b2c1a4803500b601c4007802c80e310b403889470291016e008828d133e2b0c1a4803508ba00b4261805a805b0704265859d09da165c2b6802c806b118401a886508aa01e401a8011013e00d403c808d04be132c2ce84ed113200140be88ee813f0c14261821504a209f44d5408d84fa01e60088079088612dc258808d006a205204dc2c5096212dc182815905d5023617d808d03f60caa03cc01100f2004401a8acb15862054146899702aa056a043c1ad135101ee0d38266806b267c008803504e601e6162824101720cca01ac42d133e004422e846108aa0b145618079001e2b2c01a4079932e0d140d3815a80c30c142618242809322941808226807f069c1b3402b852e1f52008c001002200ac297895d08aa09cc05b8a9f08c2117401f821105ba2874000802b08aa00444ae82730a5e118422e8037007f10b44cf821d007e2c1405c8b3306ae02441978b1b14e2136c091402b88c200aa01dc2dd035a101c03280de805700ec0158864807b1f7452688be807700ac01cc001006f1f4c48588aa8057132401c846108ba267c008800100560fbc22a842d0246027c1478ac306fa04640d6814c80571174216803908c2267c5658455006a13242638ac3006e048c05082af05ce027c08c84b9037e0044000828f032600f4015832d0656109420d820d0a8100ae22e899f007211542168461159600d426484c7158600dc09180a1055e0b9c008819305ba082c107840d065e109c0154039802211844cf800f158600e40c5841b02b625d201cc30115da2a62015c00511f616c4496401180220184018899f0056025c00884d10b2e15b41a483d7101500462308031133e00ac04b8acb00022b0c148828f010e13244cf8097014a086c03d8ac300b60df44cf80a50436025c56183ef085a026c008803900f200ec5de831715aa0124062403b86fa0fbc054842b035600ec156409b933e2b0c56583ef085a2dac1ab819903022c6c26c809b048202f405c842a81370df413a82c307a602a204bcb51007e2a52043c02b0062267c052821d0062267c1a4808680f7120c03d83391635021e26885970ada0f5c402407b8906032c58d402b88aa1174015406188c20702015c02b08c21e5a016c3d7010d00ae2308061000200c44cf8533069210b421e819315960a3c0f9809709a2))) (q (q (ReplayFast.packedGroup 6 0x56c55f803f040e04843644013800a003c0f181d7035a130c0d38117000203f400982070406129a00bc4610009004e00c815d01c2008a002c00506ea0042005c01705d5001600284c10026002c004800100260014003845700360824103820313460034174815f003200941988309022200a450f83e48037125410381db166e073c1948081018a01d400d80508027002400282dd05d2204a002c4c908d2281c0028001001205d4009404b806e000c421404994ca03bc2b94045833a1d6a001c059097a2dfc01b80030077117c385400380220dd402c84bd16fe00dc22f868711860b7c22c800311aa066c3f68195144d00de01b805900021f140088bcf0ea2220c0938048806f00dc008835100020084025803b024e1a7a01dc01106a2194a01bc059179e004400086b707fe061c3914021979e0162008c0110042088402688e280430884004802111b100be45489770ebd008600781c500022b943ea40118022009c02d401180220164026802111c2128440b8301008a00da010c04d10ee004402d802f108e00ec0e2881708c2236c10e808904be01542c1857d0ab6162401084a5096e013a02ac89516ca22ba01dc29508c22d6c46d402f809a2382008c04d002221dc230804d0f3a016c4db88da80230164008805f00b600ec4e28005005e11f4230884304c62cfa017c02f061a1d4a017c9c508c2210c3f6805504c627143428ae509d626742668b3f005e071c12582f90b2e16841d5853f0ab6245c05a85070a7a085c58881690ebd00ee3c0803b08c21e6201dc03b0f11017e026881700b60014230877b138a204a01dc9650f1d004602d804d000a118402c805f11b61a1c06d84cd0b2e00ec008405f801226dc3ce40338fa200cc3dd405b800201343eb84cd0b2e15b43d984610fa21eec00087cd09f21f1202cc05b11ba0164230887880b3017c02c88e480bf00043ec805f0ece2d8445840599162016422f88dc80bf016c46e84a314f9016e458805980020164233805b00021f6202dc87906a2259c3b3405991621d9c3ec80ef133a239202ac0550a42151c00085dd0c0629943344055800201ac03485dd0c0605b433440518532197a027c47d08e900b608d810906c60fe40168a2515ba27ca026c4670009012e07686528093188c2fd404783ba003a021c4cd0b2e167429f84ed0466013c1b040418fae2d543b2403f897a1032012c1af034e009424a80a2806f08745ce808501ba051c1dd80c3155a08f200ec2a70236042426a802d003a083c29d85351336290c09489f2805b0dd401b833706de059c00f81150279007626a8a24802f005c182802b1031005e16280e5058a000400e8073002e01d40498113005900ae16282fb0656080c003828d140a036c01588e4807b0ef41b8816707a900de1b8836f0122265200ec0fd058a01841c48908801b007400681e8806b27944f0837713c500b6537847880570a3417d82c880070854182839d04fe0db40478003014500a6020851d01f1009e51f80068013065c003c0010012009c014850f001e001c4544029801e001c4ce80ef113d009e00780070fa10026003800f0ebd001e0008009000e1f4c3a5899d01de2222004c0070012009c146802b16a22c84586800d031e056a013c7310f46267407787fa80432c344fa8088800f0004019800915ca07240e689c500520084186828d133a009c1a9834f069601c40168b0d0eaa03a4073866f0ce6001c577402d933a1c742f885f50d3603a40164033804e0d4c3e2402180120084572899d004e07340e4838906a60d3c1a58071023619f433c8759005b039c00340298052009c1a9834f069600140048ae5039207344ce861d0c421ccc07480e70306001e00382cb00ca13cc02f88f68053028401340218f960d4c0254009804200a4004802708b601c2004c009005300a44ce888301de1d1a014c0010f75002600080090062133401385a106a6156c0148835100a0874044825f04d60c8c17a8085173a0e6403f80a680531f144e2878e80430024018802907460084000802b8f7627143c440298ffa00862328b45000900462a2829700021c92005c30500221832004c009001606b40528021060a09fc1ce808706ca09b431480a28043002427f800f012e002400581ad014a0f9c27f802d0f55002e00482c5001e002c01084c304aa204a010c00b001213fc007809f0fb5000e18284c30c1a004410a82c5092607bc04d800280230b140f889590b4e2bca005c01100120b1427f800f01fa002c18284c30c1a09fc13c8255005208541ce804708fa13442ce892909da107c1b283310106097c136807d094a179c051400b801213fc019827300660e7c0054011801213fc007827d002200840438305012e09f42328087060a02c40e08b148043002413e82c509fe003c07e80210e4a11941aa89e10a36027c00283050c1a05d4198841f13cd008600484ff01fa004416284c900421194206837d13ce072c5244021801213fc01a80d717962052008c27d058a2d5c1348b0b169a0ca40e982fb060605c443681f507961402004c00f004206b416e802b001223a454c881a801300ac0078009004200441f3803b000a21944e284d102ca18aa015c00f0012008401580368023000400887d2806f0f9c008802d116a25dc3b5402d938a26743ca80ef0e4100ae16e83e70982) (ReplayFast.packedGroup 4 0x260008005806e003a001c00300260012003c0e901da1d42002c0050056205a002c0130006001446d8001000e1f5a002c01300062254001801300121e740018013115e004400180130eca00043eb800501de06a42de85628013000c0098001000a225400883c508aa07744ae84ef04e62a7c03b80b704220b7438680410a9215941d3834d115d001600580090006001400a88da802f0d4423740158006001e45780030eca29942a4856916ca2252002c00b000a001a005c0030016004e00280588013000400187d50fae002422e87d0801f117c3e8400d801a0162003c009000e07140008ae50fb5003600381c50002001400b8027001a003c00a845d00261f52006c027000e005c00d800d00020062006c27f0019006e0e28005000211743ea80130fa50036000800d02b629d200cc007038a2b943d34017808e002400087d1001200ba009c0130f59005600080328027010c3bb400f800a00c2005c45d11c50016002804700260014000800f002e002c00c842d002a02b401c81b900a60f3200cc0171029002e0028455060a1174009800b012a036a00bc005001e004c1038254802700140078013002e2054002800f002607fc0eb84db15922ec200bc30103fd004e0d684c3034e045c0d78005001e12d400081e3002e019c009801f0e4e)) (q (ReplayFast.packedGroup 3 0xec001800d006e1c32001c01100120004001800d0fad000e00383e100060d2408d80070002049c00483750dc611b44574003800e0024001800d108e22bc0ce86310aaa002c46d845d11c6245c3ce84fd11c1002e0038009001a046c1ba86e3002e22ba003c00900021c8c3b28403000e2d7a004c00b00121d6c1fc800306ea046c22c803d0ec20d8c540801d05990026005800908b2189c074845f006e1fb4461802d11a9002e005800f002606743a8845f00ba1d7a009c45f0095003e00180451079002e00480070236000407e800309aa0dd44ec82a90852002c49f838f028a01b401a400b86ea015c5a185850a29) (ReplayFast.packedGroup 1 0x440068003118e1d940008049115d000e01080028003000400680050fad000e001800d0e1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16287 : (runProg 6 (evenMask 217) (s16287,get4 s16287 0) p16287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16287 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5541 u29 29) u63 63) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),(R Z7192 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2258,(R Z4278 u107 107)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z5708 u102 102) u106 106) u107 107),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1228,(R Z7750 u28 28),Z1228,Z1228⟩,Z2832,(R Z4598 u107 107)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R u61 Z6059 61),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1583,Z3384,(R Z4870 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z6840 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1827,Z3782,(R (R Z5250 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5582 u29 29) u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z7268,Z1067,Z1067⟩,(R u112 Z2489 112),(R (R Z4383 u29 29) u106 106)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5757 u53 53) u106 106) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1338 u122 122),Z2878,(R Z4745 u78 78)⟩,⟨⟨Z550,(R u61 (R Z6455 u28 28) 61),Z550,Z550⟩,Z1614,Z3454,(R (R Z4936 u63 63) u78 78)⟩,⟨⟨(R Z780 u48 48),Z6875,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1931,Z3864,(R Z5312 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5623 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7469,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4462⟩,⟨⟨(R u71 Z367 71),(R (R Z5787 u63 63) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1423,(R u121 Z3055 121),(R Z4813 u29 29)⟩,⟨⟨Z585,Z6740,Z585,Z585⟩,(R u65 Z1700 65),Z3546,(R (R (R Z4994 u45 45) u78 78) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z6996 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2023 71),Z4002,(R (R Z5372 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5668 u53 53) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1191,Z7623,Z1191,Z1191⟩,(R u116 (R u84 Z2708 84) 116),(R Z4542 u102 102)⟩,⟨⟨Z436,(R (R (R Z5833 u45 45) u53 53) u109 109),Z436,Z436⟩,Z1439,(R (R Z3259 u125 125) u128 128),(R Z4845 u53 53)⟩,⟨⟨(R Z651 u109 109),(R Z6783 u28 28),(R Z651 u109 109),(R Z651 u109 109)⟩,Z1770,Z3672,(R (R (R Z5031 u45 45) u78 78) u109 109)⟩,⟨⟨(R u84 Z905 84),(R Z7129 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2194,(R (R Z4106 u53 53) u78 78),(R Z5439 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5548 u29 29) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7205 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u112 Z2287 112),Z4306⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5713 u53 53) u102 102) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),(R Z7759 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2859,(R (R Z4630 u45 45) u109 109)⟩,⟨⟨Z503,(R u61 (R Z6131 u28 28) 61),Z503,Z503⟩,Z1589,Z3390,(R (R Z4875 u63 63) u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z6845 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1836,Z3827,(R (R (R Z5260 u45 45) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5590 u45 45) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z7283,Z1074,Z1074⟩,(R u112 Z2498 112),(R (R (R Z4392 u29 29) u45 45) u109 109)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5762 u45 45) u106 106) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1358,(R u116 Z2910 116),(R Z4774 u106 106)⟩,⟨⟨Z557,(R u61 (R Z6555 u28 28) 61),Z557,Z557⟩,Z1640,Z3471,(R (R Z4951 u63 63) u78 78)⟩,⟨⟨Z801,(R Z6891 u28 28),Z801,Z801⟩,(R u7 Z1984 7),Z3881,(R (R Z5336 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5639 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z7527 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R Z4481 u45 45) u109 109)⟩,⟨⟨Z386,(R (R (R (R Z5795 u45 45) u63 63) u107 107) u109 109),Z386,Z386⟩,Z1427,Z3071,(R (R (R Z4818 u29 29) u45 45) u109 109)⟩,⟨⟨Z593,Z6749,Z593,Z593⟩,Z1712,Z3568,(R (R Z5006 u78 78) u102 102)⟩,⟨⟨Z873,(R Z7043 u28 28),Z873,Z873⟩,(R u112 Z2061 112),(R Z4034 u53 53),(R Z5379 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5672 u45 45) u107 107) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),Z7705,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u116 Z2713 116),(R (R (R Z4559 u45 45) u106 106) u109 109)⟩,⟨⟨Z452,(R (R Z5859 u53 53) u63 63),Z452,Z452⟩,Z1487,Z3319,(R (R Z4850 u102 102) u107 107)⟩,⟨⟨Z663,Z6789,Z663,Z663⟩,Z1794,Z3696,(R (R Z5043 u53 53) u78 78)⟩,⟨⟨Z915,(R Z7134 u28 28),Z915,Z915⟩,(R (R Z2212 u41 41) u59 59),(R Z4114 u78 78),(R (R (R Z5473 u45 45) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z7249 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2426 u48 48) u63 63),(R Z4330 u106 106)⟩,⟨⟨(R u71 Z322 71),(R (R Z5722 u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1282,Z7799,Z1282,Z1282⟩,Z2865,Z4702⟩,⟨⟨Z540,(R u61 Z6219 61),Z540,Z540⟩,Z1595,Z3427,Z4891⟩,⟨⟨(R u71 Z746 71),Z6856,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1866,Z3832,(R (R Z5273 u53 53) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5604 u53 53) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z7304,Z1088,Z1088⟩,(R u121 Z2542 121),(R (R Z4420 u29 29) u63 63)⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5767 u45 45) u63 63) u106 106) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1388,(R u121 Z2955 121),(R Z4785 u29 29)⟩,⟨⟨(R Z570 u28 28),Z6713,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1657 u128 128),Z3495,(R (R (R Z4968 u29 29) u78 78) u102 102)⟩,⟨⟨(R Z805 u78 78),Z6925,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u71 Z2010 71),(R Z3939 u107 107),(R Z5353 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5649 u53 53) u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7592 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u116 Z2649 116),Z4494⟩,⟨⟨(R u65 Z418 65),(R (R Z5812 u53 53) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1431 84),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4828 u106 106)⟩,⟨⟨Z597,Z6757,Z597,Z597⟩,Z1726,Z3613,(R (R (R (R Z5013 u45 45) u78 78) u106 106) u109 109)⟩,⟨⟨(R Z887 u20 20),(R Z7058 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u112 Z2076 112),(R (R Z4066 u29 29) u78 78),(R (R Z5391 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5682 u45 45) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R Z7734 u28 28),Z1217,Z1217⟩,Z2764,(R (R Z4574 u53 53) u106 106)⟩,⟨⟨Z460,(R (R Z5871 u53 53) u63 63),Z460,Z460⟩,(R (R Z1497 u94 94) u125 125),Z3351,(R (R Z4859 u106 106) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6813,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1816 u107 107),Z3713,(R (R (R Z5053 u53 53) u63 63) u78 78)⟩,⟨⟨(R u84 Z952 84),Z7153,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2244,(R Z4213 u106 106),(R Z5504 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z7254 u28 28),Z1051,Z1051⟩,(R u112 (R u110 Z2482 110) 112),Z4362⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5749 u53 53) u63 63) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z7812,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2872,(R Z4730 u63 63)⟩,⟨⟨(R Z545 u107 107),(R u61 Z6335 61),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1603,Z3437,(R (R Z4900 u53 53) u63 63)⟩,⟨⟨Z758,Z6864,Z758,Z758⟩,(R Z1920 u102 102),Z3860,(R (R Z5286 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5615 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z7445 u28 28),Z1114,Z1114⟩,(R u121 Z2551 121),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z5780 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1392,(R u121 Z2963 121),Z4793⟩,⟨⟨Z576,Z6726,Z576,Z576⟩,(R u65 Z1692 65),Z3521,(R (R Z4976 u29 29) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z6982 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2018 71),Z3990,(R (R Z5363 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5659 u53 53) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),Z7607,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4510 u63 63)⟩,⟨⟨(R u65 Z427 65),(R (R Z5825 u45 45) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1435 84),Z3254,Z4836⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z6764,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,(R Z1761 u102 102),Z3617,(R (R (R Z5020 u63 63) u78 78) u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z7072 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z4082 u78 78) u106 106),(R (R (R Z5396 u45 45) u63 63) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5686 u45 45) u63 63) u109 109),Z267,Z267⟩,⟨Z1223,(R Z7743 u28 28),Z1223,Z1223⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4585 u63 63) u106 106)⟩,⟨⟨(R Z487 u78 78),(R u61 Z6003 61),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1559,Z3357,(R Z4865 u106 106)⟩,⟨⟨(R u7 Z716 7),Z6831,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1820,Z3757,(R (R Z5225 u29 29) u106 106)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7164,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2251,(R Z4258 u29 29),(R (R Z5528 u29 29) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5542 u29 29) u106 106) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7195,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2262,(R (R Z4283 u45 45) u109 109)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R (R Z5709 u45 45) u102 102) u106 106) u109 109),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1232,(R Z7751 u28 28),Z1232,Z1232⟩,Z2853,(R Z4614 u107 107)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u61 (R Z6063 u28 28) 61),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1585,Z3385,(R (R Z4872 u53 53) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z6841 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1829,Z3783,(R Z5254 u53 53)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5583 u29 29) u53 53) u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z7273,Z1070,Z1070⟩,(R u112 (R u110 Z2491 110) 112),(R (R Z4384 u29 29) u106 106)⟩,⟨⟨(R u71 Z333 71),(R (R Z5758 u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1339 u94 94) u122 122),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4747 u53 53) u78 78)⟩,⟨⟨Z551,(R u61 (R Z6535 u28 28) 61),Z551,Z551⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3456,(R (R (R Z4944 u45 45) u78 78) u109 109)⟩,⟨⟨(R Z783 u48 48),Z6878,(R Z783 u48 48),(R Z783 u48 48)⟩,Z1937,Z3866,(R (R Z5329 u29 29) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5626 u45 45) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z7470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2611 u118 118) u122 122),(R Z4470 u102 102)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5790 u45 45) u107 107) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1424,(R u121 Z3057 121),(R (R Z4815 u29 29) u102 102)⟩,⟨⟨Z588,Z6741,Z588,Z588⟩,(R u65 Z1701 65),Z3548,(R (R Z4998 u53 53) u78 78)⟩,⟨⟨Z859,(R Z6997 u28 28),Z859,Z859⟩,Z2030,(R Z4010 u106 106),(R (R Z5373 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5669 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1197,(R Z7648 u28 28),Z1197,Z1197⟩,(R u116 (R u84 Z2710 84) 116),(R Z4546 u102 102)⟩,⟨⟨Z440,(R (R Z5835 u45 45) u109 109),Z440,Z440⟩,(R u84 Z1440 84),(R (R Z3260 u125 125) u128 128),Z4847⟩,⟨⟨Z653,Z6785,Z653,Z653⟩,Z1773,Z3674,(R (R (R (R Z5032 u45 45) u53 53) u78 78) u109 109)⟩,⟨⟨(R u84 Z906 84),(R Z7130 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2198,(R (R Z4107 u53 53) u78 78),(R (R Z5446 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7217 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2288,(R Z4314 u29 29)⟩,⟨⟨(R u71 Z319 71),(R (R Z5714 u102 102) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R Z7760 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2860,Z4674⟩,⟨⟨Z514,(R u61 Z6151 61),Z514,Z514⟩,Z1591,Z3415,(R (R Z4877 u45 45) u109 109)⟩,⟨⟨(R u71 Z740 71),Z6848,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1839 u52 52),Z3828,(R (R Z5267 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5594 u53 53),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z7297 u28 28),Z1075,Z1075⟩,(R (R u112 Z2505 112) u128 128),(R (R Z4408 u29 29) u53 53)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u116 Z2911 116),(R Z4775 u107 107)⟩,⟨⟨Z561,(R u61 Z6603 61),Z561,Z561⟩,(R (R Z1654 u94 94) u128 128),Z3472,(R (R (R Z4958 u45 45) u78 78) u109 109)⟩,⟨⟨(R u112 Z802 112),Z6894,(R u112 Z802 112),(R u112 Z802 112)⟩,(R u7 Z1987 7),Z3895,(R (R Z5339 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5642 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z7584,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u116 Z2645 116),(R (R Z4483 u45 45) u109 109)⟩,⟨⟨(R u1 Z389 1),(R (R Z5803 u53 53) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1428 84),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4822 u29 29) u53 53)⟩,⟨⟨Z594,Z6753,Z594,Z594⟩,Z1718,Z3569,(R (R (R Z5008 u53 53) u78 78) u102 102)⟩,⟨⟨Z882,Z7045,Z882,Z882⟩,(R u112 Z2064 112),Z4042,(R (R Z5381 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5676 u53 53) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1209 84),Z7707,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2757,(R Z4566 u106 106)⟩,⟨⟨Z453,(R Z5861 u63 63),Z453,Z453⟩,Z1490,Z3333,(R (R Z4855 u53 53) u102 102)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6808 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1813 u107 107),Z3707,(R (R Z5046 u63 63) u78 78)⟩,⟨⟨(R Z938 u20 20),Z7145,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2213 u41 41) u59 59),Z4190,(R (R Z5477 u53 53) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5560 u29 29) u45 45) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z7250 u28 28),Z1023,Z1023⟩,(R u112 Z2435 112),(R Z4334 u107 107)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5724 u63 63) u102 102) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,Z7800,Z1288,Z1288⟩,Z2866,(R Z4714 u53 53)⟩,⟨⟨(R Z541 u107 107),(R u61 (R Z6255 u28 28) 61),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1597,Z3428,(R Z4893 u63 63)⟩,⟨⟨(R u71 Z748 71),Z6858,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1871,Z3854,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5608 u106 106) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7358 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2544 121),Z4422⟩,⟨⟨(R u7 Z342 7),(R (R Z5775 u53 53) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1389,(R u121 Z2956 121),(R Z4789 u106 106)⟩,⟨⟨(R Z572 u28 28),Z6715,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1658 u94 94) u128 128),Z3501,(R (R (R Z4969 u29 29) u78 78) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z6936 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2012 71),(R Z3974 u78 78),(R (R Z5355 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5652 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z7593 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2665,(R Z4498 u53 53)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1432,(R u116 Z3105 116),(R Z4829 u107 107)⟩,⟨⟨Z598,Z6759,Z598,Z598⟩,Z1729,Z3614,(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u84 Z891 84),Z7060,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z2079 u102 102),(R (R Z4068 u29 29) u78 78),(R (R (R Z5393 u45 45) u53 53) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5683 u45 45) u53 53) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),(R Z7737 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4575 u53 53) u106 106)⟩,⟨⟨Z462,(R Z5872 u63 63),Z462,Z462⟩,(R (R Z1498 u94 94) u125 125),Z3352,(R (R (R Z4860 u45 45) u106 106) u109 109)⟩,⟨⟨(R u7 Z710 7),Z6814,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1817 u107 107),Z3715,(R (R Z5056 u63 63) u78 78)⟩,⟨⟨Z969,Z7154,Z969,Z969⟩,Z2245,(R Z4214 u106 106),(R (R Z5511 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5573 u29 29) u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z7258,Z1053,Z1053⟩,(R u112 (R u110 Z2484 110) 112),(R Z4374 u29 29)⟩,⟨⟨(R u71 Z329 71),(R (R Z5752 u63 63) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,Z7823,Z1322,Z1322⟩,Z2873,(R Z4734 u78 78)⟩,⟨⟨Z546,(R u61 Z6387 61),Z546,Z546⟩,Z1604,Z3441,(R Z4921 u78 78)⟩,⟨⟨Z764,Z6865,Z764,Z764⟩,(R (R Z1921 u102 102) u109 109),Z3861,(R (R (R Z5288 u45 45) u53 53) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5616 u63 63) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7449 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2556,Z4446⟩,⟨⟨(R u71 Z363 71),(R (R Z5783 u53 53) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1393,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4798 u63 63)⟩,⟨⟨Z582,Z6732,Z582,Z582⟩,(R u65 Z1694 65),Z3522,(R (R (R Z4978 u29 29) u63 63) u78 78)⟩,⟨⟨(R u65 Z847 65),Z6985,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2019 71),(R Z3994 u29 29),(R (R (R Z5365 u45 45) u102 102) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z5662 u63 63) u102 102),Z163,Z163⟩,⟨(R u71 Z1174 71),Z7608,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R u65 Z428 65),(R (R Z5826 u45 45) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1436,Z3255,(R Z4839 u106 106)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6771,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z1762 u106 106),Z3619,(R (R (R (R Z5021 u45 45) u78 78) u107 107) u109 109)⟩,⟨⟨(R u84 Z902 84),Z7074,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z2160 u41 41) u58 58),(R (R Z4086 u78 78) u107 107),(R Z5407 u63 63)⟩⟩,⟨⟨⟨Z269,(R Z5694 u53 53),Z269,Z269⟩,⟨(R u84 Z1225 84),(R Z7744 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2771 u125 125),(R (R Z4586 u63 63) u106 106)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R u61 Z6015 61),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1580,Z3373,(R Z4866 u106 106)⟩,⟨⟨(R u7 Z719 7),Z6832,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1822,Z3763,(R (R (R Z5227 u29 29) u45 45) u109 109)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z7167,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2252,(R Z4260 u29 29),(R (R (R Z5532 u29 29) u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5543 u29 29) u45 45) u106 106) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z7198,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u112 Z2285 112),Z4290⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5711 u102 102) u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u121 Z1265 121),(R Z7754 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2854,(R (R Z4625 u45 45) u109 109)⟩,⟨⟨Z493,(R u61 Z6103 61),Z493,Z493⟩,Z1586,Z3386,(R Z4873 u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z6843 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1831,Z3789,(R Z5257 u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5585 u29 29) u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z7274,Z1072,Z1072⟩,(R u112 (R u110 Z2493 110) 112),(R (R Z4386 u29 29) u107 107)⟩,⟨⟨Z334,(R (R Z5759 u106 106) u107 107),Z334,Z334⟩,(R (R Z1340 u94 94) u122 122),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4750 u63 63) u78 78)⟩,⟨⟨Z553,(R u61 (R Z6539 u28 28) 61),Z553,Z553⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3469,(R Z4946 u78 78)⟩,⟨⟨(R u112 Z791 112),Z6880,(R u112 Z791 112),(R u112 Z791 112)⟩,(R (R Z1945 u46 46) u54 54),Z3868,(R (R Z5330 u29 29) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5628 u45 45) u53 53) u109 109),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z7491 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2613,(R Z4474 u106 106)⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1425 84),(R u121 Z3059 121),(R (R Z4816 u29 29) u106 106)⟩,⟨⟨Z590,Z6743,Z590,Z590⟩,(R u65 Z1703 65),Z3564,(R (R (R Z5002 u78 78) u102 102) u106 106)⟩,⟨⟨Z864,Z7037,Z864,Z864⟩,Z2042,(R Z4014 u107 107),(R (R (R Z5374 u45 45) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5670 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1202,(R Z7689 u28 28),Z1202,Z1202⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4550 u63 63) u102 102)⟩,⟨⟨Z441,(R (R (R Z5837 u45 45) u63 63) u109 109),Z441,Z441⟩,Z1443,(R (R Z3261 u125 125) u128 128),(R Z4848 u63 63)⟩,⟨⟨Z654,Z6786,Z654,Z654⟩,Z1779,Z3675,(R (R (R Z5034 u45 45) u78 78) u109 109)⟩,⟨⟨Z907,(R Z7132 u28 28),Z907,Z907⟩,Z2207,(R Z4110 u78 78),(R (R (R Z5465 u45 45) u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5551 u29 29) u45 45) u107 107) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7244,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R Z2292 u106 106) u107 107),(R Z4316 u29 29)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5716 u63 63) u102 102) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z7763 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2862,Z4682⟩,⟨⟨Z515,(R u61 (R Z6195 u28 28) 61),Z515,Z515⟩,Z1592,Z3422,(R (R Z4881 u45 45) u109 109)⟩,⟨⟨(R u71 Z742 71),Z6851,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 Z1858 116),Z3829,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5598 u102 102) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z7299,Z1076,Z1076⟩,(R u121 Z2538 121),(R Z4414 u29 29)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5765 u45 45) u106 106) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u116 Z2923 116),Z4782⟩,⟨⟨Z564,(R u61 Z6639 61),Z564,Z564⟩,(R (R Z1655 u94 94) u128 128),Z3489,(R (R Z4962 u53 53) u78 78)⟩,⟨⟨(R u112 Z803 112),(R Z6922 u28 28),(R u112 Z803 112),(R u112 Z803 112)⟩,(R u7 Z1995 7),Z3923,(R (R Z5344 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5643 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7589 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u116 Z2646 116),(R (R Z4484 u45 45) u109 109)⟩,⟨⟨(R u1 Z398 1),(R (R Z5806 u63 63) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1429 84),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4823 u29 29)⟩,⟨⟨Z595,(R Z6754 u28 28),Z595,Z595⟩,Z1723,Z3570,(R (R Z5009 u78 78) u102 102)⟩,⟨⟨Z884,Z7046,Z884,Z884⟩,(R u112 Z2073 112),(R Z4054 u78 78),(R (R (R Z5382 u45 45) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5678 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1213 84),Z7708,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2758,(R Z4570 u106 106)⟩,⟨⟨Z456,(R Z5863 u53 53),Z456,Z456⟩,(R (R Z1495 u94 94) u125 125),Z3335,(R Z4856 u102 102)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6810,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1814,Z3708,(R (R Z5047 u53 53) u78 78)⟩,⟨⟨(R u84 Z944 84),Z7147,(R u84 Z944 84),(R u84 Z944 84)⟩,(R Z2214 u59 59),Z4194,(R (R Z5482 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u29 29),(R Z7252 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u112 Z2437 112),(R Z4354 u53 53)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5730 u45 45) u102 102) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z7808,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2868,(R Z4716 u53 53)⟩,⟨⟨(R Z543 u107 107),(R u61 (R Z6311 u28 28) 61),(R Z543 u107 107),(R Z543 u107 107)⟩,Z1598,Z3430,(R Z4898 u53 53)⟩,⟨⟨(R u71 Z749 71),Z6859,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1909,Z3858,(R (R Z5276 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5609 u45 45) u106 106) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7372,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2547 121),(R Z4426 u102 102)⟩,⟨⟨(R u7 Z343 7),(R (R Z5778 u63 63) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1390,(R u121 Z2957 121),(R Z4790 u107 107)⟩,⟨⟨Z573,Z6716,Z573,Z573⟩,(R u1 Z1663 1),Z3503,(R (R (R (R Z4971 u29 29) u45 45) u78 78) u109 109)⟩,⟨⟨(R u1 Z823 1),Z6938,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2013 71),Z3982,Z5357⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5653 u102 102) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7594 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u116 (R u84 Z2696 84) 116),Z4502⟩,⟨⟨(R u65 Z422 65),(R (R Z5823 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1433,(R u116 Z3117 116),(R (R Z4830 u45 45) u109 109)⟩,⟨⟨Z599,Z6760,Z599,Z599⟩,(R (R Z1759 u102 102) u106 106),Z3615,(R (R (R Z5017 u53 53) u78 78) u106 106)⟩,⟨⟨(R u84 Z892 84),Z7061,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z4070 u78 78),(R (R Z5394 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5684 u45 45) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R Z7741 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2767 u118 118) u125 125),(R Z4578 u106 106)⟩,⟨⟨Z469,(R u61 Z5959 61),Z469,Z469⟩,Z1553,Z3353,(R Z4862 u106 106)⟩,⟨⟨(R u7 Z713 7),Z6821,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z3716,(R Z5198 u106 106)⟩,⟨⟨(R u84 Z997 84),Z7155,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2246,(R Z4215 u106 106),(R (R Z5520 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5576 u29 29) u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z7265,Z1058,Z1058⟩,(R u112 Z2485 112),(R (R Z4381 u29 29) u106 106)⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5753 u45 45) u106 106) u107 107) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7827,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2874,(R (R Z4737 u29 29) u78 78)⟩,⟨⟨Z547,(R u61 (R Z6411 u28 28) 61),Z547,Z547⟩,Z1605,Z3445,(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z770,Z6866,Z770,Z770⟩,Z1925,Z3862,(R (R Z5290 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5617 u45 45) u107 107) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7461,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2560,(R Z4454 u53 53)⟩,⟨⟨(R u71 Z364 71),(R (R Z5784 u53 53) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1421,(R u121 Z3045 121),Z4800⟩,⟨⟨Z583,Z6733,Z583,Z583⟩,(R u65 Z1695 65),Z3524,(R (R Z4981 u78 78) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z6993 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2021 71),(R Z3996 u29 29),(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5663 u106 106) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z7613,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4530 u102 102)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5827 u45 45) u63 63) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1437 84),Z3257,(R Z4840 u107 107)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6774,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R (R Z1763 u102 102) u106 106),Z3620,(R (R (R Z5025 u53 53) u78 78) u107 107)⟩,⟨⟨(R u84 Z903 84),Z7075,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z4091 u45 45) u78 78) u109 109),(R (R Z5414 u53 53) u63 63)⟩⟩,⟨⟨⟨Z270,(R Z5702 u53 53),Z270,Z270⟩,⟨(R u84 Z1226 84),(R Z7745 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2825,(R (R Z4587 u63 63) u106 106)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R u61 Z6031 61),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,Z1581,Z3375,(R (R Z4867 u63 63) u106 106)⟩,⟨⟨(R u7 Z720 7),Z6834,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1823,Z3776,(R (R Z5234 u29 29) u63 63)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7188,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2256,Z4266,(R (R (R (R Z5534 u29 29) u45 45) u102 102) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5547 u29 29) u53 53) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7199,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u112 Z2286 112),Z4302⟩,⟨⟨(R u7 Z315 7),(R (R Z5712 u102 102) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),(R Z7755 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2855,(R (R Z4628 u45 45) u109 109)⟩,⟨⟨Z497,(R u61 Z6111 61),Z497,Z497⟩,Z1588,Z3388,(R Z4874 u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z6844 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1833,Z3823,(R (R Z5258 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5586 u29 29) u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z7275,Z1073,Z1073⟩,(R u112 (R u110 Z2495 110) 112),(R (R Z4388 u29 29) u107 107)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1341,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4768⟩,⟨⟨Z555,(R u61 (R Z6543 u28 28) 61),Z555,Z555⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3470,(R Z4949 u78 78)⟩,⟨⟨(R u112 Z794 112),Z6884,(R u112 Z794 112),(R u112 Z794 112)⟩,(R (R Z1950 u46 46) u54 54),Z3875,(R (R (R Z5332 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5630 u45 45) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7522 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2632,(R Z4478 u107 107)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5794 u45 45) u107 107) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1426,(R Z3069 u107 107),(R (R Z4817 u29 29) u107 107)⟩,⟨⟨Z591,Z6744,Z591,Z591⟩,(R u65 Z1704 65),Z3566,(R (R (R (R Z5004 u45 45) u78 78) u102 102) u109 109)⟩,⟨⟨Z869,Z7038,Z869,Z869⟩,(R Z2052 u48 48),Z4026,(R Z5376 u106 106)⟩⟩,⟨⟨⟨Z189,(R (R Z5671 u63 63) u106 106),Z189,Z189⟩,⟨(R Z1203 u20 20),(R Z7693 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z446,(R Z5853 u53 53),Z446,Z446⟩,Z1484,Z3317,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z657,Z6788,Z657,Z657⟩,Z1782,Z3689,(R (R (R (R Z5035 u45 45) u63 63) u78 78) u109 109)⟩,⟨⟨Z908,(R Z7133 u28 28),Z908,Z908⟩,(R (R Z2210 u41 41) u59 59),(R Z4112 u78 78),(R (R Z5469 u53 53) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5555 u29 29) u53 53) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z7248 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2401,Z4322⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5721 u53 53) u102 102) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z7798,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2864,Z4686⟩,⟨⟨Z525,(R u61 Z6203 61),Z525,Z525⟩,Z1594,Z3425,(R Z4890 u53 53)⟩,⟨⟨(R u71 Z745 71),Z6852,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1859,Z3830,(R (R (R Z5269 u45 45) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5600 u45 45) u102 102) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z7300,Z1079,Z1079⟩,(R u121 Z2541 121),(R Z4416 u29 29)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5766 u45 45) u106 106) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1373,(R (R Z2928 u118 118) u128 128),(R Z4783 u63 63)⟩,⟨⟨(R Z569 u28 28),(R u61 Z6675 61),(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1656 u94 94) u128 128),Z3491,(R (R Z4966 u29 29) u78 78)⟩,⟨⟨(R u112 Z804 112),Z6924,(R u112 Z804 112),(R u112 Z804 112)⟩,(R u71 Z2007 71),(R Z3935 u106 106),(R Z5352 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5648 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7590 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u116 Z2647 116),Z4490⟩,⟨⟨(R u65 Z415 65),(R (R Z5811 u53 53) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1430,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z4825 u29 29) u63 63)⟩,⟨⟨Z596,Z6756,Z596,Z596⟩,Z1724,Z3572,(R (R (R Z5011 u63 63) u78 78) u102 102)⟩,⟨⟨(R Z885 u20 20),Z7049,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u112 Z2074 112),(R Z4058 u78 78),(R (R Z5389 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5679 u63 63) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1215 84),Z7713,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2761,(R (R Z4573 u53 53) u106 106)⟩,⟨⟨Z459,(R (R Z5870 u53 53) u63 63),Z459,Z459⟩,(R (R Z1496 u94 94) u125 125),Z3337,(R (R Z4858 u63 63) u102 102)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6811,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z1815 u107 107),Z3712,(R (R Z5051 u53 53) u78 78)⟩,⟨⟨(R u84 Z948 84),Z7148,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2242,Z4206,(R Z5503 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5564 u29 29) u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z7253 u28 28),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u112 (R u110 Z2481 110) 112),Z4358⟩,⟨⟨(R u71 Z327 71),(R (R Z5739 u53 53) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z7809,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2869,Z4722⟩,⟨⟨(R Z544 u107 107),(R u61 Z6323 61),(R Z544 u107 107),(R Z544 u107 107)⟩,Z1600,Z3433,(R Z4899 u53 53)⟩,⟨⟨(R u71 Z751 71),Z6860,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1919 u102 102) u109 109),Z3859,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5613 u53 53) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z7413 u28 28),Z1103,Z1103⟩,(R u121 Z2550 121),(R Z4430 u106 106)⟩,⟨⟨(R u71 Z361 71),(R (R Z5779 u53 53) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1391,(R u121 Z2962 121),(R (R Z4791 u45 45) u109 109)⟩,⟨⟨Z575,Z6723,Z575,Z575⟩,(R u65 Z1689 65),Z3505,(R (R (R Z4975 u29 29) u53 53) u78 78)⟩,⟨⟨(R u65 Z843 65),Z6939,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2016 71),Z3986,(R Z5362 u63 63)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5655 u45 45) u102 102) u109 109),Z141,Z141⟩,⟨(R u71 Z1171 71),Z7605,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u116 (R u84 Z2699 84) 116),Z4506⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5824 u45 45) u53 53) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1434 84),(R (R Z3120 u122 122) u128 128),(R Z4834 u53 53)⟩,⟨⟨(R Z621 u45 45),Z6761,(R Z621 u45 45),(R Z621 u45 45)⟩,(R (R Z1760 u102 102) u106 106),Z3616,(R (R Z5018 u78 78) u106 106)⟩,⟨⟨(R u84 Z894 84),Z7069,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z4074 u78 78),(R (R Z5395 u45 45) u109 109)⟩⟩,⟨⟨⟨Z247,(R (R Z5685 u45 45) u109 109),Z247,Z247⟩,⟨(R u84 Z1221 84),(R Z7742 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2769 u118 118) u125 125),(R Z4582 u106 106)⟩,⟨⟨Z480,(R u61 (R Z5991 u28 28) 61),Z480,Z480⟩,Z1558,Z3355,(R (R Z4864 u53 53) u106 106)⟩,⟨⟨(R u7 Z714 7),Z6824,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1819,Z3756,(R (R Z5200 u45 45) u109 109)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7163,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2250,Z4246,(R (R (R Z5524 u29 29) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5577 u29 29) u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z7267,Z1064,Z1064⟩,(R u112 Z2487 112),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R u71 Z331 71),(R (R Z5755 u106 106) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1337 u94 94) u122 122),Z2876,(R (R (R Z4743 u45 45) u78 78) u109 109)⟩,⟨⟨Z548,(R u61 Z6435 61),Z548,Z548⟩,Z1606,Z3446,(R (R Z4933 u53 53) u78 78)⟩,⟨⟨Z775,Z6874,Z775,Z775⟩,Z1928,Z3863,(R Z5302 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5621 u53 53) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7463,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z4458⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5785 u53 53) u63 63) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1422 84),(R u121 Z3048 121),(R Z4809 u53 53)⟩,⟨⟨Z584,(R Z6738 u28 28),Z584,Z584⟩,(R u65 Z1698 65),Z3528,(R (R Z4987 u53 53) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z6995 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2022 71),Z3998,(R Z5370 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5664 u45 45) u106 106) u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1182,Z7614,Z1182,Z1182⟩,(R u116 (R u84 Z2707 84) 116),(R Z4532 u102 102)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5832 u45 45) u53 53) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1438 84),(R (R Z3258 u125 125) u128 128),(R (R Z4841 u45 45) u109 109)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6775,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R (R Z1764 u102 102) u106 106),Z3653,(R (R (R Z5030 u45 45) u78 78) u109 109)⟩,⟨⟨(R u84 Z904 84),Z7078,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2162 u46 46) u58 58),(R Z4098 u78 78),(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5703 u53 53),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1227 84),(R Z7749 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2831,(R (R (R Z4590 u45 45) u107 107) u109 109)⟩,⟨⟨(R Z490 u106 106),(R u61 Z6035 61),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1582,Z3382,(R (R (R Z4868 u45 45) u107 107) u109 109)⟩,⟨⟨(R u7 Z722 7),Z6835,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1825,Z3780,(R Z5237 u106 106)⟩,⟨⟨(R u84 Z1007 84),Z7189,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2257,(R Z4274 u106 106),(R (R (R Z5538 u29 29) u53 53) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16287 ok16287)
