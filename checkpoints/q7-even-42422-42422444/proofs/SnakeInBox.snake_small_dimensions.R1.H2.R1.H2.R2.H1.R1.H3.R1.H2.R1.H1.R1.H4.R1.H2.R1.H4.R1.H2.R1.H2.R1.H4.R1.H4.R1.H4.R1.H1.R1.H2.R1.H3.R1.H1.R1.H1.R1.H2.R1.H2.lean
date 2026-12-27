import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1117024657037197336) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 117661435084876) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 8191327227616722354196) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 8486276985408123666472) (lf 2751782921) (lf 2751782921)) (node (lf 8707854107422429315212) (lf 9371972922318135263308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 7305676353091263610912) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801155093) (lf 954848891969896476) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 7822338316140471222316) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 8855464099248444571744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 999895881279586352) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 1008905279020367896) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623129) (lf 116560447045686) (lf 8120623129) (lf 8120623129)) (node (lf 6241820749) (lf 747672311913824264) (lf 6241820749) (lf 6241820749)) (lf 14093884496544365527102))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 8264961085922410414108) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369609413) (lf 14362034262) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 747680008495218710) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3309929) (lf 253963) (lf 253963)) (node (lf 97318121808009) (lf 11275026472) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 1080980466318393428) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574823) (lf 8191327234213792120864) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 1026915279752085548) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 9372063008604333998182) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 8781623065464292442182) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414155484147122316) (lf 954865381221548056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 104466222637210) (lf 9150539923744552026166) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825498701911) (lf 6124985642184786214924) (lf 69825498701911) (lf 69825498701911)) (lf 17248952545))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 8265060165114212745244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777987) (lf 136354475212896) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 8191075029336124031002) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 9150548923247225389096) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1080987069697327248) (lf 9372062998708729348180) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114718439) (lf 765703203097755686) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143619768329) (lf 1008892084880637976) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 7822257255745224917044) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 999887086461632544) (lf 48934106603545) (lf 48934106603545)) (lf 9372063017957162926262)) (node (node (lf 14966595743) (lf 1117004865827602456) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 738667311682322444) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260681))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 1116978477548650524) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 8191237158922709663770) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1450129) (lf 3539325) (lf 1450129) (lf 1450129)) (node (lf 103915728511141) (lf 100067101294636) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369477) (lf 9372062999808240975958) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177905) (lf 8781650069469870669862) (lf 16175177905) (lf 16175177905))) (node (node (lf 32437539397651) (lf 837764092583575576) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691307031) (lf 8265096207105371308084) (lf 3691307031) (lf 3691307031)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (lf 892989)) (node (node (lf 10625473221738958618640) (lf 123151745499160) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196298398) (lf 954865381624414266) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101321377) (lf 7010456383720266088468) (lf 15101321377) (lf 15101321377)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 1017906985415508131) (lf 9150341751067296202780) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7010456384819777716246) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 7822230227550390878248) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 7969786161343779700768) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 12080701492) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 8855355984270085161004) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 9371981940512506298464) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 7969885257028256448574) (lf 958565) (lf 958565))) (node (node (lf 33537319477269) (lf 1144013269854748696) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120508441) (lf 125356540198966) (lf 8120508441) (lf 8120508441)) (node (lf 15101305037) (lf 792708308187611144) (lf 15101305037) (lf 15101305037)) (lf 140204310388927))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 112160655638556) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 131955757547606) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365639) (lf 855766399552307222) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 92919873962120) (lf 131952670539816) (lf 92919873962120) (lf 92919873962120)) (node (lf 16174932173) (lf 8486511196778003169364) (lf 16174932173) (lf 16174932173)) (node (lf 13503521126143398363182) (lf 1071944679627227168) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517546408279848181766) (lf 17046757502) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 8855446056262632734764) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 720652914447876108) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 8781623067663315697738) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846487) (lf 14227767320) (lf 2214846487) (lf 2214846487)) (node (lf 4094124085) (lf 9150548930943806783542) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 7231790286609372577804) (lf 69825364418639) (lf 69825364418639)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 136354743648356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 7969741122048971030554) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 3424633) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 9371954888128416448552) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1117010363385856086) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 7231979452087373643814) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346057) (lf 1116978477548142616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074917) (lf 12080332852) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769429) (lf 999917872787210328) (lf 66526963769429) (lf 66526963769429)) (lf 13872496543863466164312)) (node (node (lf 12819095703) (lf 1026937269984591896) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070832541726) (lf 117660227125306) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1144036915261587614) (lf 7231979437793722482700) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3195149))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 9150593952646429409308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893214411) (lf 8265105227498765598796) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 7969903251635556663322) (lf 15906463915) (lf 15906463915))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 8412553061706957799468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974708232082422267924) (lf 1117015860944044122) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 855777394668585002) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 963864884028997656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 963869282344288308) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 7010483398720960593928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105565)) (node (node (lf 123705863954589) (lf 139646433181720) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 1116994970223067194) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 8191075026037589147668) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391773)))) (node (node (node (node (lf 548883) (lf 3375405) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 8412490002516081475612) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565910645915652) (lf 117661971955796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497681061) (lf 7305631311597431685142) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 774704907479523460) (lf 3424613) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112224777) (lf 7896026211044618059816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695947) (lf 8412679184486756958292) (lf 1695947) (lf 1695947)) (node (lf 1941677) (lf 7305766425083811184672) (lf 1941677) (lf 1941677))) (node (node (lf 117110136348821) (lf 13691314252) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 8855473108646722584676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 8191327250706466537534) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397525) (lf 963870381587218456) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 1153061708849987774))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 123155772080156) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883331) (lf 15301640282) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 972859989864153110) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 8265060171711282511912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974477) (lf 8486529211176512684116) (lf 1974477) (lf 1974477)) (node (lf 16175194343) (lf 765702103586127908) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 1144031961552699403) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030800529) (lf 9150611975841031946284) (lf 132503030800529) (lf 132503030800529)) (node (lf 8191327264458147414166) (lf 882782501033508876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130775)) (node (node (lf 4228112411) (lf 15301640216) (lf 4228112411) (lf 4228112411)) (node (lf 4094074909) (lf 8486529194683838267446) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162959) (lf 8191020978444014092300) (lf 123710025162959) (lf 123710025162959)) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 8412670146501176623132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777863) (lf 139653412798566) (lf 1777863) (lf 1777863)) (node (lf 66528037642343) (lf 765696606027989018) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307651620) (lf 8855473075661373751336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586579) (lf 9150593984532266614870) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 855775195645329446) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 963862685005709336) (lf 1677893641) (lf 1677893641)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509781) (lf 7969624018563054534664) (lf 123709622509781) (lf 123709622509781)) (lf 136905708437720)) (node (node (lf 1318945) (lf 1144030862041055256) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 126456320278586) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517664) (lf 8191327223218675843084) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260687))) (node (node (node (lf 11342585993) (lf 3490135) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 8855473069064303984668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1035940071327088716) (lf 1679437) (lf 1679437)) (node (lf 15235375275) (lf 999883786651680794) (lf 15235375275) (lf 15235375275))) (node (node (lf 10403111059) (lf 98965106622488) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 1117018059967332442) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007715) (lf 972870984980430890) (lf 1007715) (lf 1007715))) (node (node (lf 102814874558611) (lf 1080958476085461016) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252682399894) (lf 1008905279020679220) (lf 135252682399894) (lf 135252682399894)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (lf 1941693)) (node (node (lf 123156108132508) (lf 1117015860944044056) (lf 123156108132508) (lf 123156108132508)) (node (lf 13356277955) (lf 9150611983537613340730) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7969759133148945661972) (lf 1876195) (lf 1876195)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 126458065109076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 6125057705276382412822) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046766601) (lf 9371783751342576058408) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 9371909876321398472788) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 7969876233336327274528) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087519248530) (lf 14362402902) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 8486466138791496826924) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 9372026978707803340900) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 7969903274725300846660) (lf 8523817079) (lf 8523817079))) (node (node (lf 6936696433977169445004) (lf 1080963973643681816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 954863182601158710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 5534689831825006821388) (lf 53332690034767) (lf 53332690034767)) (lf 17249067249))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504384708614) (lf 17046683738) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 7010483408616565243930) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 12550774955) (lf 8265096200508301541416) (lf 12550774955) (lf 12550774955)) (node (lf 1974497) (lf 8855473099850629562452) (lf 1974497) (lf 1974497)) (node (lf 140203907735783) (lf 7969849213937586257956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386419851398) (lf 837755296490422296) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1080961229026328720) (lf 9372026947921477763116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798001593970114710) (lf 720658412006014998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783927)) (node (node (lf 6375858207) (lf 17046683672) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 8855473083357955145782) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 7969687071156861091852) (lf 140202833862815) (lf 140202833862815)) (lf 3514795))) (node (node (node (lf 581639) (lf 3391821) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 9371900838335818137628) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613961) (lf 954875277229064268) (lf 1613961) (lf 1613961)) (node (lf 62129454227497) (lf 7969849208440028119066) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577771) (lf 98967589650476) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 9150621006130030886998) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171696) (lf 891803992664358950) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972959257) (lf 1116985074618007576) (lf 5972959257) (lf 5972959257)) (node (lf 1098981675319459988) (lf 918833286070501428) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 136904298930391) (lf 7969660047360073564168) (lf 136904298930391) (lf 136904298930391)) (lf 1007675)) (node (node (lf 18143888220177) (lf 1035945568885194776) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551833775) (lf 7822338323837052616762) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321437) (lf 5903633724897170210836) (lf 15101321437) (lf 15101321437)) (lf 3162391))) (node (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 57727112241189) (lf 9372062967922403770396) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 9150593979034708475980) (lf 13758980293) (lf 13758980293)) (node (lf 129757540335786) (lf 7305658338692754096160) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1220629) (lf 196619) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1144040757645852762) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 7969876242132420296752) (lf 679987) (lf 679987))) (node (node (lf 102265185861787) (lf 12080021528) (lf 102265185861787) (lf 102265185861787)) (node (lf 3691421721) (lf 8855473082258443518004) (lf 3691421721) (lf 3691421721)) (node (lf 6241869853) (lf 7010510420318724866056) (lf 6241869853) (lf 6241869853)) (lf 69826438225983)) (node (node (lf 2885984291) (lf 1144039658134208536) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150666026733141884986) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 855765300040679444) (lf 15504007363) (lf 15504007363)) (lf 3293473))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1144046255204073496) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 13690945612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520101) (lf 972858890352525332) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766631) (lf 8855211866882985787432) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 8855473095452583051340) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7969759139746015428640) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801187861) (lf 11275395112) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 9150612004428334268512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859795) (lf 7969876249829001691198) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1026919677798285336) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557105689) (lf 117659958689846) (lf 3557105689) (lf 3557105689)) (node (lf 6241820701) (lf 8781397851398063046664) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 102265050841116) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369674949) (lf 123159664394326) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 792716004769005590) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3342697) (lf 385055) (lf 385055)) (node (lf 792726454291169416) (lf 123156577386536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 1117009263874228308) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897103) (lf 972865487422292000) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 1080958476085837868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 9372063014101892137072) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 999907975907491910) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414157133615890572) (lf 102260621656088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103366643761306) (lf 9371900852629469298742) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364451415) (lf 6272559594774731063308) (lf 69825364451415) (lf 69825364451415)) (lf 1157564758855909600))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 8412634117704157593628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 139653010145376) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 720660609754202138) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 9371909852132142661672) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1026938369496268886) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 7010555472807673069606) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 1026906483658555416) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 87969185464352) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 10671579287) (lf 963886874261880856) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 9372062982216054931510) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621446814) (lf 765688909446594572) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 8412724189696705167388) (lf 127005338427555) (lf 127005338427555)) (node (lf 50033081294923) (lf 9150539935839179931724) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044840) (lf 7969885237237047148570) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1026943867054456922) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952497) (lf 7010555475006696325162) (lf 17248952497) (lf 17248952497))) (node (node (lf 50031738724379) (lf 11543085080) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 8191029983444245594120) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 761917)) (node (node (lf 87046200935750735069642768) (lf 125351037190168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1144019321196232862) (lf 963872580879171642) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101305049) (lf 7969687075554907602964) (lf 15101305049) (lf 15101305049)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 131955086458956) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304280612) (lf 7969687076654419230742) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128485) (lf 8486313014205142695976) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 1974509) (lf 8191147090228696973344) (lf 1974509) (lf 1974509))) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 9150666047623862812768) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 8191246185913173721150) (lf 958549) (lf 958549))) (node (node (lf 85837127663781805736280084) (lf 12214255640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1405152774043533336) (lf 126456051843126) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15101304989) (lf 7969849198544423469064) (lf 15101304989) (lf 15101304989)) (lf 140203773386943))) (node (node (node (lf 872488965) (lf 3309881) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 116558702215196) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 136353804124246) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7969876227838769135638) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3309935) (lf 1187975) (lf 1187975)) (node (lf 96768366002312) (lf 136350717116456) (lf 96768366002312) (lf 96768366002312)) (node (lf 1843407) (lf 8855446078252865290324) (lf 1843407) (lf 1843407)) (node (lf 13503584177088541343790) (lf 6494001601647080685604) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 9150593961442522431532) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068439) (lf 792710508485935116) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 999917871512141912) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128799) (lf 14362001432) (lf 4228128799) (lf 4228128799)) (node (lf 4094124077) (lf 9371909859828724056118) (lf 4094124077) (lf 4094124077)) (node (lf 105785658228184424664121374) (lf 7305577262904345001996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 9371864809538799108124) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630405) (lf 139653278580836) (lf 1630405) (lf 1630405)) (node (lf 62129454243941) (lf 8191102050933888303130) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 8486529186987256873000) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 8412724221582542372950) (lf 5839151171) (lf 5839151171)) (node (lf 140203773452495) (lf 7305766428382346068006) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5972893719) (lf 837761893560287256) (lf 5972893719) (lf 5972893719)) (node (lf 4094074901) (lf 123157382692916) (lf 4094074901) (lf 4094074901)) (node (lf 53332287332377) (lf 134704670769240) (lf 53332287332377) (lf 53332287332377)) (lf 1153058410315284696)) (node (node (lf 14966579351) (lf 1035944469373550616) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070564040734) (lf 12482986042) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 7969849200743446724620) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 8486529180390187106332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 8855401037858544992332) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 8191327230915257237530) (lf 16040878283) (lf 16040878283))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 8855274919476792344620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726246480931749908) (lf 1144037459110920282) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 7969885246033140170794) (lf 1007735) (lf 1007735))) (node (node (lf 85232590957989897410068490) (lf 94564040146968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 7969714090555602108424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105533)) (node (node (lf 123705863938193) (lf 1026943867054456856) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 1144016568389943354) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 720657311219318804) (lf 1859683) (lf 1859683)) (lf 3440925)))) (node (node (node (node (lf 548899) (lf 3440941) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 8855211860285916020764) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931139) (lf 14227816532) (lf 13758931139) (lf 13758931139)) (node (lf 125909316706469) (lf 7969714098252183502870) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918820095555379332) (lf 3457381) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670217) (lf 9150404808059149271080) (lf 3288670217) (lf 3288670217)) (node (lf 1695943) (lf 8486466160781729382484) (lf 1695943) (lf 1695943)) (node (lf 16175177957) (lf 7969849211738563002400) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283269) (lf 14227767303) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 8855392013067104190508) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 9150621013826612281444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007253) (lf 972881980096708670) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230805) (lf 1008906378532012056) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638710399027) (lf 7822338321638029361206) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008927826794610844) (lf 8191327221019652587528) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 1153061708313116862))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130181) (lf 125354795368476) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 15435874394) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 8781623039076013375510) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 8855355982071061905448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679505) (lf 8855464092651374805076) (lf 1679505) (lf 1679505)) (node (lf 17114734831) (lf 7010555471708161441828) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003734659206) (lf 1035951068658057312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 797232803100295312) (lf 9371972904725949218860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571222) (lf 76974069186572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130743)) (node (node (lf 6375596059) (lf 15435874328) (lf 6375596059) (lf 6375596059)) (node (lf 4094009373) (lf 8855464076158700388406) (lf 4094009373) (lf 4094009373)) (node (lf 140202833862871) (lf 666609717644263436) (lf 140202833862871) (lf 140202833862871)) (lf 3318163))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 8486457122796149047324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630345) (lf 136355548954736) (lf 1630345) (lf 1630345)) (node (lf 62129454243881) (lf 7969786158045244817434) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238057828838834188) (lf 9150620980841263448104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 9371954913417183887446) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 882796793409601574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893717) (lf 1008898681950502936) (lf 5972893717) (lf 5972893717)) (node (lf 134153036538020) (lf 136351522422836) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384981) (lf 5534689829625983565832) (lf 14564384981) (lf 14564384981)) (lf 140754200461528)) (node (node (lf 18144022470681) (lf 117653784674328) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551866551) (lf 131953878499386) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348640) (lf 972854492306014220) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293455))) (node (node (node (lf 756683911430455428) (lf 3359067) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 9150620974244193681436) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 1117004865827717196) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857723248842) (lf 7969732118148251156512) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161207443) (lf 100064618266648) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 1144039658134208602) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007699) (lf 8781623050071129653290) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776339) (lf 1116987273641295896) (lf 102815008776339) (lf 102815008776339)) (node (lf 135252212498582) (lf 1144013269855060020) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510321755) (lf 7231862342004387381256) (lf 6510321755) (lf 6510321755)) (lf 1810621)) (node (node (lf 123156108132496) (lf 1144037459110920216) (lf 123156108132496) (lf 123156108132496)) (node (lf 13624713411) (lf 8855473085556978401338) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7969786154746709934100) (lf 15369789635) (lf 15369789635)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 8855247889082935050268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 131955623329876) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 7010501420816051503126) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 112161460944936) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 1008922871206723668) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 7969885240535582031904) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 15033491552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16040452263) (lf 8855401020266358947884) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 9372063007504822370404) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 8191327254005001420868) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117288054694580748428) (lf 1116992771199516696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 94905178115550791936065562) (lf 8265096208204882935862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701915) (lf 5682263784414951669772) (lf 69825498701915) (lf 69825498701915)) (lf 17249067233))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 139648446742556) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511622) (lf 125359358771296) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 7231844337501482516506) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 8486457129393218813992) (lf 11745452195) (lf 11745452195)) (node (lf 1843345) (lf 9150621005030519259220) (lf 1843345) (lf 1843345)) (node (lf 132507192058063) (lf 855774096133701668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7896026205551422750854) (lf 10469212184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961229026295952) (lf 9372062976718496792620) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777753) (lf 855771897982861344) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 10805829787) (lf 112156226453528) (lf 10805829787) (lf 10805829787)) (node (lf 12685058221) (lf 9150620988537844842550) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579599) (lf 7010483400919983849484) (lf 140202699579599) (lf 140202699579599)) (lf 3178761))) (node (node (node (lf 1122439) (lf 3457357) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 9150548916650155622428) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564237449) (lf 8265096220299510841420) (lf 14564237449) (lf 14564237449)) (node (lf 66527500738601) (lf 8191210137324945391642) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (node (lf 103915460059301) (lf 7527082324569524437036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 9371981935014948159574) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921200) (lf 8191327237512327004198) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5972893705) (lf 1144006672784883736) (lf 5972893705) (lf 5972893705)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 5682272789415183171592) (lf 16711885015) (lf 16711885015)) (lf 1007709)) (node (node (lf 53328528777241) (lf 1080981565829988376) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833759) (lf 918836584605384762) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321433) (lf 7010438369321756573716) (lf 15101321433) (lf 15101321433)) (lf 3211543))) (node (node (node (lf 614411) (lf 3539291) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 94569274638376) (lf 3288670247) (lf 3288670247)) (node (lf 13758980237) (lf 8486529206778466173004) (lf 13758980237) (lf 13758980237)) (node (lf 130857051963562) (lf 7969741125347505913888) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 15944596496403) (lf 116557292929048) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1117024657037197402) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395718072385586) (lf 7969885249331675054128) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102265051635858) (lf 954862082686615576) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120623157) (lf 102266795671606) (lf 8120623157) (lf 8120623157)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529118)) (node (node (lf 2886000675) (lf 1080990361923141656) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 9372026955618059157562) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7969876226739257507860) (lf 15504007331) (lf 15504007331)) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1144050653250650136) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 8781623037976501747732) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 9150359772062875484200) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 8191120068630932701216) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 1080956277062172683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 8412634126500250615852) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 9371972933313251541088) (lf 1761367) (lf 1761367)) (node (lf 135256306630866) (lf 8191237178713918963774) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 15944730714125) (lf 1080962874132037656) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 12214550582) (lf 8120606761) (lf 8120606761)) (node (lf 6241755165) (lf 7010555456314998652936) (lf 6241755165) (lf 6241755165)) (lf 141304358887615))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 7822257242551085383708) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295801989) (lf 125358687682646) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 7969849206241004863510) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3162479) (lf 647199) (lf 647199)) (node (lf 96768366002340) (lf 125355600674856) (lf 96768366002340) (lf 96768366002340)) (node (lf 1695949) (lf 1144030862041104468) (lf 1695949) (lf 1695949)) (node (lf 62129856897071) (lf 999887085186564128) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 1116987273641672748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 1103463281961631756) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 8781650087062056714310) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 1026922976333217816) (lf 1302559) (lf 1302559)) (node (lf 104466155389082) (lf 8412679167994082541622) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364451407) (lf 6493920523659648335884) (lf 69825364451407) (lf 69825364451407)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8486421093999130017820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 126459138850916) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 7969732114849716273178) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 1116985074618417192) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1035945568885227606) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 7969786164642314584102) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187621) (lf 116560312827956) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348761) (lf 999895882152001584) (lf 53332287348761) (lf 53332287348761)) (lf 8121147481)) (node (node (lf 12819095707) (lf 116554273030168) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621381278) (lf 7010555458514021908492) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3326217))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 9371900864724097204300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960171) (lf 8191246166121964421146) (lf 16040960171) (lf 16040960171))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511117) (lf 9371765739143089799212) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 1035951066443415642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837104) (lf 792726999885283370) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 50031738740763) (lf 918828887084204056) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 8855392017465150701620) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 675614717875765256) (lf 52232909840411) (lf 52232909840411)) (lf 14020074998952721350716)) (node (node (lf 10625756950164884652048) (lf 126450683035672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019320927797406) (lf 1008908577555562554) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17248821465) (lf 7010483405318030360596) (lf 17248821465) (lf 17248821465)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 94568469331996) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953868503918561476612) (lf 136353133035596) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 107598678076771388835266596) (lf 6125039690877872898070) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751766537) (lf 8855247895680004816936) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 963886874530332756) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 792721502327144480) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626117) (lf 12214919222) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 9371864818334892130348) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 9372026976508780085344) (lf 52232641372183) (lf 52232641372183)) (node (lf 958517) (lf 891817186803892286) (lf 958517) (lf 958517))) (node (node (lf 85837127663780156267462668) (lf 918834384642424856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405189058061565992) (lf 131953610063926) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14832804045) (lf 8191210127429340741640) (lf 14832804045) (lf 14832804045)) (lf 1153061708850118878))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 117658213859356) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 891795196571336726) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (node (lf 96768365985928) (lf 139649252048936) (lf 96768365985928) (lf 96768365985928)) (node (lf 1974479) (lf 9150593983432754987092) (lf 1974479) (lf 1974479)) (node (lf 110621361578709332299202606) (lf 7010510435711887654948) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 100615985488019) (lf 117656804606038) (lf 100615985488019) (lf 100615985488019)) (node (lf 97318390276241) (lf 8486529189186280128556) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804116066455) (lf 855760902866583564) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 8781650096957661364312) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612447) (lf 737304) (lf 6375612447) (lf 6375612447)) (node (lf 4094124061) (lf 1008906378532306998) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424395685918) (lf 7453151215494289850380) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 954848888949997596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253893) (lf 131956831289446) (lf 14564253893) (lf 14564253893)) (node (lf 66527500755045) (lf 747682207518474266) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3473785) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350157) (lf 8855464068462118993960) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 8486511197877514797142) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 7969849215037097885734) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 11274616856) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557072917) (lf 125356405981236) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 118755511042136) (lf 66526426865689) (lf 66526426865689)) (lf 140754200477940)) (node (node (lf 14966841503) (lf 1080980466318344216) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 123157785346106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 8191210129628363997196) (lf 53332690018337) (lf 53332690018337)) (lf 3211535))) (node (node (node (lf 9740061028098951421958) (lf 3408215) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322021408760414342) (lf 8855464061865049227292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198019) (lf 1008918473160212556) (lf 13893198019) (lf 13893198019)) (node (lf 16040878251) (lf 972862188887408666) (lf 16040878251) (lf 16040878251))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 9371783753541599313964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400518164) (lf 1035953265466703962) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974947) (lf 891806191687614506) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 1008900880973791256) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465886920854) (lf 9150548929844295155764) (lf 104465886920854) (lf 104465886920854)) (node (lf 104576584816600607743361050) (lf 8191075019440519381000) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2007229)) (node (node (lf 88521290514576) (lf 1035951066443415576) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033730115) (lf 8486529196882861523002) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7969732111551181389844) (lf 6913040483) (lf 6913040483)) (lf 3490077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 98966515908636) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295802051) (lf 123159530176596) (lf 14295802051) (lf 14295802051)) (node (lf 130307497435301) (lf 8191075027137100775446) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828891648401540) (lf 3506533) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046832169) (lf 102265856147496) (lf 7046832169) (lf 7046832169)) (node (lf 1827023) (lf 8855401042256591503444) (lf 1827023) (lf 1827023)) (node (lf 16175177933) (lf 8191210140623480274976) (lf 16175177933) (lf 16175177933))) (node (node (lf 810733704834072708) (lf 14228185172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 9371981942711529554020) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 999903577860980798) (lf 2007221) (lf 2007221))) (node (node (lf 88521223348365) (lf 1026920777309929496) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115739) (lf 8486421108292781178934) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 972852293282758664) (lf 1826911) (lf 1826911)) (lf 1148553160883421374))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 126454307012636) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 16107044954) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 1071939182069088278) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (node (lf 10994520702000933650442) (lf 9150503887250951602216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101173905) (lf 9150611997831264501844) (lf 15101173905) (lf 15101173905)) (node (lf 16175194319) (lf 7231916400593078714404) (lf 16175194319) (lf 16175194319))) (node (node (lf 963857191810515078) (lf 756690501989793816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961229026328744) (lf 9150620983040286703660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076770979996205891734) (lf 720657312494387220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783975)) (node (node (lf 4228112407) (lf 16107044888) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 9150611981338590085174) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162911) (lf 8781316788803793485836) (lf 123710025162911) (lf 123710025162911)) (lf 3350935))) (node (node (node (lf 188423) (lf 3293515) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8855392004271011168284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 139654083887216) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 8191147086930162090010) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187981) (lf 3375485) (lf 1187981) (lf 1187981)) (node (lf 90673421238059478307602444) (lf 9150666016837537234984) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662171752) (lf 7969885243834116915238) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214797321) (lf 1026913080728420376) (lf 2214797321) (lf 2214797321)) (node (lf 134153036538004) (lf 139650057355316) (lf 134153036538004) (lf 134153036538004)) (node (lf 136903762043093) (lf 5903624711100845686792) (lf 136903762043093) (lf 136903762043093)) (lf 1040507)) (node (node (lf 53328528793629) (lf 1008923970718318616) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315872) (lf 8781623033578455236620) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326223))) (node (node (node (lf 106507) (lf 3391835) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 9371981903129110954012) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 8486511192379956658252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130857723248810) (lf 6272640670563140157472) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14161240211) (lf 196615) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1080990361923141722) (lf 117112149942421) (lf 117112149942421)) (node (lf 811091) (lf 7969849220534656024624) (lf 811091) (lf 811091))) (node (node (lf 837756402579759250) (lf 1144008871808172056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220062870) (lf 9150593965840568942644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869909) (lf 738665112659066888) (lf 6241869909) (lf 6241869909)) (lf 1153055660864929980)) (node (node (lf 123156108116112) (lf 1080989262411497496) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161584323) (lf 9150620990736868098106) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7231979442191768993812) (lf 15369789603) (lf 15369789603)) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 100066027552796) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377182403) (lf 136353669906516) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 7969741119849947774998) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 1026937269984641108) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 891800694129475616) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087519248516) (lf 15301927012) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 9150666050922397696102) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 7969903275824812474438) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939732) (lf 1144014369366392856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 8412670160794827784246) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 5903624713299868942348) (lf 53332690034719) (lf 53332690034719)) (lf 17249018097))) (node (node (node (lf 9463472261) (lf 3309887) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 7822338307344378200092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 126458870415456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7305631313796454940698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 12550791339) (lf 9150539916047970631720) (lf 12550791339) (lf 12550791339)) (node (lf 1974417) (lf 9371981933915436531796) (lf 1974417) (lf 1974417)) (node (lf 140203907735759) (lf 7010528451209908797478) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143619768341) (lf 954848888546885656) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961228892078224) (lf 100067638165556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 855771898385514528) (lf 53332287348821) (lf 53332287348821)) (lf 16577781943)) (node (node (lf 10805829783) (lf 1026932871938015256) (lf 10805829783) (lf 10805829783)) (node (lf 12685058205) (lf 9371981917422762115126) (lf 12685058205) (lf 12685058205)) (node (lf 140202699579551) (lf 7969714092754625363980) (lf 140202699579551) (lf 140202699579551)) (lf 3211529))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 1035913683048022044) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 8412670172889455689804) (lf 1777801) (lf 1777801)) (node (lf 66528037642281) (lf 855768598575562778) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 7822230229749414133804) (lf 95119232770189) (lf 95119232770189)) (node (lf 963886882651390098) (lf 9150666042126304673878) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17248952559) (lf 972868785957175334) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269787) (lf 810742494416699416) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 8855355988668131672116) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 5903633718300100444168) (lf 15101272277) (lf 15101272277)) (lf 1007677)) (node (node (lf 53328528777233) (lf 1117010363385823256) (lf 53328528777233) (lf 53328528777233)) (node (lf 860289795624386718) (lf 8265060181606887161914) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 7969669061156398088212) (lf 123710025179297) (lf 123710025179297)) (lf 3227927))) (node (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 7527046293573482151976) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738501) (lf 8855464088253328293964) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 8191102054232423186464) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 126452897726488) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1144046255204073562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 8191327243009885143088) (lf 2023669) (lf 2023669))) (node (node (lf 102265185853586) (lf 963869282075574296) (lf 102265185853586) (lf 102265185853586)) (node (lf 3691323417) (lf 9371783759039157452854) (lf 3691323417) (lf 3691323417)) (node (lf 6510321741) (lf 7969741112153366380552) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529086)) (node (node (lf 11208532131) (lf 1117019159478976536) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9372062984415078187066) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 7969885233938512265236) (lf 1859779) (lf 1859779)) (lf 3162407))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 92369446043676) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 125358016593996) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 5903651740395191353366) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 98967321215016) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 9371981929517390020684) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 765699904562872352) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516339626131) (lf 11543830572) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 8486421102795223040044) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 9150621011627589025888) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 882809987549134910) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 1116991671687872536) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606745) (lf 123157516910646) (lf 8120606745) (lf 8120606745)) (node (lf 15101305045) (lf 7969786148149640167432) (lf 15101305045) (lf 15101305045)) (lf 140204310388959))) (node (node (node (lf 873787397950718084) (lf 3227961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 9371783744745506291740) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 126458199326806) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 8191210135125922136086) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3260783) (lf 647215) (lf 647215)) (node (lf 792726454291169416) (lf 126455112319016) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101190349) (lf 8412724220483030745172) (lf 15101190349) (lf 15101190349)) (node (lf 13503584177088541540398) (lf 8781650066171335786528) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84023517546404981246148614) (lf 16643981323) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124826914795094032) (lf 8412724198492798189612) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 720652914045222924) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 8191327257303536304202) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 1548349) (lf 8486466144289054965814) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 7010429357724455305228) (lf 69825364451359) (lf 69825364451359)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 8855355975473992138780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 131956697071716) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 7010510430214329516058) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 9150593959243499175976) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1080981565830021206) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 792724800862027814) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910025) (lf 1080949679992307736) (lf 1677910025) (lf 1677910025)) (node (lf 3557187605) (lf 117659824472116) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882073) (lf 96765278486576) (lf 66526426882073) (lf 66526426882073)) (lf 8121032793)) (node (node (lf 14966579355) (lf 1008922871206674456) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 116560715481146) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371954918370892693662) (lf 792710507210866700) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 963882476483821644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906660523) (lf 891797395594592282) (lf 15906660523) (lf 15906660523))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 1080987063388209242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 7969849217236121141290) (lf 974965) (lf 974965))) (node (node (lf 85231410240267290920763402) (lf 954857684640038936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 9150539922645040398388) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 7969687068957837836296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105581)) (node (node (lf 10625756950164884619280) (lf 136347495645208) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9371806279240076607646) (lf 1026922976333479994) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101272225) (lf 7969714097152671875092) (lf 15101272225) (lf 15101272225)) (lf 3277083)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 7822194192156302082076) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940561512599404548) (lf 139651667968076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304034852) (lf 7010483406417541988374) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046766629) (lf 100066832859176) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 1941709) (lf 7231979448788838760480) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 9372063005305799114848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053))) (node (node (lf 85837127663781805736230924) (lf 954863182198259736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1405189058061467672) (lf 136351656640566) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14832803997) (lf 855758702970912776) (lf 14832803997) (lf 14832803997)) (lf 1153061708850118846))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 10469720092) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 15033172058) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8191327228716233981974) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 7822338313941447966760) (lf 1400875) (lf 1400875)) (node (lf 1843405) (lf 9371954912317672259668) (lf 1843405) (lf 1843405)) (node (lf 13503584176538181550126) (lf 747687705076613156) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 118209782145171) (lf 1035945571099918422) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 8855464070661142249516) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 855760903269236748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 1071978764487688286) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 15033171992) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 9150593966940080570422) (lf 4094074925) (lf 4094074925)) (node (lf 105785658223678075989245982) (lf 7969660049559096819724) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 136354877866086) (lf 13356277897) (lf 13356277897)) (node (lf 57731273498665) (lf 7969759136447480545306) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 59926672416781) (lf 9150611973642008690728) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586627) (lf 8855446079352376918102) (lf 6107586627) (lf 6107586627)) (node (lf 9372026984762097385646) (lf 8191210143922015158310) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797333) (lf 954855485616750616) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 126455917625396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (lf 1153058410315284696)) (node (node (lf 8191210140627843104918) (lf 1117009263874179096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 125356808634426) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457348696) (lf 855760901994168332) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303))) (node (node (node (lf 11342520453) (lf 3424599) (lf 11342520453) (lf 11342520453)) (node (lf 8486322024707362447494) (lf 9150611967044938924060) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113263389532354) (lf 1026932871938129996) (lf 113263389532354) (lf 113263389532354)) (node (lf 16040681643) (lf 8781623041275036631066) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161191059) (lf 85770966892568) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 112161729380396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510599237843) (lf 1080989262411497562) (lf 121510599237843) (lf 121510599237843)) (node (lf 974931) (lf 8191327239711350259754) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 1026915279751708696) (lf 102815008792731) (lf 102815008792731)) (node (lf 135252682399910) (lf 9371909858729212428340) (lf 135252682399910) (lf 135252682399910)) (node (lf 104576584825607806998102042) (lf 720650714149552136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1941725)) (node (node (lf 1008894837821505680) (lf 1080987063388209176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 8855464078357723643962) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7969741118750436147220) (lf 15504023779) (lf 15504023779)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 810733700873879580) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 125358553464916) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260036) (lf 720658410730946582) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918828892453732493) (lf 3359079) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128457) (lf 9150422822457658785832) (lf 57727649128457) (lf 57727649128457)) (node (lf 1958095) (lf 9150548947436481200212) (lf 1958095) (lf 1958095)) (node (lf 16175177901) (lf 855771897110446112) (lf 16175177901) (lf 16175177901))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452267) (lf 963864884297777196) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 9150666049822886068324) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 1035927976698888216) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638576050203) (lf 9150503894947532996662) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 999873891047030792) (lf 53332690034775) (lf 53332690034775)) (lf 17249067257))) (node (node (node (lf 2483200005) (lf 3162431) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 131951865233436) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 16643981402) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 6125039693076896153626) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 11611234467) (lf 7896161319033439420456) (lf 11611234467) (lf 11611234467)) (node (lf 16174915729) (lf 9371972926716181774420) (lf 16174915729) (lf 16174915729)) (node (lf 16175194287) (lf 792723701350400036) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870385950048390) (lf 774704900767711256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8855234388183685070992) (lf 9150666019036560490540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 972858891627593748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783959)) (node (node (lf 6375596055) (lf 16643981336) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 9371972910223507357750) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 7010456379322219577356) (lf 140202833862863) (lf 140202833862863)) (lf 3482023))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 9150539909450900865052) (lf 96218610196643) (lf 96218610196643)) (node (lf 1777861) (lf 139654620758136) (lf 1777861) (lf 1777861)) (node (lf 66528037642341) (lf 792718203792261146) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 9372062974519473537064) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 9371972927815693402198) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 8191246172719034187814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48930482233353) (lf 1080956277062172696) (lf 48930482233353) (lf 48930482233353)) (node (lf 134152566636692) (lf 7822338320538517733428) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 7010429355525432049672) (lf 15101272279) (lf 15101272279)) (lf 1007707)) (node (node (lf 53328528793625) (lf 1026938369496236056) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866527) (lf 139650460008506) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401323098144) (lf 999876090070286348) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195157))) (node (node (node (lf 221195) (lf 3440987) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 9150666010240467468316) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601103884) (lf 8855446073854818779212) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130857723052202) (lf 7010510433512864399392) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 945840594210685075) (lf 1105944) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 1117019159478976602) (lf 121510599237781) (lf 121510599237781)) (node (lf 811059) (lf 855780693203468336) (lf 811059) (lf 811059))) (node (node (lf 86871888846994) (lf 837768490630152216) (lf 86871888846994) (lf 86871888846994)) (node (lf 3691421737) (lf 9371954894725486215220) (lf 3691421737) (lf 3691421737)) (node (lf 6241869901) (lf 6494001586253917896712) (lf 6241869901) (lf 6241869901)) (lf 2089087)) (node (node (lf 2617548835) (lf 1117018059967332376) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9371981919621785370682) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 7969849205141493235732) (lf 1892579) (lf 1892579)) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 7822239228152575868956) (lf 99517145063587) (lf 99517145063587)) (node (lf 14295867589) (lf 139652204838996) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820014244) (lf 8191102048734865047574) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647185) (lf 3178857) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 117659019165736) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972615) (lf 1035944469373599828) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7969903254934091546656) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 9372026979807314968678) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 8191327255104513048646) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939724) (lf 12482723864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104466222637226) (lf 8486457137089800208438) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690001999) (lf 6051198665889813790732) (lf 53332690001999) (lf 53332690001999)) (lf 17249018081))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 918820091930968092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036163) (lf 131956428636256) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846534) (lf 7969714100451206758426) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550758563) (lf 8265105207707556298792) (lf 12550758563) (lf 12550758563)) (node (lf 16175079569) (lf 9150666041026793046100) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735727) (lf 7969759143044550311974) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 85767946993688) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 999887086058979360) (lf 66526426882133) (lf 66526426882133)) (lf 16577650871)) (node (node (lf 12819112095) (lf 1080976068271767576) (lf 12819112095) (lf 12819112095)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446862) (lf 8191075021639542636556) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227913))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 1080949679992815644) (lf 127005338443943) (lf 127005338443943)) (node (lf 118760544960648) (lf 8486457149184428113996) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282160193960349040680) (lf 7969876230037792391194) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1319057) (lf 3506557) (lf 1319057) (lf 1319057)) (node (lf 103915460059277) (lf 8855247897879028072492) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 9372026971011221946454) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 999890383721447462) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437673631771) (lf 819749693805658136) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309015) (lf 954862083089530932) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 7010438362724686807048) (lf 16711885013) (lf 16711885013)) (lf 893021)) (node (node (lf 53328528744465) (lf 1144031961552699416) (lf 53328528744465) (lf 53328528744465)) (node (lf 1144019321196298414) (lf 9371864826031473524794) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17248821471) (lf 8191029990041315360788) (lf 17248821471) (lf 17248821471)) (lf 3277079))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128487) (lf 8412490009113151242280) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931085) (lf 9150611993433217990732) (lf 13758931085) (lf 13758931085)) (node (lf 7584194661) (lf 747685506053357600) (lf 7584194661) (lf 7584194661))) (node (node (lf 46731190542357) (lf 810733703893778460) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1144050653250650202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023651) (lf 972874283515314224) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 98962086723608) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 112162400469046) (lf 8120623145) (lf 8120623145)) (node (lf 6510321693) (lf 8191102041038283653128) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902398014)) (node (node (lf 11476967587) (lf 1144040757645852696) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 7969903248337021779988) (lf 1859747) (lf 1859747)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p37967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e05487cb0f9e234446187bb1096019c0038434908f3e2c423508b80be0c3405f5085836201dc8425089808e0262843c3631fc542160748363205d420e25980bea10302c419d507b8196121483d47d58faa02a283fc779079941f60298141024941ee14b87ad80a61eb282bc14120ad41e63e580a88f7f1efc461881b064d01b6029806ca0ef091c1275075828e3f8a839cf8d064d22ee46c88bb0df541c61cb83c6a0df40cc40d4fd39fa601b2836c141019209f417c8fe2a0d7014c033506980a600c40335067815a02e43bc86ad20cb1b4419d4fe380a6404c43f8805049a003c0028fe2a027014c3e187e120253ffe7ff82529fd71de41e5483b915220ea7f3c0a91fce079a3d4c01501523fac3d4480f90fe203a7f6c1c906dd214602e81cb0a3604d23ebc83f10a11f1e3e380a88f9b1f340544105872e02a47f68166805b00b402980c90302019c3eb8104a0c740d40f05061815a0cca82fc0e9024541762b984c90b2e15a282dc5971a093f3602f8fcc856301e41585059861a0cca417c8d9105d415e02980c9035207840919055a0121fd23d8c87f0f61414e1868268a0a31d9446388d911ad413e05680b3201d41362ab85e88f731ee44334fcd861a3f32825c8e710eb236443a48c9919623223e9c7d3015121c6438888911d9218646c8860a09309741b7477f8e4616843bf504781da05f2822c34107860e62471c8e511c63eea3ebc7d711a61ef2592cb250b462c72821c497017d410625185c48f6b033c3da4fd1815a3f42039c05b01b601ca81fc2b3207b02a47f5880a90132344404503b8bb614d281cc1fb0c56095281bc8c3100140d63fa903391861efa818c14103c140be02a80a9200a04aa416c8e5105940b606f85e703e50c96405881906491f2646987c89ea31bec3b28f51117140ae813877ea0531c1c7dd90278eca3d4447150259e7e2232811c21d0549406e03c805703f6406c15987ff2007234c4054fffa00620023fec05720351f1e3e588d10f8d1ed601e80908f67214405487b50fa91e9e3fe88050f4e1ecc3dd884f1ffd40863e780a88f5b02a43e587cf0f4e1eb43dd884b1fff3ffc034501f9186212a80ec80510fe213a80dc1fb049d40661f7850d0879405e0a38ffaa02b01540658293028e02a43e587cf0f4e1eb43dd87dd2027019400181229033234c40c5011837e0f8a807c03f00e5403624880bea01740140545001a00202a2804c8c30fb9401e0668fd4a00b1f74801c8c30f9d40063e88f850245207e3d9881e9fff001c21b47d991a21f627fec055005e03240a08ffb80ca3f4e0548fd30f751f9e45487e69ff307141f14ff7862a0f8a7efcfdf0ff93fd60d781229fe723443fe4ff180b601ca3f2c8d30fc93f2e0568fca9fdf23444234fed8fca3fae46987cc9fd30c3c1f14fe79fa61fc27f2c0eb02651f7e3ef88a910053f8e09180651fc31f647efc8d10f753f763d988049fb70c641b94247900a02a43d987d2847f08fc00c82469fb307ec1264fd781e205f27eac3230152205c7e9c8d10f953f4602280909f9f017c18c8fcd83fa09a245ac05f063207f413547b78f6e22d27e5c0af07c53f2638c877d1e833d043a44fc795e214fc5794fc581b20cda1f0c0d700e50f7e1f080b907bd3f0e3cc86b90f1d1d3e389841f0b1a13ea2aac7130aaa1d3a7e0c2050e091ee63dc88ce9f7f15fc0ed85d09f7b058c0c54fbb8e323dea1aac71506a93ee60e683e3017a171a7dbc7331f493ed67bc80269f67174438584c5110a218c2734fb1808e09027d7c7250efd3eb643088d911053dee3aa877e90431d947bd8820917b22f437d47eb8fd6218e46588629f571c3c397874c9f5321e444488329f4f217c439c8e510e53e96387874a9f47217c435c8e510d53e8646588209f3f1cac2a28f9d82421442421c31505811e9626384d1081b103400a884311a21e927cdc7550ef61b5447188e5115d3e662e788c9119622127cbc7110c2e1dbc27d4f958f2e1d327c9c1ff07450b6e0ff82db05813e46294852301ed3e3e02d80d9054201ca29bc3f90a6d320e075811498f731ec641864b0cae3212641cc890c9a320a63dcc7f18fa194463d47538f3e1d4a7c6c7fd1f17234440b4f89876e0e8a41bc8d1106d07be05880bb03dd3e1e4268f8591521f7a7c1c3b506a53e0605b80269eff1c243078f7d8eca22447bdc8cb11b53de610087049eef1cb439885be9eeb035c0de81ec9ee7128c05f4f7181de13727b7c6ff0e0614ca7b6c1c10b813dae397875083eb03ac08b41f183ea02b40f84f6995fa0edc5ea4f678ac21d4a7b2c70f0ea53d8e387872d0e9d3d8606e83388bbf0c443674537893211ba298c5370e0214c22ecc5df0bb21dd27afc7150462187a2e1c44b0a6111e61f984788b7f170c05d85be9ebb07042f08f5b892a171223cc4791eb312442374f578476089c0134f558b220efc3ba4f538b221dd27a8c8e511a93d3e10182c09e9b231c447c8d9111d3d2e16888158eca205445b88dc9e9316243ba45a58e02070c0e283708adf1d5c2d2856f09121dea7a3c63b1e693d162b985689e8712ac25d80be9e83231479fc8e511c53cf607a81769e773cec655853f199d3cee2a1854919293ce61d98afa9e6f135426b80269e6b080c18982709e6715cc3ab85970992159a798ca9f0a862a8a3a4c7070e91) (ReplayFast.packedGroup 6 0x440a895c6bd0f1944a637f874ca24f127c224482190420d3a892c05d039202fa891c7370f3616cc3c85121839604ca88fc68f0cf14476363878ca237005c7f851198be2185a88bc68b0d6619da88ac3e307720e8a857c35d212d1b8e02e90ae8dc31b8c3708774a22707341ee51118b1a1dd20b3c3970362059a7b9c30f039a42923fdc1cd1ee5086e0fc82b30ff6086a887c3530239443636785f70cf1442e2a984d30e9d44261f58434a20f1ad405f51058a0a04d2861c04107c11fce0e4805d21851f263e487f2a20700ac0c19062a203004c21b50ff86b6094a87ec2f90c4a1b4c3544f73863a3dca87dc5f10cf143e61b08ff50fbe094a87bc68b0cf140d681a81e2a1eb20a440150f386c23fd2878cf790481104612787ff100e21143eb88a3082210e429f8660a1df143409550ed863a1b3a875c107043e009a874c35b07b9438e87183dca1cf3de41225045826a141421c480da08a2032872c3df07ba1cdc871c31d0f1943862498448a1bf07247f2438b90520e2a176c31d0fb90ba6176877105d10c9617b8325056543763c585c4a1b71a3c3ba50d98f160c741f250d79efa183286ac02106aa0912869c7d91fe943461c883dca19f40cc03650cd8d220bba865c0411fe142a67f08064a1330fdc1fa8704a10b01947f08ff49ec71e5c7b1507d8f361cdc2d9878ca0f71e747b247fb8ff6203283cc0d7007e3fc283bc8db110e173a836c38f0ca23eba833c5e103e5411681b9096a07305047fa502b826a40a639f836ea03b094c80dd01d086d40663a3838e8f97017c3e5500f891e419a041c0750105401602b90769fff015c7ff47a58eaa40aa267c4cf0f493ff603d907a8f4f01643d34fc983523ff258bc057162d3ebe17d83269ecf01ec84c4f45891e401279cc3052109239602c903891c3121c80c402d81ce00b246fc7552051237603090a891b306a483e48d7835241b2469c2ff203523463ac904491971d547e448c38eaa3eba45ec70f1ecd01a6029806880cb014c032406b80a601aa2b5c7570ad5159e3ab85668c1b1c24306416780ee059a126c05704990ace03c82b282d301dc0b4416b80ee05aa21cc059087110de02c8436810301d4040446580f6119221ac059086910f602c843c8877016421d425180ae094212ac05704a9093e02b824e84a7015c129412b80aa04aa092c0550249049e02a812682530154094412380aa048a1a7c70d069d13a638584e889db1c2c27644eb8e1613aa273c70b09cd0ad603c82b488cf01ec233477b8eaa1dea2b6c7570ad915a63ab8568916f1d5c7a2439b8eb20e6a1ccc7590731139638584e48efb1d543be47838eaa1e0a3c0c7550f0122b679c8a368c1f1c2430746098e121822305c7090c151d2e387874a9157017480748a9919622f244dc8cb113521be465886e9123232c44848a591b2235a42cc8d910b11fa646c87e88f57230c3d548279186209a3fdc8c30ff522264689078908323444524835908220d2412c84110491fbe42087ee910f22244434879911221e2433c88910cd2176444885c8fdb22243f6489d916e227242dc8b710b5224e45b88928f5f23943d7489791ca225a41fc83f1159228e41f88a290ff21fc45548a190fe2282415c87f105521f6454887c905322a441447f791521fda422c8d310891d96470876491b7237c3b248d791ae1d9246ac8d50ec9230646e8764917f236c3b246fb91821bea45cc8bf0df51ebe45c86fa802b1ebc00a47ab8f560052831c0c900a6418a864c39703620c041e3509780ae425a7fac0e900aa3fd2863c0cf007a3fc2829c05f20a541763ab905c8eff1d543bf43e180b60f822aac7310aa93e563878f948ea71c3c3a94f6b8e1e3daa30cc7110c310d5e38a83569e8f017c7a3426980be09a2138c05f04e109b602f826c84d7017c135426f80be09ba27ec71309f904ce02e81328273017409c413b80ba04ea09bc05d026d04d602e81348c2f1c4430b461f8e22187a30dc7110c351876388861c8a071c4c28144ff8e2613fa27dc71309f51406389850086b31c541ac43538e2a0d4a3a6c70f0e991d4638787509f071c547c14f3580be3cd2862c79b0ee9430e18e9042a0c7418c03250c1837a3f9602e8fe4a17f17f4013419b80ba06f4099419983361dcc0cc474b8ab61cc43a550bd85f641d6066832290330d74400480b9032202a82fc1b100ae0d8c82f50718bba07c2224c06108913f6613e8fd88f271acc3cc8792907b21fc41e4fd9819641d2400c30500ae06c483888011fb142ee1b08fe2962f0c140d883971fb20f34400c801118620e242bc5a1162d201641f88568f6300543d88804a173008c21650b7838e429285ac64d17113e3e0208f8ea1672cfc858c387133d42be0de80bea15b009421650ab83fa0902848c4450a6940f681e82b48fa3015c84840a98fa202a2854c0e1214f124c05f50a581c21f1e24a80be81071f1c04147dd894202fa3e7c0d9017d1f2e02980a900a61f2c3e788d111861eec3ee8065024609cc1ad8268a14701e481750a19fde1eea84fc7e51091427628285c8a13703540485055a0aa079a84cc3ef08cd3ffe7ff80a8a12f0bfc7ec509581c2424a429c8d310a5424e18580bea1230d7412a508f80a602a43e588d10f7601a40029076a11b012404950058ef216ba7c5c0e12115212e05490050249)) (q (ReplayFast.packedGroup 6 0xaac481824b1219175605980b70b8e017402d85d4921f23dc0598f95016e156c2e3855f0a76017402d8ed7250e4a242eac90f126624ac4979245098a07442ea4d7f80be017402d8d7f028e387a76bc0b7016a018402f86210d9e3c8c76f8ed70c463b82791cf2f1e4618947924f2f8c4e18ac79751c7a38e2202944c06100be1cbc2fb8644a50f017c02e873306e517562ea927da4fa3e7a942c06100be1ae43234f53877a3d4a47fc2d7066523be47f88ee9f2b1cb47ca5283846e0d4a940c05f00ba0dca93fc5ef0c8949f64358880a4f704048e152799fe2006413452778cde19c431f514d8356453293ac2f9200942ee0a390ba8f4f1e9c127527383ee49c6183824e8237046c08a858f09f544ae3cc912aa4df02ec05881f2a4db1b0c2fb863ea3c70fcc23748558e721e3a232c4650d5221fc42a516987723d4a0b5c56502d541fe0dc830920fd45160d780e90255413602a81b70fa5411e26c8a1988021c124c1c2ff04a9242e891907d063a16cc3cd904d037e155c8f18f4292030efc0cf9047228923ee2d9855109a645a429748f191e223ec4a1810114a123ee07e8103139123c64c18a1901fe2d8a477c8ef11f6040c47848ff921623fc0808900921703fc07e890aa4d71ae4934c7350f19499e38d8748a4cb134c931c73f0e094986870845ea4bf157c3a7525d837e477292dc7190e9146ee2bd91ba85b717c487d82db0ce549662f78616a4af1cfc29752558ae6166c2b34427882e109c01350b9802e42e2024c0490131494e18f86d6a4a32244459524f914a1bcc2734fdf9fbe01a2756c35f1d59493642f924b90d614427e1c7351f8549262f687091ea13b3e71383611d9d491e1f787a8a48b048470a81551ac5490e8ef85d08ac315847d245598ab2467a920cf3f0ef91bee37d923f90ce1392411c8931045424639d9090a47b161c2a8918ca4771d943f7818c9b8b0b241628dc4a473152c91bc4c709cd48d6262854109cd3e8e2c1872b0242150407f85111f46139a919c02b00c948c646087b70da948be46088930c11455624291549b77409c3be4db79b7636da911cdf7030a372a6ddd2231bca06146dd4db79b6e38e2916c5b30bd148ae2cd8568a453396474981831b951ee63dc84e6a44f131c8bbd177117d48968d084e49bc31c1c3a488c7111e2294378860a9b6f37840c38db6a44706040c18da6a44306146de521f8e6e1e4290ec313040609aa90dd06924333f840915217861a07f414d826aa42b081c382521390ea484644185d0a41f01e417b87d2a41b171c905c0ad098148262ee85c6a40f0384260520589120fbc315843ca40718ac21d520181d2212a8ffc305037240828fec149025147ee0e2839d02e947e6390877ca3ef03748fac1bf017d47ce18582d723e307fc16051ef8046474c79b81169b1347bc6c482811d8d47be14a827b052636028f6c67f2389238e47188c4a3d710fc01351e380ba478a8a0d141086947a66d781491b31479e8258568a3cb19ec347846ea3c7018429851e18c7609c28efc88711b5477618a80bea3b71a3c33a51d981ca03a46cd484b80aa212a8ebc04f004d47562d983dea3a717e48e8c73d0e09202e17b832310160ac28e7c2f703f20b1415951cd891a188c21b51cb838603c409d500b8352402c09451c9877a0d5219ec1c5073a0c541ee4335867a02bc19a51c79e7e1dea7d9c7630a7a3eca70ec35f1c3947162f6860aa387131429e84e6a38318bc44b888ca37713148dd51bf8ba246f644388eca37714f43bf84e710c623a28dcc5870ee946de2c384faa36b1ccc8d9c79d0e99047607681748233047400b8118a36313ec3818616a35f0c541f242db862e0b6a8d6c68b0ee946ae06a84c0a3531c047d251a78f3a1dd28d2c8c10f6e1b6a8d1c0d50129468643388daa33f1cc47d2519d8b3615cc2e8519b90c2223c30486f509c946662148500a32f1cfc29c51958e7e0dc28c9c4232323134c27f518f8f421dd28c6c4d309f9462e2ae84faa3130ae47c4518790c620c28c2c3c10741460e3f688daa30316848bfc8830b9d3e5e2118f96a2fb166c2b5517b80ee01ec8ad84c722f321dc8bbc86309cd11d63408474a2eb101430451738bea17cc01351718a92139c07c81a303a2175a8adc57522b545be35f80be83d707ac0f480bea2db040c0c6516b84620d4a8b4c44b09f5459e15c8674a2cb21e42b5516391aa0cfc416839aa0a341443a4516185720e7a8afc33f073501d603d807508e945760888358a2b7131c2b651598e6e1e5245cc057109e407c7ee90210016093a11ec01704792276317889d11710f361cb83cca2af0a5c8aac3ef22a710dc8508068a2a3127c0dd85231e7a07ac2e0514f8382037c3e34f8780aa14344708f870255453617d83c6a29700c4065829700d145262fb8672a28f0bec3e9883d078d45162c581a2a28700c421b9141a14241aa89fc03d012544f60e180f102e91f2634e848083c70d7c091408181021f240f1513b836a0d8c09151398e8e198a87dc68d21f5203617f81fb072e0d8c40650bf837a07ca31bc5ff217d18c631886370e0944de1878338a26b1ce43c6513387fa0fec382410580f20c040825131877a0d4a81ec07906020e5c81e4fdf9fbe093a82fc36320be1f7c126512f86c6039484b87df024544b6017806a901b203415a5103834e) (q (ReplayFast.packedGroup 6 0xffc50c538d8e661d329c5c53f0a92332a9c4c79d1f554e1e0708332a70b0ecc56c53838d3e190a9c0c76500fe1fbc0c74a4f902a0b4a520cc150afe28aa51eca41270228f42be8a4ea70315fc2c28c5a948316042bd858314814dfe0238092a6f728fc9bd537d94ae1614631537b97fe16145155379869e1be42755377a5423d3492d537590ce13b29b9c71d18594dc6156913f05e54dbe1e987390f2146868d084eca6db1cec31f536b8b42490a661c4c7098a330a9b4c3d1073d4d9e39187a4a6cb3df430553638e6e1c129b0c387135d4d7e2f58616a6bb1c8c2d187a4a6b746f42e75303a60628ca9acc0bb07c94d5e2d08cc2a5fb1e5c97e535587522f1a9a9c3a917a545fe43a917ea6a30ea45eb534f870e26a29a6c38713694d2e26c8026a6930e1c4d85347870e26b29a2c2610c854d0e0b7819ea2e3164446388cf10c2221c8b8530181be067a953d2a726014d0613b862ea67f13ac99ec86711294cee39a8648a6731cf41b7532fa65e2d4a99bc42124b14cd62028616a6671a8432888caa6630dc40e180f102ed3e9e7998fa723854cbe1d88a38a65b17bc991532ba306063a994c5ed0c9619fc9175327845a187a992c7210d421dea991c72f0c7d4c861d88a36a63f0ec451d4c8d8b361684646531d9ee21c1298dc0272633136c3824ccd8b46333298bc0eb06e5465e26d812f232d4c5608181011275469e38791a68dfb1bf43ba4bed97da2f4a8afc3a922bd4c4e43388cf24b508e611c861c96cf1c1c3858b66a6231a848fc530f837607b2986c4210c39402e02a900aa61714ec3a853098dfe185a983c755114a231c92d5305918e1d22981c1db13614c0659f83ad14294bfe2288642a5fb1cb43c8489d898a22724e1c5431385458e1d4875922c54a9e1d483b1144548ee38583b1020648ea4c3c5490a96261a81ac0c92069119624484649203162c4805157890a455a040c0c5010143ae11790ea820b06c4082503d836240f286ac0eb21a9470632591c08f67122c3d9462d8e4218b285dc281217547fe02b91fea41b12549064f87836e3e1a1e6c301079944be0da912ea0bf0c1482f4fd985f23f627dec3ad1f7949ee34892a6a17f037485f52658af649ea91cc57524710b6e3b882da82d706cc0b5522d8e264992901c48d240547de18791f69f4713147d15209838248228bec79b2459078e0da81e29f5f15cc8be40758d0201d27a2c0cd1f5d23960dc8f4491c30c0c472414d80b22382016c14d0059462e2c3918aa563071c95852fb838e05da97cc1bd026923ee39b88faa3db192c8f651e18636478286cc1cd21b1470e2bd91c2a2f715d48bd48bd8f3e22f295ac1c7256915663cf8558a4d71e6493552f7838e3cf27a7c3131e9d4bd631587a6a5e7128c978c317017d4bbe386875907522302976c10124694bae2a984faa5d30ed41cf52e78c9e084c34391c4a2830c34137406780ce00040069140a5cb07f413652e39112003421a52e18cfe182296fc5f10d1a18628f2d1e50ce9191e0a08646a5bb0ed41d04fcd85363f3296dc3eb0871211616290bc8f4f21143d352d983ee09dc12650dd8946073486e498383f6260a96bc3a912f14b563cd8790a5a72f1c1d68a2aa4470eb45164a3f8aea28fa5f6c6570ca22fb251fc5830b0228fa910d2231cb136e66dc92211c7d4b464958d61027e3562967c58709f94b36393871d0e463482965d2cb0aea16044dd52cb938a15e449e4d5382a6354a4dfc9f5137e10244e652c990ee21e444888ed0c161bb47bd52c78e7a17bc31f52c581b20cea642ccbb08123212961c67f0c1e494692886d6a583029c052824d0fbe04a295fc1f7060a093289fc0cf227d4af601f81f4a57707fc1204fbd8af23ef295cc70521324ade2fd80269e831c647a0877aa56b03d40be52b382aa0324032513587c644d41ee52b189361712941c3bb25054abe34785fd08d619ca944c0dd03da07cc199833b0b160efc3d09288a55b01741b58fc10e0a100401352ab8c8618fc1b5873b02754aa60fe8270a54f0ae417551c18bda47b435091c0a54b35640a38ddca54715042a2854719591ece03b80590a0e06cc3d99108a5431a1430452718c5649c294fc58d0a014a762ba84c709c9477e8ef85d6a3f705fc8fd45e58bb617022f1c5e30bc94a6e0d480cd109517962f28774901f0ac4407920ea5330d6c19e529789ba1c126dcc187030236e294ac1b72527143409252918c2e1c0c280528f8c4e09fc17c80cd117210f4006801324e94a361b188d6a06b050481a80648c5b1a84316528b83f640123fec2ff0ff94a2634b8774a50b00cc04152378aea48da922c8c710c213b2900c84d203e3e148108009024946662f78618a2a71c0c37f85349ea71c547a951438bda1822323c305210d190e32386ff0c853cbe269858d23313c9638c877a9e471cd49424ee1835e480276bc2190d0e183a422c013000a454a3dec6930c2d103e018906b081e21143de4dd98ae61e926bfc67f2485357626284e48bab0fac8a140b78baa1d442ea80b70e5a1cbc7b2879d1dae247a05bc0b7016635743cb85c49abb02dc0598fa5233e1cb42e34d5582963572499c1431aa524be6ae813f1aa924ae0aa8151028e3762487c2550fbe04aa2eac90f11ee157c0598f95016e156c2e38d7f0a76018402f805b250e4a242ea8f230dbe) (ReplayFast.packedGroup 6 0x15d4a2854eb983a30ac2a089b6a9d314d4890852ea6e7496c9b98748a9cf195c9a654e58e321c7c5e054e38e0213ea0f4c1e9032246baa70c72119b1537e05780ad07c93e762d18f9ca74f4e9c56c54dd96860e1c4d354db888a155c22f534fa69e2d12a6cc30f07c93286650857718c1535ea558352a08f13648238402a9ab2e341c089b4a8e7131ca394f9d89923e72a69c4c90f5d5146a2888d4a9a31c8c438877aa99f1c8c3928ba8a99b1cbc2b054cb81621722813c7330ac11e7e81393108ac31e7c2b04c7398e615d42bb8c6298e7328c2c08c72a9930ee41eb816f0741531e8f68c4ea98b224c8f644b5896a129c05f4ccb93d6151c665538b8a864e2a7d8c1ff1f61530e9a48b4ca717153c4eb4c91a716150c64854c1a8a630c25d6c575175952fe39d8705256f17e495b54bd8bf6096c32254bba7d2009aa5cd49b191e151c4e354b78a9a254a8c2c5a3230952d62a389f2a9671064280487190e21442a58c6f90ad1461646388c510ea3cfc8c28568a7974f2c4bc54afa68e2d22925d24b118952b69ef8b52a31b154c8c654ab843e08bc01354a98e7a09842fc84410c895266a4c8b84a94f0f9418e83190c85529626c91d2a9472e24a50c381136149ae3cc86b924d63dcc372549f8b761e32a4ec37d136d203e17b880e8ad721d42b5505d82ba417461b549b8a9a14fc4ea5499870226b2a4bc69522d152564d483811701524e4378510a9231c943958cd2a4834904457548f86fa2a8a58fcb1f195d479e39184c90b46479c7bd54158e665052a46c89123d932962bd85731949522e2ca87a4a37f46fc7bd54838b22520a909c5730a8a484c79954898dde22daa43c20b06a551263989448a837506c5aa51c7a38e1742663c59b0b42331a5d2c7230e4a2e9242bc59b10ad521639287a493a7166c2d089d2a82f166ca0b54838d2a469aa40c3af15ed51fe3998750a8fb15ec2b98c9c96e70ee45b9547b86fa25e2841c49b0b81129625290828fbb01843ee5479804a13729fec4c90b2e4ff482e5477a2661122a3ac409253a4cf43075473898a3082a38c5330a6a127c2e2546f898a4932a36c72b0a214c3634c930ca8d72a8c1c489aea8d313647ab5467871226a2a32ca9b0712269aa31c37f131549f693e85cea8c308c47c1545f86422a72a2ec4d926c5516e2a689aea8b304f42e8545786422a82a2ac4d90e09514e2cd84c70af61524a26887711d248ac7dd815d07824b72a26c863289a139aa28c8730ad1513e086823b06b1513607c8354a89716849924f9f8992165c7cf51af874646bc1d054498ab61d42a23c79d0e952d5e2be857b16ad511645288e70ef5493e2bd85cf1106218492754438bde186aa1fc73d287d51063499198a87f11143224c6d98da316262dc4c7116d03460ce81a101a2025262ccc5b0afa15cc62c4c5b98b615dc64d543d8dde4892a1dc7110bde4742915c4c7245550e6119861ea7d74fac5a954378e3e1c6c5cf54358af615d467454338ae6328a8bfc57322fd2ef638c871f0e362ef28bfd05d0b2e45fa5b9c11106a92dbe3b3861696d32da45b9859716dd2da62d0859b16d150c61dc9429074206fc0ce4b798cba19545bc4b598afa15cc5ac542fa85e0de41c18a8ea85f262c1bb894ca85b1c7c38e8b82a857150c2a789aaa85306740d080d103e54f7e9ef8b8f06f226daa13cb8706f226baa12c7670f1d508e1cf94218cda1c12a0fc3d306e14bae269858f25d5507626992eaa8370ebc57f535b8b42150c9ad8f24a8331cf413085ef0c81505e2d08c20a82b157c3a854138d42194436a541188464f3aa07c49b25621714a06c1cd07414cde34c9336a8171a642148616a81316842a18f40a80f0f4c1d0540587a60e7aa01c7310ea14eae3ab93aaa80316847df53ff83b6490a9fec87710de3e7a9fdc86f10ed3f5617e8fd4a7f31a4c30f53f78992159a9fac3af15f14d5e2cd9356a7e71e742af8f64a7e30c3437253efa7de15dc2b98c78a7df33a42be8c72a7db30dc2b98c40a7d70ebc57e53e98e7a4f9e2fd8704a7cb168c2cd8cd0a7c72d6c2bb8b70a7b31c0c38093d8a6d34da407683a2a7c302f49ac53df86f60e1c4c553dd986215cc61d53db945e15cc51853d984ca1922828c70720a14f5e2d18ccaa7ab0e141c3894ca7a715e42bf8c2ea7934f2462053d18bea088430c53cf8d264962643c7190e36321a9e6c73b0e094f2e1c08b3ca79315fc51c53c7879e0e7a9e2d3c5149215f453453c58b0a15fc63c53c3a78230142c28a30a78315f42bf8a28a30b3eec0ae9184a77f327c2bb8c5ea77b1c3c3998704a7772e642b98b9a9f333e6492d53b98d0e229291fd23f11294ede26384c519914ed610c821514f54e169c28a14a72b0ec49ca53938b064e4a637c5750b0231ba9d9c685081248929d8c0f9069d4ebe2ba857b185d4eb646d8f5110ce0d1c27353ab898e48929d4c40923354ce6130933899d70d1c7a84c6d8aea16042bd8c6c963f15d42bd8cea95cb2b9458f812112e9456e8ad8c36a74f0e1c4b1536987464da40bb53a58e621c129d1c50d1b614e8644891c4a73f2284427539d8df20d3a9bad37511294e6e2d0877a944315ec51053998e7a0dca9cbc0b903d948963859224a71f1c2c9c788daa72b0ebc50653938af628c29c8c38312c54e3e43392eca4771a2403f923a9433)))) (q (q (ReplayFast.packedGroup 6 0x194eb048d170ca6344ab04c64f0cb23472affc02f2bfd581e14b806c9ac3050c0aa81591ac158160748124ac07541408a5601a42a0b02837d21510850c8e83783229ab7356c6b381411c1538260d58e08abff0a240324d5b82ae05146ad55fd8aba4b3aafdc341073157e60e581389267053c0e8892b1265202e0fc82c5101557de6d38d991b3636844068da2a0ab06a482a8122abeb0bdc1934e1986ba3862af9c1cb1eb557c60cd801707c157be101831304d157b6075904f02650676a1481bd033954f6078953cabd7035c0f955e989320fe422455e78c4a49cc40388a30cbd579645c84372bc700340099004abc31684aefc9ab03b628b2aeecc431372076c51d5081862242042ef559f8d1a567a357c48f0d5d576e0758136abb30c6c13755d7839204e2aeac73b088a1922856c04f215a0912ae9c57f248544a611883530ee21dac8948618aba30ed41ac55cf846257362f795cb86a61dc430c55c98bf2111c3225313898a14fc98984e6ab8f195c33f95c58e12378437686eb26c955d608891c8a3a7126c2374b0f961e25b42a48966962b2c54595854b12e52c3e2a7854d161d43d638a91d2871b0d74aba90f50719570e8e0835d2b6d57062fb8640ab7f3cdc27d55bd8d6a19d2addc77309f956e61e0824906dd56de988902523d956d631d845eab670eb445251ab809e54d223dc47b2355477e3ac81db075a477aad8c1bb01be4032232c3ef0c46119200ac3ed00760052ad7c1fd04d156b62459108ab57036c02d81cd0f8d56a618980beab4f12141f78434840f0b041038672ab4b06bc09250ef836e43baad1c0d5092211ec049801b08dd568634885f1045a1862acfc5f10ce9567635986e4ab371acc33a559991ee0de44865287a50e2492acbc0cb00d156563e0906a8c07180c10d55938bee459a496c0c30056421205bc91b124a02dc3968731125a24a2ac8c57d1149563e1c38908ab1b0ee41d0558b8afa173aac4c33f07520e62496c5a10b3624b2ac3c51102861742ac2c4230f79387e1af835d1c3d560e7be92a0a4a71edc929558180be0174abfc6ff06e51ebe3ac833f0f5d3d368e28f4d24cd1ee63dc8748aafb1e6442a557b90c235728b0c3b722c1459e3489166881f0fac20755498c765462121c243289f090495fc3bb06a91ec60fb87b1257d4c7e98f8b54a3831c848e043cd83620f327ecc3611fb14e5634595488f93023c3e45393877a513a520d39314814e169ca9384a4f70edc93d40758afa01d2112c69b044955e61da8354aaef1d545f552f981d64be247dc58711f547be01291eea01f0c248074d7f8e1235fa800c0552001451e0d59146a4030154900557586ba4afa80dc62b203649c2770c0771dc14ee638493b8aae7173c8de8f7aaae315dc45f556f911e183aab6c55d0bd155ae38e85470e9155a61dd956784520d4a366c7350d9a1e3aab2c61727a2109a8b7c0df20851af635e916eaac708a47c154f78ca253da3f5c579098e03fc27387eb1f794d7e45f886309ce48941a3840526be3d42471c8e324b555862cd88c2aabf19d47a78648aabb04bc1b9554d8e7e4f2aa56c29d06e54f8e38080f6819f033c04a4b5996b24f8a20ec5f3083a185a9efd54d1806160460953cba95a4f7c9e553ab8aea4eaaaadc6ff06e1538638c94e0aab318e4382551f839a0f8a9f2c73d0c8933a62c7951f004d08962fa82250c3132369f28c8d19d1555e0138171074153d626c8402a8ab1cfca2a52cda59a53d2a84d5292a1155562d09076aaa7518caa8ca8f07022532a31c38928c5553e96e81bf235d55362ba857717fd552e1dc918e97d71d5c3ac8beaaa931ac433a4b6d8efe2db298cc73b2631068e3b581a298c75524656857d18c555262bd858118f1551e0be819eaa8b1dac372554395e215ec57a553b817a54eaaa0c30b062219d2a9fc30b058154f60e18134a0c302e483043339f960c3c199553b81620cca952d2a502a204fc6b05539838603c40995537838a05f211ec021047954d61f98026aa670394092553187fe11baa97c05d039203cc9a5813aaa5b0dcc1b781c9026951a638892630e225454a34550f9ef6230ca8754cb815a532a5b3c70d16cd538696694e0994b0ef4652552b863209aaa94d3d512f20e2454355278a1a3b824a5c397129540ae815836caa4b2e142cd8b86aa3f0424a18c17128613296a8f8f56963f329458f552386e654860798704aa3f041c1aa551d8cf21adc160551b820e009a8aec3bd22b953f602f80b529f9148629085170e09546618d826aaa2f0c6c1384cc997aa0f0c5c74c8d8b4233224eacc8d13a953aea7794eaaa2b1cfc98c55138b1e3cdc013810909f9463e2c5918eaa2326e462b838716a9458e3869162aa1f1c845dd4c9b977a1d224eacc8f0b46326a4e9c9d313c2168c4ea550d93d2165c4ef406780b2019aa85c7410e0954265a98aab070626daa4ecb8f293a2aaaa83cbc707862e026c4cc370b3631026bbcd8905320a541418d76aa0b03bc38254cf8e32533a927c70b249d540e1c189b88f9316443e445a58b4a067aa80c1f3033153fe49289030caa247a81ec1fb207953f602e80b307c60db2a7dc1eb017e021448054f99692168c5a354f78d024142a7ac71b19b553bea77853f29de15344d554f38a8e2732a78ccbf1402150466e54ef9822151c4d454ed898e) (q (ReplayFast.packedGroup 6 0x4b5e96b899eac531a2cb14562b872e0ad2b14c63b063619e4102827102624652b13c1410251589625095490c7600942244d13990a344ab11c1a90a1604a2b10c5b72255423e1838285211d587e7c2961d8f8201aaae0c371038a03da7e4c48f1f913b3e35895c09d5f004421a4d719d9e3abc14c8d709d9f0a341478d809c3f387c7674f899f1207141cf561bac3625328bcc4c722f2159ab0dcaa303b6281a499ca87276a2a92497c68b2a821adc372492b925624cc49753cf8b06161462f46b98bde1ae439a93cf0c7d586626993ccac2f112c30b5247a48e0aaab0ac4212a1939462108e50a6bf13149af5613898a14fc2734db9898e03fc2734acd9b722b32b08c58b2189583e211941cac1b1014a0e53cf88964f3a923c22906713d5634e8f548f5309841554161890a491a0afc15f02c21ea26c8c6271b21582e3b5874c8c0b367c3028da8ac13134c2a88534ab9320b4ac4509f829a427c0b54e9b8e6a17dc74d55bf8dfe572aa86c6990c2d4f9e34b91a6a7b71cd49f353d3946e28ec9888a3494d3295c2bd8a68885715fc2bd8a5084734f4c9ed40d38d3610ac11c409385720edc93d82f101a6024a76ccf832af2012c76c54bd876615fc452540d849218ba4fdc64d13f54e867f08126a72b06fc8ca528f81ca049a1a5c34b069a4e8445f508da14201aa23fc47f211948be13882a2a33719fc890c5ed245d42d632889f4a03b32a42a789ca9e5b15242a689ec9e4f15242a689ee9e43192c65d4f1d8c9627da786c133004209c277dc31b05553be635f86e4997332cc3268cb89deb0cac12e82aa9ddf274ca8689f29ddb154c2994eeb8d223b6e2fb86749db30ae415f82409dab57648a086e49da71b0433a4ecb87b604d2764d505004d3b1e389836f06e60724a91922d02693b0e1e993389d83466c9824e9b8d8218fa022c04501313a4634d823723313a1e116869b0c313a16a8a80269d071cdc2de87909d03071ca064e7d8e6a1b043204e7995fe2be49888afa9cef1dbc3b8819e864757fc144832294d7195c53548718e4621c47bd40cf8b1e56fa01ec03d019d39d602391a285b30b6419a4e67a47a161c2a88e65809a13ea730c70b0e1a25ea72ac5f72729394634c861e9c9b163c2804e4b8c961a843908f9a9c8f1ac48a443e986ba0fa2721c7150e0938f6751814f1c0538deadb8a048f6733644fe854119750fa61828252833726dc4d986510c9a26d43de89b08237036c45580eb053a046c0e5902b2241046e06d804108a61174455829d04e63e3c22c80eb00ba066c3d9953d026e04d4a3f80b907d238dc720811b043e08a496e82c11c860564a758e3d1356462c2a189ae9c8739b47788f1310323b72720c70106dd38de7528e431d3a3a8c28381ff185626ac01394eb0a9e13548c58c2287d303ac3d9813728fe09cc71b80eb026a069405c81372a7a39541f48f111d9a3bd4784848b019a0be431395e487d30d6c075805d07d20e947238e411cc620647754e479c8e3b6a720c627060a39042458e3b2bca0fac0668ef89c83398472043e986b607fc01383e91c963b6c78f8e3b091a1214796866f1e4d392e7268ed51cc63bec02b830500ee392c24784871e4219bc78e4e4b819a392a726c059091638ec7248ec500ee033417d8e4ba00e451c1618391058138ee3138e4c9c6f03ac3d9813728fe0d6c139805d1c6e38ec0ff802707d2392c73d8e9b1d423a4c313848b1c9b0c1480e4e4b8e8e38f6a7589b718563cdc2a2918b188138de075813728fe0d6ca9e82731c7a392c71b8e7b1c7e20047494e4b9c823a5440c8e7c9c7b38f474888191cf138ee7418e851d0238de283874718551ece13980eb00ba1414a2490292a7204cc05c81a51c963b0c76487b31c8638dc7418e751c9a3a0271bc27327964b7471d8e371cf639dc1cb874717a938ee71d8e931d2239363a38627189d38ee1ae9097100e1f5c40c8e3d2b5a38ea721ce7f1c863a5c40c8e868f673b2481494490a0a09cc73293cb29560fa47288e4d1da63b0476c8ec71da23b7418080cd0f6539467288ecb1e1a399c40c8eec9d97122c21a884f203e3f747658ee91dca03348ff4ecb80ae0bfc84b902106ba033477b4e5180f201dc7284e65a0523992764c1ff004e136408d822925ba0b02761c73b297a57240134ebf98a22f441e18b8a9ccb14149e594ab043e08c411492dd09b20b04297873b1c8e39941ae8ebd971e42d45c54e659caa3c2477a848b251d391e7328ecb1d923b0c7238ebd1d9a033417b87b29ccb39547248ebf1d8a3b5403b8397019a01642459147133e0e045ea4e4b81d604cc05c953904e639047258e651db6395476f4e659cca3c54795835d02b2262a732c2732796087c11492dd058239547888e6190323bba72ac74702b226da725cea51d423a5473e835d0e8e2e3a0cdc0eb033640a497c4e419cb6398472a8e4b1cd6399473882fb0c4e0d741298803100e20a43eb901925b6056428292f91c814bd624692f49d57582414a828f05063aaab04d60904ee0a1c76356099d6e09ec757548984c20a9280dc59b1e7e21cca44877a9a2316342814ad581be17a2568c70b0b062292566cdaf1bc6060c6f34acb9b5236846d5848d03ee0fac80d46539596194c5678ad50c962b4a565cd1115a22b343288aca95a3193432b8ad09a23195432d865d1a21) (ReplayFast.packedGroup 6 0x368c92e83171b4e453c3718db11b32122c1b18e3a914736846d984531b56189c33184591b52104413980d700b6228c05c87fd100e1f5c96d850720ce36c2af3c363212e201c3eb850b25b5228e157849722de1b8c0df81bb2bed198e22c8db31b4236d4312841104e6228c22e8daf2bce0a846d287470cc6227c7f9884107d25a2c8398da6914736cc6d08625082209cc3698da50542367c3029273100e228cad3969188ba36baad3c7470cc110466d08db301ae569c6da84111b4a3e3c7f88d9f008609e42298aca882310446d58db30da609fc861844f2bcf367c30295e6ab4f3684ad38da521fa10466d9827f08ba36bc22c8da907d6189c17c80d71fe2430c0148d9f0c0a07dc20855a78622035c36f833aa73f5a4c06b8ff1063206fc06b805b04e60a7c6d28db32d2202fc6d5849700b636d431186d3229e11742488db11b5e36b43a385072b4e4e7c3315693863206fc02d8041008636a4b498273053e36946d996911b560facb4ad16f1b6a1b4c32f56938632006413483651b320d6c135862100b6035c0df80bf0906010c6d496911b560fac21b914f109a11746d88f851b5e06dcb47569180b6035c0df8319214d5a3e285814b02515a3622a8dae85db189c3128dab05da36d2b45c0cd1b3a09ec04e80c100b61ff41298da306ba0d846d38d9924ba1fcc2498db52ca636aa487c1b500aa0d8c0059021205e40dc007825480170024005890ead130bd4186830f1b42369c0fd8363228b09543ef9144ad0f06a40d596859b320d946d351cfa39e5a0e06d8d4ea39f36cc060802f052201a43dd880901c2473c6d250d1828204cc6cc42b185ee0b1486882b0ad03188c6d9564d86323494010964d0e0a545439d8270ac9b038c010811f0a0a0c6402f863304d609c4139835b2d02049c3f18f850fae1f04b268dab0cd6569c6d6564d838a128405f80db01825932b40cd990296051c6d7845d1a9d59fe7f787d92cfe0d6c1b28d99028e04a2b3fcf471e6a36ac310843aacfb36bc3a8815b0e8e2562b3dc0c101be036c2288d9d1a9e36bc6d981572c0d4ad61ce92b5039a0c541ee8061039a127c8ee80c11a4a0d6c1b383650e0a366433886350cda36b4a3b8db500f6122406d85050a320bf46a791e9201659e606f8d9cacef42ec6d05675852a36ca008c011002604943ef824eace721344278f851fba0494007824e8f9f016c3e743c98eee0d6c1c883d30792369ab38c3912cdf05fc0ba566d83560bec44450a1853210dc850806cacd701e41809020a12b0be417f8da5212a368ab34c4970f16176c2e356679f360c746da5665853236ca8ebd09923ad598e02f8d252bfe01946cf802903fa00c401390991b5159860e58134acbf189c6d9565d85224e8e0179154a58307f46cf92c125b300647f84a7f9b46367c6d282e9058a29fa960c2050406368c10580d91b4a0ba4162844f1b66186c3028a7f851629fa85ec7fb27453abe1438eae9f37122cad58db09d5f3abc6d0814b217a3e6c17b82fd1b4636d4ad391098cde36b285ec84d0fae3e143e281270252000c04d81b5036e01946d38db11a9e0c64ad54f9b9d5e36840a58f9b1a9e032caff87bb0fb2049c0948011014a10d27cdc05f02964424052848d091604a46da8db10fc20c6cad5883d103e20ac8a78da71b3a0f2c7a290bd071e406438c86831f35442688484591b513abe0a582f906c207dc96c92c11006201c7c287d71d5e049ab2dc2932be9197e3118605239a4e7c32f5659853201aa802c0570faa4014402801308cd4a2e03c928aacaf01e403d8da31b5a12448ee56539b661b4cb2a862b091a11746d787470cc6227c7f78ff32ca5595613f8db2aca710dc0099270907f026c312827f0ffa201c41f9072a1fb114c6d550738da6189413f82f921fa1a9c24787771b620734b2981fb1b460c54839825306b60f92b29c6d30c4a09fc17c9073049d5946369862504fe0be4b28800b049e201c41f86a8aca30be402b87d310fe1aa2847c625211e3f7e000800b1fbd3f667ec8d98ac9f06d46cc85292a7959360368d4ea10f36648f49086ac97213c3e191cd000e01a2b24c81f064d591e1418db2ac8b1b4c6d2830f11b958be31583eb091a10f2895c0bf092a44aaa23c33101b60ab2776c7390f320f4c56ec6b30f1d250631d84a112821124af4962e9283511c776870315ba43da49ec93d128215244a4564386a60d54b14c04b022d3bb6b1481cd1dda11445075351a6a22d52b1ec9a716860e1c6064b0d8d0e1a145865639983e2f5c61c87eb147558b6b16963f15b13bb6b1481cd039258f439b963909a63bb2b1cc63b063647840108019255258e49e556419876152460b563fac5a0eac59f563dac5218ec18d92a907be3e0c9e5451d97120f0c5e745158a3a1454382563b95c22b9c1e18afea78358dc60f89b90a961534687523b92c6269c4bc89af127626a49e0923aac6b58d41374d559aaa35ac0a38e129aab056c6aa5639a262045c1ab4cc99992315ab1bccc92a0e15245c383c3179940c606490309f130edc7c45635a5520ab258acc1d1472040c5a94b0f961e2c52b19c52d0e0958a6b148add896214da507c13114171cfc299495d92ba2b74507810114152b7607e80ff15b925764b3893702062572b18c7991d0558a631d84a12c521124b17c3fd21ed58b61d783a915cd))) (q (ReplayFast.packedGroup 6 0x51c148cd9d037e369c0e08db10376366c54880b9243609ac13480430c420d6c6da8ff5091e0c243f0829110fe032c807521b9b3a06fc6d381bb1b362a441018da3074a0e5c54a4ee19a9e2a4406481411dc236d402181fd1b3e00bc03287bb0fb2486c0d281c5003e47640924ee19a9e05040648a91034a549c13796250002000c01790011b3e0bf4181921b1b4a3b846d1562582822a4413780c9034a5894032800924315896b0f805315220694064826f210a3fec6cd8309038a369ab11cd4f1b5e589c2848db112aa36ca93cc45d1b5e142c87e5081815a02e493c4a9184e6252c0568ff100822a446cf494b9b660a646a74043817209ac6d995491b5609a41ad8621034a02b4021894b1a9e25546d8848b0baa3664286968a8bab122c0de8d9d0192175422b8da892ab072c0e681c11b3241b46ce494b9b663fc422d8041288618144aa4043aa9236ac05c826b1b6636bc134835b0c4202b44a590811b62072c0e08d991b3a41b428596231fe21f8c02187d725b636a2840d5491b5602e4134848b0a0e5a3c4a881311b31252e6d781c9039a36642988db10a1225424a0cd4f034a07f46cf802f152625046d381bf039207140e68d9d1b3247646d880c90a1201947f081249283353c0fe8a930406368c1e089411b3a06ec6cd83a5129525061018da306020f046a781fd152601e46cf802f00a6069406480651ff61f0c40f88451b4a25046d88db3039641b46cc49418b9a254c2458dab0c7658944a0912321015a3e28481a5017209ac13495490c420d6c6d5968b825259263f187d71f91589e6d791e902ae06f46ce561f82aa36740de95d9828e3662a93c48d217b11446d5500fa01e36927e4c50d08751f2e1398fc9037e07140e68d9d1b3636c43e58077028241346a74fc984e606946d383091f920f8414f8d9d1b6636940a186d3019a0d7c193881b102e402441b8ff50796366c3bc96929f93353c0a38d4f1b4e0c2490d8d9d037607046cd8db1091e3f240178d9f05360a440658da49f9306ec8ec82732c3e078a3e5c1c5039a366c6d88077209a353c05987cb1f925a2a826c48f053e36cc6d282fd0da60334b24904c8f9707346d8848f038a366c03b91d9034a02e46a780c90166549c3e58daa816702cc6d9426f86b602b405c82692bde09bc0fe8da31b3e01e418192011f9242f46a7520186be369a805d201201601e40068da3087a188490e521b9b6641b66a782991b4e0d7c6a780c9034a41b46cf802f210a01946cd87bb038e1f646d896270a1a5762836d21b1b6a353c0648da720da36acb47806d1b621eec0e387d92d2b40e46cd5693838e36c290dcd4f0192486c6cd81c701660a646d3835f1b4e36c43bc80c9034a404c41e83caa0db57c41ad8d4f019207f46d381a50c76552490b82731b4a404c4d9881f105641b2b47c0c9034a02b405c850d0916019c18482fb060236d46d28da30dbe0a6c16b8336a437369c059921b1b561234148568b83fa367a90dc0e9243559763698326a43706946a795f106b6486cafbc44b1b5157c66d3835f13150a460748077034a0d7c80040b3817602b40598d4f013a0c0c18482fd1b46369c6d2925d039207140e68d9d1b3247646d881411dc2367c017829100ca1eec3ec88d9252a57662848dab239f11446d74ee19f9a0f448f947cb80ee3b843e58509006236bc41fc44d1b510bb603080bf23ba0c641878da31b42369403c81fb05da032c41f9274a11b188c846843a9f9306fc0e68d9d1f9236c285ec25b25b1007e1018da303fa367c00f95d90c76473c85e8daaabb31414012952f1b5614342858db11b5e0734b3455ad8c7654be2508448a2af0bdc0708da48277029c04e82f500be0fbc8ab86212bb23cd413892a904e6368c0108d9f05ee00bc6d280690f763fbc21a85050276366428680e10ff636c209dc1c90275455e04e91571b4a3f34b2e8d9ea2af0fbc05384370fae1f1404e8d2505ee455cb038da30052080c79a86390c66051c6cc952f0e094e7e9cf8da72b5a368c053809d05ea038484588dd092e12446d58db51b5a188c1f78acf1a9e57c4af78fcd04e64e8c6cf55f186ca36640a390a0a73f0bec184939eab5b0bdc181939f9b4a36d4070849721153abe31191cd0baa0fbc23ccda908f236b271dc0d9053e0c341358ff11b6601040219443008601043028d9f1b320f846ce829f02860a3c4aa4acf853e1164070830d1b664b641358acf0082367c3029443051e2a92567c29f01c23fc2549c28d1b3d197e6d483eb0cbd2a461478db28dc736b4331c3ef086d0f861f0969088230d7c6cc43e188220f8414e8d9f08b236a42298dab0cc64e7c6d3805b0dc636640de813906ae51249e546e386be1b8a451c50b1d5d198e22c841107c209742298dab0cc636cc14e829f1b4a016c6d483eb114636640de9694914710441f0829d1b3e36a42298dab00b64e7c6d3835b0dc65a421f0cdb308a636ac331845d1b5e10449cf8da70e8e0f84af88d990a160d7c549944915210f866d9866308ba36bc3a384531b5611646d48411273e369c02d835b2186367c30286e31b320f841b580190ea22b3ca21951915a6188c6da46e3836a142cb478eaf0fc636943eb830d2b5a453c6d8466384e636cc861828f1b3d1046b488663082209cc6d08db301ae016c22c8da9092e114c6d583eb1146) (q (ReplayFast.packedGroup 6 0x36ba46cd3d927d1227e183850d0c56451241fc48d106f23746d543c99b3a03046d2814103520d6c0078293202620f41e486470f9725040914647828206a4071800323b259bc83145d59b3a003c0d481e30246369c1ad83dd29be55e47ca93ca8b5309f4acb44318942003c18887ce881f0c4482142b38192055c8354291900e3fcc3eb87bb086e001c035426f853e190a128c303056507de7ee8982838341a46d44145828a36ba059c06d0f761f648794043850a36ca00fc2810f4d003e00f8da11b660a0c0598db3001e353c00f8da1008636640e48da703820fa2021c00f1a9e02cc0218da51b66007c6d083611f1e367c0fb81c104a102ce40387d71b66003c6a7801f1b42117422984591b5e36ac6d4862725b6141c28580b31b61010e6d9800f1a9e0f846ce801f1b42069413f82f9019a117422984591b5e36ac6d4862707d65794021848b100e36c43eb81cb0872142c6cc41c18c4e43f2059c1cb1b31003e6d9801f1b420a1400780c91b3a06f40dd81bf1b32366c6d383632c3e10c482f8f85000a5872007c00f003e368414281a5016636ac31395e5060a369c0e08941106d02ceb0f80b2838306fc0e48d9d02823662059c0b31b5a01ec00f8da1050a07046d8800f04de36bc1489069107d0a4603d801f1b421eec81987d923fe369c0e481c51b3243cc6cd426f803e368414281c11b6201b43dd90330fb247fc6d381c9038a36646cd850923b25692059c01f1b420a1400781a508a2112c6d4803104de36d405982ff038719bc6d140b3ac4e007c6d08057034a3fec03b8d9b03860714059426f850a0c1c847400f803e368414282911b6a027c0e08db1091636ac00787bb00da1144b1341c1803e36840d281cb039a07046cc826f1b4d0a4604f80a7003e36840d2848f2a4e36c40e581cd0167421c6d34043814e007c6d086270916094c6d881cb039a36641b18da6801f3fcc3ec80a7003e368402186210ffa093c1298da3001e02cc6cc83631b4e06fc0e68d9d1b62236428491ce8167072c6d884872211010e3ec8809013e007c6d081a50166369c0218db1039607046cc826f8c8e3672059c1bf039207140e68d9d1b3247646d888d9090e1414af48dac8087027c053801f1b4206942438dad08a2421c0e18d9b0cde368c0fd962a803f007c0218d9d07c206f4aec8d4e8087007c02182911a9d010e0aa801f808606942d487d90baa369414f829b1b66353c00f895500a609bc6d38db10f8240cc3fb87cb1b3a03240f3906d0b9617346cc8daf0386366c03b840f0dbe36d4059848f2041103e05d80ad0982114422b84711b5636a4302840e8f9706f420884308bab1754106c0cd019636741f08d4e803f16a43ec820d008606940e481c5106e36648ec8dab0f9604946da801f23c117562d487d9034a175440d881d20661fdc1378d4f07c236740f390fd07c2367441b8da7113e36c42e69690913f072c0e38d9923b2078a2eac31f041a010c54885d5113e36ac15681fd23c236cc757c3231b69227e2ea8d4f04de40cc02985a90fb208340d280b9106e369c17d889f255236cc31089551b62122c810800d2141227e18f82ad008517562d487d9041a010c54883e1053a36746d98d9f064636d42ea8da31e8e36ac02c88371b4e19bc6d6807b090a59b241bc1a5039207140e68d9923b24a4c6d845a9841a010c54887bb102e227c1378d4f07c20a7c14e8d9d1b4a367c2d48f351b46175617b82c520e916a654880431b660a74310845d08b236bc30295a686470bf4b2e426f9b66010c548826f1b4a0a6c8968d9e84df032cb03420d808608346a7826f053636946d980cb06461eecb034323841a010c1378db312aa36c46a7829b1b4a032c029835b034a20dc3ec83230862369c6ce82fb20da0f2c6cc8131135623e42d4966c84df08346a7835b1522367c017806b0f761f64191820d0086367c1378da51b6625546d88d4f005e09841ad8a91017634947f787d908623674064906d256636643e0836b026220a4a3b9019071e36ac6d7848b1d5e36d422b85d525be1b7c30290b4886306f40dd8d991fea366a137c20d1a9e00bc1ad8a91034a032c03287bb106e1f64191826f1b4d0c8e0df81c9038a3674b4a8d9884df032c17d8323078e0b0c1628430841b010c130835b15220a74106826f1b3110c66d183911e9d09be6d981a504de141409487e110560e3c80c8daf1366194432689b51362116c9fc426f842e366c0e38db113561434284968d1b55085e7fa87e110564064b48420d80860a741ab826106b60f846ce829f1b4a03346cf8a91034a02ec69281c903860dac0988da71b36066447a8979135624eca3b88f913660bec6d584330862401c8a3820d042e057a021ca91008606f46ce826f1a9e2534148c1592d2109be02181bd1b3a0554548894c80872a446cc80431b6a3b8413782909dc3402c6d5921b1dc1402e6d9908106b60f846ce80431b6a366454881a5258238ec6d280cd05fa1b4c0a1927902520c9c40f87e09dc342041ad83e11b3a010c6da8d99034a12347708e3b1b4a033417e927920153b8605692d88523366454881a51a9e587c14880c91dc236bcb1191fd12833e143e0806c8087366454889410086486cb12c1471a9d486e6cc83e1201f050c6ce4941815a00647f88d991a9e403c6a78d9902823b844a08daea01f) (ReplayFast.packedGroup 6 0x407c402852b1b6a14b424c8dab0c56198c009927104e659546d290650d51198e24184368a5b03c46cd8077042e120c1378da100ae1f54402852b1b5a36d42418077042e015c3ea8805204240cc80f852d0aca36c424f8dab0c56198a296c48308ce0fbc1f68dab1b52113c2268d4f1b662554142806c8a57120c25084a3093a36ac6d8852d1b5905a61378da100ae03c46cd8077042e06c40b481ef0a56120c25084a3093a1f546d58db11b5a2014296c5651ecd14ae0b481ef01e2366c0d8826f1b4201dc0798217001e349429686210c6236ac6d985ab114e368c295866f1b6236b424585652009229e10b81fb072e1ff440ec7ff0fcf400c15a45ab801e09fc1428da50f9e353a295c66d0a561c12296c02302d214b40f780f11b3609bc6d080f3003a003c05f86af00ae003c692852b0e0a19b440e452b8f0e14ac2e4452d82d207bc0788d9b00ee085c0d8826f1b42015c01180f3003a003c05f86af0faa20142d587e701c634946d888a71b5a15940b583971b4619b4382846707de36ac296952e914f366c02b866f103b40f46d146af9a4a1abc6d8848b090e36ac6d6952f0cd658ca357c00f1a4a1f446d586af090a36b2357c6af097e19ac35987050a56171a3e8c5292a5d16ae07981690f8203c46cd81b100ee085c1378da100ae07bc054801d001e120c05f85ab1b6220744018d25214a036c6d28d4f04fa0c9c368967b1b5612146d686af0c421ff40e146af8d9e19ac3c387048b57122c6d580e12cf636920f7c01d001e0304821416981e2366c0d8826f1b42085c071801d001e36d43e880c1017e124c24a8dab1b6218ac3bc8169114e1aba0b4c4951b6212446d68565013e1f9c43e81690b5605fc2e581dd03de36723e8cdb501e2366c0d8826f1b42015c03b82171fd641b43e980a920423f7443e901f210214144728dab0c5610f400987d091cb14140788d9b003a003c2948db111ca15946d684a50a6d42060788d9b00ee085c0d8826f1b42015c83687d310fe42046d8908f212b18946d9508f8ef2085c357508184de368402b80f11b3601dc10b81b120da408480f87d31fba008c8938dab0c560d7412ad10104a941b6078848f091a12246d88dab1b5a3e44af44feb801e3fac39d873d02713fae0798d25086717dc382426f81e63494137836b0e0a17dc2194635a5123672219c6351b5609bc1b28da706d603c46cd801d001e10cc06080bf0922125c24a8dad1b6a36c43ca85650ef25a0467c443381e2366c137835b06ca369c31a8dab004209ac7f58db504e601640d8812f00ee085c00e800f22de125c6ce80bf01b6353c0aa89b3135610cc7e94feb84e601640d88077042e0074010800f091a1f4c41e881f1fd602fc06f80e11b3a369483a914d058643241c882c11b453fae0d88217092a3fac6d8463584de03cc692836b0e0a04bc011863521c109be07980211a4a09c41378dab1c7718d431e870484df3494079802104e2418c6da862101e2366c71d826ea0bf12546d84e3b891a124424a8dad1b620fbc2b284371092214c2334633903e0c8a137c01d001e02fcb41801d001e02fc0608d2501e6008413890631b6a123413482730c4203c46cd8077042e1eb400e800f017e069cb3c42178042349417a905f04de36d410b82710c66366407990628c670bd400e800f04de36d4010905f042e09c436180bf0d8209a471d8dab0146038c31980711a9e051c834c00f252a04946d885050a16171c6d785dd0ba91f2e00790ef024604ac6d885050a16171c6d785dd201d18ce17a800f04de36d4010905f042e09c436186c10c4238ec6d580a70fc61f5c7e4843b213a36c216cc0df01c2036c6ce8da51a9e0504b03421784de36d471d8dab20be029c071800f1a4a0d6c10b86210c661b0436190632a2a03cc6cc85c91b625924877421786b609bc6da905f0146027417a80e300423494135827305b2369417b82fb1b46369c336836506ce1c146cc80f51b361f2c6a783e11b3a36cc0a182168f97051c3e542d9801e41a2137ce3b1b56417c053809d05ea008434f830906060bf46d38da31b4a41b46d683ef04de0d946cc82d904d60a7c6a78db3028e188c85042d9a292098434582d884df36ac13882691f9a1884139826f1b3e4e8c6a7506d8612369c71d905f05ea0084007906d04e23a6c1f2506d8606368c33882fd1b4a0c246d3869f1c76417c04e82f5004234941ad836506ce1c146cc80f51b3618fc135921704e60a7c6cf8d4f005e051c8424e3ba0be349471d8dad210241b46da5081804600848f0863b0cd64252836c2f5001e41b271dd05f0146027417a80e300421184840835b216a369c1b2908f1b3243cc6da830305fa368c6d2884323e61a446cf914904d638ec1398d4f028e00bc8548122a1e73664011863b2a5e136cb2680f6a16b417c0118d2506120c046da8da30c7619b484ad5152a5d423e1c8908106b6417c05180e306ca36648478d4f07c236740a181230fb61f9484a84a1093e36d46d8830302d6368c1ce8d9aa12b0bd400e800f01b602fa847d08120be0d946cc835b01460bd4071801d001e051c0918f850f8223742498da52cf602fa840d05f05ea008400791e11b6a41b617e88dd1b4941a69cf8db2a0c718ccaac505f803a3684805c3071b6a003c24b90949dc31e24a104a918f1a1bfc339495582b6))))) (q (q (q (ReplayFast.packedGroup 6 0x85c03b81270fa621fc6d9863b1b6a188400796450d51049e09381450366368412f801d001e0304853449f81ea38ea126c01f06c23662093c0f1003e3664126812686d30c3c18a8da51b46083413e928a849b114c6a78043028a03c41ad801f1b320154010863b20a657bc1348db51b6636946d183190da6083414b8da7036a483c40f95f48367007c6cc836101e1010e02184531a9d010e00f8d990086051c0d94043890603c41ad8021001e010c0578db3052e0a146d2908b1b41010e1398269008506ce0d9809f00d906ce24180e3014a007c6cc87bb0fb2049428280f1001e11446d78db30a1236c40b48da5052e06cc25d85c083671f0c40f87bb1fe6027c24181450366368431d8eae8367051431080f1003e366400e800f06c61ff46d391dd1b4505a600f8d99003a003c1b44145803e36640718023028a1124282845108a6353c8f481b3014a027c0928fe102d106ce011814508a6353c2258da90062114400f91e91b6611242828d9901c60074007824d1b6206dc09281b31f0a030406587c1017e3694035830d050a3682126c14501e2007c6cc801d001e09346d283699ee603846d3908b06c63682126c14508a6353c6d9801f1b320074007820d052e06cc0d481b51b3a369c06f87fb05da36d2021c0431b4106ce01181450892141400f8d99042e038c12681250366212a126c01f2bb10516078835b003e366401080bd04e2049e1b08da081e3124c00f81271f0a1f042298d4f028a36840e08da5049a47a422680f11b51093610696071b6505a6228844b02d10706007830d11b905162298d4f024e3e143e087e11fba085c0b281451b4a027c1b44145842e010c0a24169a3d207020a2c14500d1059613e85a9028b00141264127803e3664011800f1a4a127c6d38145014a06dc0d481af06d236c46ce8d9b1b4a0f8407a8d4f02d2368413e8127089218c406f81651b69049e00f8d9901c6141428c91e9024d05a604d831902d1051600f8d9901c6048c0a29624893f007c6cc80e3036a048c0a28d4f08a247a2233c2851fbe3ffa0a2c3e108aa05146ce4369803e3664071836906220c34187830b1b6a36846d38da308a236cc31289831fba114c3f08d4f23d244ea208c7df13050da600f8d99042e038c00e800f017e1f3c06080dd1a9e36740a081a9024640040d9cf85000256520b4c01d001e02fc00f8d9901c6008c0108d25036e06a40d78db11b3a366c1f091511a9e38ec135844904e6141428c91e9274201b2082c01f082103c68a58db2803f007c0828db50622369418d8da104f60c746d383171b4642bc00f81051b6a0c6c6d080f11b360c746d383171b460e5c0fd82171039041600f81051b4a0c3c185830d1b4e368c6d081690ffe06cc310835d130506ce0b487ff003e04146d2830d1b420c3c6d3830b1b4606cc6d5835d11c106ce00f81051b4a0c346d080f11b360c3c6d3830b1b460e5c1d2869f017a008c2248f9122b236c46d987790c4a2fda0b4c0f11b36007c0828da5061e369c1858da3072e0c346d081fb042e1f9a082c01f017a03cc01180211a4a06cc6d084671b56041471d8449025e09b2082c4671b5606cc6d083691a9e0a4c02980f11b36007c18c8da70626368c1068169017a02bc03b821701c6008c007825f20da112481081050a3e40cc0bf8daf00da055c0f68d9c88cf0da46a7829300a603c46cd820d02d201dc10b848d0fa6207c10683231b650da60788d9b003e06cc6d083191b4e0c4c6d18397074a59d4106880b1b3e0a7454a41b3acaa06cca93848d20da36bc6d586210896114c6d48d4f1b661b4c8a587c3114244e20d9c169036509be3698db283670834b288db282d3007c05e80af01e2366c10b801d013602940d981a7036236c46ce8da70ff60f848fb83191b6a353c6d28da104fa05a497a8daa82d3003c0b2c2ed1b65007e00e800f003e02fcb3c83691b5605946da801d001e007c05f826f02d2123c8368db10bee14a47a18e7d094a12f4906416981e2366c0d3826f1b4205946da909504de368402b80f11b3601dc10b801d001e007c05f80c10fa621fc1b48dab02ca36d40b48da70d5259146d9436982ca36d424f801d001e007c05f80c104de36840788d9b042e18ac24683691b3a069caf2436981820f8497a8d4e82cb127c00e800f003e02fc06081691b4e09bc6d0805701e2366c03b80f3042e008c692852d0cc636b42d783690d5e1c1433683e51b460d6c09781fb212e1ffc81b900310a6408415a816508cd0da6007816906d2369a2d7cd25001e03cc0b48da70cc636b431086310b5e36aa331c66b06d21c122d7c49f003a003c00f80bf018209bc6d080f11b36085c24295e5034e36741f087a71a9d14b600e800f003e02fc06081691b4e09bc6d0805701e2366c03b80f3042e008c69287770f121e2c3828db1036619ac6d684870aca02a43ea887d100a16bc28284678bee119ca9783ef1b55127e00f826f1b4216ac6d943698f120da41f2401f803e09bc07881ef093e353c06580c91b4a367425590be893f366c2488dad092a36c42b284931b6a0f840cc864307c236746d084931b5618ac52e81dd0956339200fc48304de36840788d9b042e14b40d981a71b623674251849f07c236d46d58d4f0c56007a296c483016209bc6d0805701e2366c03b82170fa640843ea8fdd10fe) (ReplayFast.packedGroup 6 0x85c07181051b6a0b64078900f200105160218dab003e366428280671b420d8c0828db505b2597c00f8d99042e01548109037203e019c6d0804304aa36aa082c10500ce36840218dab003e366402a82170c560514810901f206e09520a2c0431b56019c6d0862b0d3e002c6d8801d001e01e403d89211b4636b424d80bf299619c499d410580ce36840058db1008636ac00780bd020a01e403d8da31b5a0c5c6da85c90ce218ac99d8920820b04146d280af00ce368400f8d9900aa085c00b9021206e05146da83171b46425c139827d1fe2353a0a2c0431b56085c315965504a504160338da1008636ac00f8d9900aa085c188830b1b6a368c3158079048e260a033c00b1b62019c1898da300f2085c1868da5041a007c6cc80550632369c0da88890fe21f4c41e80bd01c6003c0828d9d06d206d428285c10b92172c3bb81e702420f2a082c067003e366405e800b1b62010c6d581050a0a142c6d785dd1ed904161f08d4f00ce0c346d2820d003e366418c8da7036a0c4c6d18079015e002c6d8821701c6003c42581b323d103c6251878b2411019e0058db1001a010c6d5801f1b320074007914f092a367405f81a901b6353c0a080670a0a142c0e14067808636ac10b8066801b007400780c10f8d002e0548d9b01ea010c6d5801f1b320084692850d001636840828319001a0d6c138826920c609cc6da80f1041a36947e6829f1b3e36cc6a7802f028e4232078c0a91b360414006835b0042002c6d0831904e20cf46d180790c42007c6cc81b7008636ac2868055042e038c00e884b0faa1f5c0a68dad028656c46ce400d801636840828319003e36640db80431b5614340548d9b01ea085c07180211a4a43bc3f187d701e240bc03c807b001a368c6d6843d0c4209c433883670e0903c60218dab03de03c2082c00b1b42010c6d5801d001e369c0828145018208346d2840f061a03c66da968101e105166d380431b56038c00f8d99020a43bc3f187d72012002c6d081b70a1a015410b8021205e59ac0068da3087a0c4c31082d904e236d41b891950e721de4498400b849a05146d280431b56059c6da862b079a007c6cc81b70a1a085c07180f1001640ba1e6c0431b56007c6cc80e306160c3c6d18da706c610448774167828a369400f8d99036e010c6d5850d0152366c10b80e3001e0c440f782d9205e059c1ad83631b3a369c06e83dd02e207b20b3c1451b4a0c440f7801f1b3206dc0218dab0a1a085c0718368828b007c6cc81b7008636ac286821701c608340a28d4f07c236740b38db505b20da60a1884a85b301e403d91091b45059e106801f1b3206dc0218dab0a1a085c3159655024d0516106801f1b32085c0db90ba824f22e4af1843c815305140938db50152368400f8d99035e085c007831103de059c3e790bb1a9d059e0938db5003e36640d78077008636ac02a82170906127425187d51b5a36c43eb83ef0a1a10d20a2c01f1b3202a46d083611b4a05140548da1008636ac00f8d99003a003c0b38da705b2120c7cd80bf01be353c46b8d9c85b336940b38da7041a049c6da801f1b3206bc03b80431b56085c071800f205e1414286850b1b6259a46d74167828a08340938db50152368400f8d99035e01dc0218dab00aa085c00e800f02ce1f343e98f3910a620f4282850d1b6214ac05f94cb0eee0f2a0b3c01f1b3200740078483017e036c06f8d4f251a36720a2c20d024e36d40548da1003e05749f18d99008636ac00780bd063a0c5c6d38da306c605142458db10d92172482084db2075049e0548da1003e36640d780431b56085c315848d02ce0b646d2820d2ca6049c6a7836306d2369a16cc167017a010c6d580a91b4218ac00f8d99001e0c2c1878da31b4e07ecb448363113e14142858db1038717946d74167808636ac0548da10c56007c6cc816706c203c20b3c01f1b3202a46d08361024f010c6d5848d003e36640d7821700ee01543ea87d70fa63f740548da10c560952078c0431b56007c6cc80e3003a003c06080bf092a12446d88f871b5902a60218dab003e3664071801d0042003c07880a9018208346d2830d2116103c8528271092236d46d8835b1b5a36cc3118f86815305740788127003e3664054831306320c346d18da71b4a0d7c0a240a980ee007c6cc81af042e01540ae80f1024e02a47c280431b56038c010800f04e20d6c81790ef0a0a142c6d88daf092a1792093c0431b56007c6cc801d0042003c241848d091636d46d8831b22de429413880bf01b603dc6a784db0792532a078c15d003e010c078815d024e0c640b3801f1b3206bc03b80431b56015410b80e3003a003c24b916f1b6602fc6ce82d901b61eec6a787d91112050424590690f1636c20d9c5dd03e5059e021801f03de03c2093c1271b6505160218dab003e366403b81af01c6085c817850b1b5e14346d880550f9a1f940b3839702fe451c8388d9c824f369c0ae8043003e366400e800f01e20c6c0f78127090602fc06f82d901b636743dd8d4f0fb240e40a0835b2be1049e00f804302ba03c418d81ef0c4236640d780771b56015410b80e30fa61f54054883d0fae3e1408290ef1b62128c21b83ef1b5a049c3bb87ca824f0f340e140f1a7c618fc38180f6808703c402181051b4d010e00f8d9900aa010c69281450366368424f8d9b035e)) (q (ReplayFast.packedGroup 6 0x16c007965705223684805862706c2594cb338ffe8523003c02d80db2cae09cc1f08d9d063256ac05f8db1092e41346da4255841a0c9a0f3c20d03cd06de0db81b92d09093610b8db2848f003c7c541e187224532094cda31b4a04a46d382551b4a04a46d381552d0e0d6c106800b001e091c130899f13660e5c6cd817502fe07843fa87f9104e207c126838e82530bdc03c81552d0e0d6c106800b06ca0d9c6cc90152cc6120c1ad800f0f761f043ec87f7024604a40f386470a0a172c2cf83d30b8e36c2129c2611b4a094c0aa89b284a7096412e829302aa08341298da705f6095416082c320ea0a16867881a84ab0554b43835b041a002c1c8914d107220f481990132cc60dac6cc425385260554b43835b041a002c1b283671b32404c40f882b071e09346d196630f761f043ec87f71fea40c48fd8d9a849b0834afa86511b65091e6d282931299090e4288db0842f369414b82170f8220a403180af02b658d41ad9018842f030410b8d9f242e36940ad9606842f00bc06082b300d2367414480dd1b4907de13e82f9041a002c0079033206e01b40b291e906b604ca0f7cd99036a421a0e1c15b00d907067ec8d4e800b0174031820d1b4a027c04e80c1001e05a420788dd02ce36d46d5884f0c463f7445081c1038636bc14c8747211a19840148005005e18041278d9f1b4207f414d8242838703246ce800f20590706005800f220900461068da5001e018c0b488dd1b56027c04e8d992bb200442868db1214a017c14c8da10c4e0d841488252802357646cc820d1b4a003c031816911ba36ac04f809b013a07046d890a5092a017c6d085ab0c4e0044b398436838357646cc820d1b4a003c031816911ba36ac04f81c102ce3f2402f86271b41070642687d71f0a1f1494a80032cb105a66a7820d1b4a027c005800f06220c341858db51b42368c31282850ffa201c3eb81691b564734901829107d614146d4813508ae47a20b4cd4f041a36941868da1050a0c446da86250616368c3fe880310760c3c6d381690367002c0078135026614a41ad8db10ef241fc58b80f1872203c20b4cd99041a36941868da1050a0c446da86250616368c3fe8ff30f76200c7c2830f1b4e051c0f1800300d505366a780c91b3a05346d0820d1b4a027c0608273001e01742078db50c4a0fa47f987bb205a36bc0ad806b052200c4afb8daa82cf003c060820d1b4a103c6da88dd017e36ac24891cd07de36b20a6c20d1b4a0304139800f00be0c3414d829f2116103c46e8d9f1a9e12446da8dab005e03246d68d9d07de47343eb87c500d6056c8168dae828b0c3413483651b32051c0e08dab04d6188400783eb006205146da883f086e1f5c3e2966500d5051602f812b801e007a082c69105e503c60be8d9a8153018400780a91b6a007c15540a9815236b40308da12016112c6d484510926003c07888dd055503c66d98da10c4a12241398d4f0062003c05782ed1b4e03c46d1830b055503c600781fb0ffa1ffc7f990030f760ad40358391072e47a47eb8d9a815336841398d4f089636a401884511b5e36cc005800f015236d431280e3015e03c46d2830b061e368c6d387fd10063fcc43e87bb056601a40358d9d0136027c8f49067026a07cc6d885050b961de42d640f19b6609cc6a7820d229618cc3e140e3889636a40188db30926018400780bf11ba030406f8da500d2367436987bb0f86210440f90731e8a369a054c3f900c2124c00780a9094a11ba054cd4f1b66112c6d4800f00c2007c6d2914b0f763fcc819820d04e60c7418b8da71b4601e43fe90970c420d8c6cc87d11b6247fc033cd4f013e112c6d4803104e601a43e0882900c2002c0078d25091e121c6da8dad003e019c155800f1b66018413984511b5e0c6c31d92a922de0d6c6ce81592031019e1fc8061003e112c24982a700a20c6c31d8027017e1294a978205097a54c49b186ce808700346d8848b1b5611446ce8d4f028236bc2e68952803f0384207400d9a9e027c05280a7003e003c00683112149007e02f9676801b36746a78da5001a050404f80a50906003c05f801f00860d6c1e480670b96176c82a81e71b5e000c3fa90330565019e241800f0b89010e6a781412be1007e6ce8d4f001a43740078f42801b0c6c18e8da1251a369a005cd250046010c6d580a91b3603d40058483091a122c2428db51b6236b4237866b0e0a1e1c25792b0801702a46cd801f1b32085c071801d001e002c6d880f1020a00346da82d9094602fc06f90b701b636746d28d4f02824a6a006c00b1b6204140548d9b003a003485b8da4801b010c6d580671b4218ac0058db1020a0034078801f1b32085c00e9655024e06a48a78d9c820b03c40338da1008636ac00f8d99042e04ac0828db50c56243c6d3830f062a36946d196550ffa201c3eb92052c5e11e2095c0bd01e2019c6d0800b1b62010c6d5801f1b32038c04d820d1b4a05a4188830b025636d46d187e10c5607da082c0f100ce368400f8d99042e038c18e83171b4e368c0da8363214503c60058db1008636ac00f8d99001e14142858daf01e2003405e85e481e3010c6d5801f1b32142c6d7850500ce36840058db1042e04140d481b51b3a369c1f080f11a9e36d414092f4820b007c6cc80671b420d840a28da7008636ac00f8d990a1636bc282800b1b62) (q (ReplayFast.packedGroup 6 0x3c099813506b614a46d8848f090e36d46d68db3201a0c5c6d190971fe61eec036d14b2bed001e005800f013e02940369105000d027e0348da12cbe001417c809b1a9e09f410687a6800f01b402e809f090a001c6d6409f800a01a46d082f90136353c13e820d013b597c0934007801e403400280691b420be404d8d4f04fa083497a8db51b660c5c3138da30ffa201c7f987d70f7610e400385a880db00140348da101360702034c069000a0c6c6da826f05ea0c6c6da83131b460c646d380bd041a026c6a7806d013a205cb2d409d80f2083404d8d4f00a6003c42088892cda1aac0dc8d9d0eee36c42f085c480db0c6c6da83131b46026c6a7820d091a36ac2258db31b52452c3e1881f2cb501a6002809b1a9e01b46d5829300d101b602f800f214d01a602f8db3000a083404d8d4f001e02fc24b8db50c66592a002cda5000a36ca00fc30b11fd00468688d9c800b003c00280111b42017c12384931b56188c00f8db48023001400786250c4e36d46d583110fb90016002809b1a9e004402e8d99028e23f2008c00500be01749cc800500be026c6a78da100ba36640a3836111e5001604d8d4f053204ac6da809b1a9e003c00280111b42190c183809d212602fc6d18169061e1ff46d388031fe620ec3dd806d036636648f481b506c6549c2334011800a026c6a7800b001e422c24184431b56124424a939f1b5a36c40348fcd1b3e027c099801080d3026c6a7807b061a003c6928261036e1eb40648634800b003c0348da1048e0c3490b8d9f000a027c41b40058136353c005800f1a4a00440028f0d026a056c1b2873f1b5e369c28b814d01e33f04135409f8136353c0179155092236b2034c12b1b6a026c6a7800f060e027484980bf1b4605a418787fd1b4e200c7f9883b0f7601a46d5848d0f4d01a604d8d4f00da01a401881b31b5211348f4409d860e026c6a7800f017a120c04e87a7106d027604d8d4f0016003c0088167109e3f7487f81328137003c02d809d1b6a026c06d809f1b4a0c4407886bb017d027e06d809b0c42114c6d5809d1b6a36cc02d800b001e125c22c80bf1b520c6c18b831d07d636846d18da708ba09fc3fe8daf100e579c3eb90451b31026e06d809f013a36d402d800f013606ac00f8da48357368404e8db500b6003c8218db304fe114c6d58627013a36d41f08d9d062e0c746d18da70ffa3e347a2409b88a636ac6d9809f1b42189c04d86d101e2369413f8aa681e302746da809b06220cea04fc09d1b6a016c007831b01b6410a04ecdb3013a188c87e409d9b66114c22c809d1b42027c6cf82791595027e2298dab091a36cc04d84591b520fac21b884f1fba02746d080db00b6003cb298da5013e368c14187fc813f424c18582d7095a0cda04ec09f1242114c6d5848d013611646d483eb086e1f5c06d805907c23674007921d1b460c0c07896870faa08346d2908b061a485c256826b013a089419b40f1813648746d18db322824b946d282e91b3e0a2c1628a80813f114c6d5848d013611646d483eb086e407c02c869f07c2367402d800b001e190c04f804103fa009c2fc863f25561cf46cc8fcd2bde3f3c0d48da51b46369c106966a813f1a7c22986431b5612346d9809b08b236a41f58437203e036c02c83e11b3a016c0078d9f2886027456795ef2b523694256820d0da60a2c482968705fa408204ecdb3013611643028d9f08a636ac2468da907d610dc424900301b6003c6d18a7f03f2422c18684ad066e0b0c128409b88a609cc0f08da50542367c14f8da1001e36cc02d81ab003e36d43129273100620ec04d809d01b2002c04f90930f9e368c1878da706ba200407883c6813f36ac13981e11b4a0a846cf829f1b42003c6d9805b0356007c6da862524e6201c3eb809f09221b8a0d5c1e11b4a0a7c6d0805b201636cc00781e11b4a06ac3e78483053e368413983e11b3a07946da8431094636ac6d88627035a57920f2cdb3001e07846d281ab0f9e120c14f8da100ae0a846cf827307c236743129273206e079481081ad20bd07966d98da10c4a1a7c03d89211b5a126432141ab83c2369414f8da104e636cc1f08d9d05ea0c44187830b1b6a369c6d1862503564a2c24690fc83c3114c0f2417583c205d20f2c0db041a09cc1f08d9d00b6002c0078dab0522095414b8db5092e02fc18d8317063a36846d18da700f207ec3fe81ab24ea200c24587f71b6207940bf92fb1032366a14bcdab04e636cc369829708b2197a14bc29d2ca6368212acdab052208341398db30b96095422c8da907d60a5c6da8323108e473214bc4591b520a4406d805b001e125c05f831b062e36846d187fd100e1f5c96d85452d210a4606d8db300b6003c31386231b4236d418d904284ab36ac1488d9901b609cc02d800f052e095403c807b1242368c6d68491017e56a418b8642852f036c139805b0016003c241848d017e36d418d83171b42368c22c87fd026a36a440385050fae4b6a12ac3e11b3a09546d381ab05f6016406d820d1b66016c007966d102e0c8c6da8497017e0c6caf28da084ab016406d820d1b660f846ce805b001e595c3f98db50c461b4c17e848d04aa205c42088890d5a06b43bb95f31b610a461488da706be0a5c14e8d9f08ba228c6d742979b4e0d7c08f836d13150a461f08d9d0352036c10682731b66) (ReplayFast.packedGroup 6 0x1e367849d0cf100161dc808d2aad000e34791488003001c6cc80432402010c1ad800d1b4200440038d990136353c0048d9d0282000400280c1015e002c00780031f9a367c017915700ca368c3dd87d9005247642ea400380860d6c0068da10022026c6a780011b4a0bf417b80031b6a368c6d58db31e6a04ec31c92771b59010e0038d990136353c0048d9d0282000400280c10016003c0348da505ee0bec6d18da71b66581c01487bb21a6366a006c0010016003c18282ff1b4e368c0068d9b00530e740be400d800e366400280110136353c0048d9d02820304059400380020bec6d382f71b460bf46da82f91b42029c05180071b32001406080b10136353c0058d250c763d1c1b39477028e1414b31967f0f750006002801101be000404d80051b3a00a46d580071b3202bc6a780031b4202a425d80e3008636d2001c0071b32026c6a7814100d236940068001005236ac00280c10006367c0fe91e11b6636d4142809e8007001c6cc809b1a9e05040348da5001a001406080af001e57fc3dd87c31012207c0298da3108a000c6d340538f86207c3dd884100d236940068001005236ac0028f351e8e18846da8db30da63d146d394df0eee1a9a006c00106b600346d080071b32001404d8d4f01be03846ce88d71b4900361ad80291b5602940038d99000a030404d8d4f00a6367c06f80e11b3a36940a08289013a404c09491d9103e080c6d980a11b6a552400680671b61028600280e11b4a037c6ce80291b561b4c2478f451b624ad46d34053800a0044029829b2cf2026c6a782530251027e00280c10645014e00280af005236ac6d9801103fa001c04d8d4f04d601a46d2863b1b6a1b4ca9391e9097a255a014c0071b32001404d848d0916037c6da800d1b61004604d894a80030014055809b1a9e002c6928011013e3684000827300520d9c149828d1b4a367c0fe8013028a36a2014c2730136353c7e78a928003001c6cc809b1a9e051c0038d99000204ac004c0df0009000e0fc82b08003004404f8da1000203746d280071b320014060809b1a9e014c7fd8029000600c401790011b52367c1ad81568003001c6cc8005018202bc04d8d4f001e01e403b80a1000200246d18d9b00ca0e743dd87d921d2048a04fc09b1a9e001c6cc81472c8e00440038d99000a049c04f81a92cf1027eb23809f0009049e0038d99000a030404d8d4f00f201dc0508da31b364a647f140dd800e366400280dd1b3a06a404fc0c10136353c0298fd2802300446d2806981c20012008c0690136353c008828904fa049c6cf81fd1b41004600280c10136353c02980071b32369c0da809f204240dc44487bb002236841b18164802301a40038d991b4e06d404d8d4f00a60014060809f11121eec0088da9029a00a40178d9f02af07f400280af0156026c6a7800b04e21884013953507e236b46d58ffd1b6505360038d991b4e06d404d8d4f00a60014060809f202d004604d8d4f0062004204fc0691b4e001c6cc809b1a9e01e400080091b46027c6cf81ff024e00443dd87d9028e078a093c005015e026c6a7827304fa09a46d04011800a030404d8d4f0016003c03280df0021027e6d3809b1a9e001c6cc81470136353c00480071b3206d400280c106be0272034c0691b4d02760918fe12bfd01a6034800900020d6c0038d99036a0014060809b1a9e02746d280dd1b3a050490c906a813b01a403b8d9b00120d6c0038d99036a001404d8d4f0016003c06f8d9d0282048c82b87e102fe20f40ba406986b6001c6cc81b5000a030404d8d4f00a6222481087f12012001c6cc81b5000a030404d8d4f00a6002c00780df01c236746d29039228e366cb389030802707f48eb4007800a038403480071b56147c04d8d4f1b4a027c6d081f70fea01a40038dab0a5236c428f8daf1b4a026c6a7800501be36740ab81ad0b9a079a003cda5013e368417c809b1a9e09f40348505000e1eec7f78ff32cbe093c0098438800f026c6a78da5013e368413e80690a0a0014060809d1b62146c003409d85f2026c6a7827d000a122c04e81ad2cf1027600280c10139027e6d28069000a030404d8d4f0016003c099873f0526027c3dd966302aa59e204fc1271b56026c6a78da5001e002c099829306ca369c17d80690a0a001406080531fde36cc04f82171b5e21446d8848b036e4b8a04fc00f001604cc034873f0a0a026c6a7862104c2027c121967c824f026c6a78069000a349428f85271b5e38ec126409f89163fbc21d406d8a86152460840698016003c09a4007838636ba002c09f000e36ac030800500d2368417c809b1a9e0834029800f0926049c6d980bf062e368c03c814d204240cc036414d824e001c6d580610926003c05f831d1b4e06e40d88db12c9e366a095c1a91b39049e6da80071b5600140348da10136353c13e820d08a207dc6d9881b0645027e0038dab00c200140348da105f2026c6a7827d041a003c241809f024e07bc8f48da723ba368c0958db5089636a401880650f7636cc7f986250ff904ae0958db1000a01a46d082f9041a026c6a7827d013e049c0f78da7000e36ac03087fa825700140348da105f2083404d8d4f04fa027c09381ef1b4e001c6d58061001e123c2438db51b5a0c748064127800e42f204fc0071b56018404d8d4f000a01a46d0827d0016)))) (q (q (ReplayFast.packedGroup 6 0xeec1db85b50b6605e440b80d7103226e240dc4d3236d206607e8c3902c6378c08c84d3236e1aa422c811501d6356a06bc8170aae035c1db83bf0b6a05e42d9880b1c7e058c61c4817876e16cc5eb40d7876e16cc1df85b5102a202c2ab83bb03da035c5eb85b50b6607440bc8c391372058c07e96391ace378c3548c83028e382a40ac3bb102a16cc5aa48158aae0efc1dd87730ed617a42e181bf1d062d52405c557077e0eec3b585a68b872b540f685e88b4f467c3fc456d89a6170c8db448790c248da239c33f02c60e642b495110782165490f41d987825722041c7f90eaa2d9c1d38083186e307458a8f69124626dc2ba8163098e1f1c3f5917710be21a40e981d910e620b43f788250ada15a4ac486050792121c1e284732509020e3fc875516ce0e9c38c8387135a23d44d4899f0aea058c263810309ce45dc42f88691e7e21cc41687ef104a15b42b4856f2b123ef430283c90b4e0f142398033018a020a404c3bf0ee61dac56a930f0bd1201e2be858514cd1f8e3b687e2900b3b444698ee890073cfc8fc48018e161c345a247ff8e161c3454447fd97b215245ee47fb9a16152c65f47f9942a24ec1c38a388fef1fd433f87d68feb2aa45a8838313691fc608189a88fcf1f9c512810112711f9e08180fd13411f8e71d837281a70efc1dd876d01a6580a3f0c4570fbf112c8a947dd8ed61d2a3ebcb4d13620e0c55247d5a986312228ec51d18951f4e36091e48fa313242d1850e8f9f1c7c38c8baa8f9b533c3958bc28f97323467f44118bee104221ec6850879004606f8010886b0ec421a47c78aea36e21bbc37728f51f16391939a8f8715d48bc47bf8e2658623d6c67f1c9518ce3198fc28c0b160c30241a186ca06823d3c79915b905a639d81688f430b747d8477b858658fa004c0e100111bee2c694b28dc717dc73e447b892211ea35dc68b2b351abe2a991928d5b1ddca7045d58e861752355c68d22311aa62698e6688ff035423f46a78e3653da34ac70b0df519c67dd950e8cc71a2ca8e46618e0e4c1a32fc0cd228d191e3918f9c8c6b1a14a3a46339e4649aa302c3b122d9177600b90d48bb71c5493145d58e324b3223ac57d08e916be2ba922a8b5b19cc33c84a125e116ae0258fb48b5306bcb02452d8e020dca295c57d08121524760451f8afa175a28dc31f0db502762f6809d0c964cf40db4519849240a2251c5a12ae5127e09f8e1489271014950448f8e361934343905087bb1a841ee448d8d021b52245c70b22ed122638592268907492c3a444798b124312233c739280e0f4c99844478af2058ca28443d8b024ea20abc70b02ad10ee07f87b88023125c00841f78e2607da21cc351023110de44788610c161d7c91a436986d23cd41cf44358206160c0c544318c16208c1e442d5876601fc2c2881505a90896190822488231b048a4867b0d223d3a207c73906de3b2c1b943eb8972158a1f4cc990a9a277a1f0c6790ce60c5c36743dda4821b521e6c58d09f501e603c903e879714d407594e887930cfc1d4834e878f15fc9ff438f9ec6214497e40f186e20dcc18c80f086d30c6413843378d1e45a2193c68d0c3d0c8e2708f5086271c342bd854b02020c4c386857b02022082189c6f922ed027629e809c84a318dc87b424f84a2093a183c51b2a790c1628d95f8860703f40808a2a85ff282c92b812f23d50bf67dd88e7105e21d4a58839885e328341d58a2285db1c2c8d042e99bee37cc6ee8d591bce4a346f742d98032008408b42cb8632444a164c0af272d0ad60d490348567043408392b685631d64ad940cb81961efc95942a7a1c61e420d0c1c906320f720b0c0cd072e202a023c04b008e068203dc07b02c10a7e45f86f10c110a5e077934a852316c42498530851743d4a5d4289875a460c7de428581da05da13fc7a1235909f635982798e6e1e643c7426f8b36471a12ac6890d0a2c82129cc8d1a1d09461418d70849f35c414082771ae9093601282c1062e4aba123c54920a1090e01080170481089632c86830d42494497342178d220ae41db82f0841b1a543d08f4883ef1e848dc41ef821a57420f3c68b1c8e395429b927683cb1e641958ef883c755949e89173084e50e20f0c6b7220d070e30f81c18ee20d620dbc409254106ce05e91e483570d4c8ca8235025e009a0d1c445268905d637786eb0b0645da0b4c5f9088e18fa0b3cf831f95055e2c1815682cb155c298415781fe45da0a6c14d01fe040450d414d94aa03f45b24145828a293407e8b5e828b03fc0808a1682574a8c095854d0a9e323a0a0cf2d203904ee2cb9212801b00346e38dc1058a370a095d2a319a24a8c2a58c968253165c66f4127998a1684672412399ce331c67e40dd81ba27c44e7853d13b9038e0e3908281bb0374a4d89c681bb15244e140c1818238540a38d6c818305540a18d6281671c041b840a9817209aa053cd271a524caa009c05f002502966b08d5481470ecc344807f0b0a293a050c41f1a21027e2649184813b1314204858109c9026e0e685c6811b1a4415c867880d329a42c1857f1959019ea1a9433195901963b4876721361202029c7570e1653b2021cc8d0ef500be37f836e80534a940a5815b1aa5004618e91f4801f262c4dc83c3133d00360068ee505923ada006c2cb058e3ac2005c7690345002618886df0671) (q (ReplayFast.packedGroup 6 0x3da40b18a3880f308e43b5874b098e137c7b48a3912462c5410d92372b12457c42f8869060221cc3f788250ad210d41e485990b3a07740fc807885eb19fc92442e983b60ba2172c7dd05c90ba62a587ea85cf1c2433f82b085cb0eec0198b5281a700cc1dd87dd01a62d4a0c0c82f10ea0e6437c88b681a7005401983bf0fba4f240c0873b07761dac3b883a705861c347b48c3718821d6419f816301a62c5460e84c704360e641e082df18b621dc43c8fa110c60f24275820b2332236c3038c4885bf16546c4879118ad086e418883310c61fb443c9237086a173462d4185898e058c3ac805322ee173414440d380661f741618f69030230dc0b1801518820efc9e4873b0ee2061462b821b05be1ac4629867f0d02312460680d31e5d0b7e7759149055e11848af8fa91f5d086e1618f690eb21c341d3916311aa0abc80d869f1dd5061601987dd05863da40c08c3702c600541df93c90e761dac3b8818483b3442c6064185830a0f04ac488330d821e348a4859508c245920c2c6c10f1d06063b583bb077e00cc51c938d143a28541bc893a82d7155451540fd898e1ee2073c487118d020e5c4868516fd00ce0198015077e05ac073874307761dcc1d380832796442ca0e918d084a0e1c11c87590e861c1c3fc9349135a0454b1e816301d61a148ca81d911a9020e16f80e7070e26a40c280e7002a0efc11c816b01fa1d0c1dd83b70586131c2a4818110be21cc416876b074e1fe40418472830b4d1c073403381ce0e1401995a1154100ce3b980e72c1e0e1400a83bf04720b7c0b5833f0eb203f41d382c3030a058c0194185877e1dc4515815f140e131c116818480670e1c019883110c606044d44033870e0e14300833f0732457c18089a9030221a43f78825031a0f24019821a85bf039c00a936085931084355416b876e42c407340d38bde034a073c16b077600543a180fd077e0edc3b582c903e24f2c59f8b4b16921cfc2a781db02c63ef407387ef11163efc8ce859516aa1e441ed81790aa638fa164c3bb12f10a9e3b9918c8303152491b416b87760efc50a40fd802a0efc1dd816b03020a9c07e8a14854f054c4c0854912f503f607e814f077605ac4bc42758d82452207ec181077605ac07380fc83a7009c2ff922c830b187c8cc8619080a28d42f5871b0d2905ae1df931502d606063b980f9231905ae1df8161860626a207ec3b7077e0eec5118b3f01fa267a0afca310a9228aa0a2c7370b661e448be81bf054d04f62da8a0e81f71c0c09780f6806b15e44d640158eda0eec1df80350ab2005491e86a9022a54549e54015a47a1aa41df83bb1906005429d87df103500d600a853b006a1dcc3b585e9077e0eec2e181bd037e15648ca93ca81cb1b148a44035802a0efc1dd83b70ed60b0c2ca85b3006a26b4609854d01af1d2c61b4035806a2d144d48559070e307201ad5770a761dac2d3876b074e035c01a899f0a9a1d2c7b44035898e15d438581630ad221dc43d8fa110c61fbc41a855901ca1c642a682fd00a625e41e2833f020618148af834f115213ac01a83850c05039658a89b702b23ef206bc9b90a9a156462b40cd940e197451b40c38a6e54c429a40b381660c64296405580aa288a03dd1d521c901de10e822b004d015602a8a3a80b31cfc7ed919480ab0f0c50e4037818648ca00ac3bf0776155c00a881b0ed6112c91e86a9022a03ac2aa954d2c1100564058557077e0eec1db82c3023200542da85b102f2015402e8529006e378c6fe807700b217845668de72b460b7c17382e508fe069c6ff8df11bda37cc6fd848507de0bdc0fc803b019a057c4074037876e0efc0bc83bb01ca035c0b18e63006e074409e403780b20edc1dd83bf01ca035c0b1817902322b34ad182df05ce0b9406a80bf05ea38fc7348e531c9e3914066803703f205140e980fb00f505163f8897881af05144e2810312fd01561db83bf002a16d40bc83bb0232035c3bb880b0aae1dc402a8fcb07c63fdc0f6831d159a568c33b4055802a16d42d880d70eee202c2ab8054827b039407380fd0fe1039e5a489790fd62d12072c56d0fce25da02ac3b7077e05e41dd81190ee23d7456695a305be0b9c172847f01aa039405f8055063619da02ac16100aa38fc7058e591c9e39147298e49027a09d4897405580ee06040738e131d263a7c7398e891d3239ec02a83ed006e0d8c13a87b082c3379c6f18df71bda37c46f98def04ea0582072c11900b6017c47782e8802b0eec1df811901ae202c2ab8505076e1dcc3b582c3101217a42e182c9017606f40df8565102a01dc0728e252442015407485a92b460b7c173847f1f0a3c3c7738eb91e0607e400a40e5876e155c06b88090ed61dcc1df85e90592170c05d81bd037e0b0c1dd880b0aca20547b7853102321ddc3b8800f06b61cfc1ba863b01ca38040c28dd12b4619ca072c505077e1de47028e33030a03949478dd50fb6568c16f87e51e523bcc1cb816a902b14c43bb8e6b1cb21de40078e6f0e7e0dd431dc63b09721b3a2b2c7730ed617a42e181bd02321594705813f1bc515963b9876b0bd2170c0de8531023215940b18b49233e020a2b2c56d0aca2f2a2b6c0fd01fe2d022b2ce010aca37fc257853681af155c1df83b70ee61dac06b85e90b8607440de81bf1d0626e42b6963881af20544058557077e) (ReplayFast.packedGroup 6 0x42128c05b04a106ae02d81aa852f016c14b490980b64ada483c05b297d0ace02d82b285ff016c17f428b80b60a2a0f0c05b03c1001602d8004920b016c8eb490380b646aa47fc05b22e523f602d931a819f016c06746bd80b61af20f1c05b03c523de02d8ce891e7016ca9a48ef80b63292472c05b28d1238602d9512896b016c25a48d780b653ea252c05b0949234e02d94aa9173016c95c442780b6109a454c05b24b9229e02d91ee83d7016c0f548a380b643aa450c05b1ead02fe02d80be913f016c7a1402780b6009a445c05b1e6d1fc638a87f091130f4c891487f8e5a507a43ec5fd28b921ee1e9940710ef54f41b848698e2a0ef48d648538cae1d8c204884f0dda1bbc91f92e090a3160420480610dda1bbc91f92a0909f10f4982484d841603e41ab484b8bee557a424c68f1da5211e0b187c7230e57ea422c3bb06a521061058356907f1dac1a946e384c21b8a41bc315040e20dc837482ba22e20ac35d483d86821c7c454483b80b61a2c359879905ca2a443398f730dfe1e9a41cc02128f1104674d86e30a6e104241bc7012a62126c88e48338bee1b0433d42758e6a1b04a12827490631c1431bc05b0c6d20be02d94d681c7038c339482b8bfa474a414c085090d0b9634582e4904f048469c48238bee1b0433a876724d120860dd819103d90f3620c83cc903f016c086951a903b03ac09a4819aa4204d240bc1471b25204e6b281551c2d0fb61f68e191c35203e0a381431add202e37586f30f71201e262848a8f13153407f81d88a57131c0ab4509898a14421bdc1111c990b4604a8198816f08c496f40b58eae55c2055c3bf011e1a7417940618d0a14aa02fc583100d017634285ed2b05016e03082d100ba02d4055805f00b6491c05b42d185a2566448442d1902e4a1a030c05d016a02ac02f805b12060cec6bb405d80ba247c02f80610c86016c168880f12050b4602e891f00be0184321805b0dbe35da05bc05f00b60aa4127890280bb0dec31080b70e86017c02d880b121a560402e94ff0c9a0aa4155891d04160c7c19784b1046256143de89071222242448a8405075e160416888131f42218c9bc810111ed0b4648384b112221a24168405d816e0174481838911ed0176405890d016e017c02d82ab065e241c40b805f00b60aa4105805d06da0f04ac0852d00c24a042ed82310e72246448e89290d0e471444688931e7e23347dd925b0a12141c71642d185a20abcacf437b816e017c02e805b0f120f041b6890d06fe240c15488190c9a0dea40cc05f00ba20561af835d1c411e26405890d102a2064ac0805d00be14b41b6869f016e4a042ed8789123224a4a7e88cb076a1a2c2a1853f123607dc48a4819816e205eac788f6902b188405b874300be016ca7f880f8dbe0aaa1bdc91d04620dec484480b816e0e0447b43c987923b4205bc9250f3a22f405b874c90131d9c33948078a7e3572304c5ed0c9618223f8c3b504191fb63849328862f19cc33c83172c011fae34c84290b1a4a423f3c4230abe3e943b3876923611f9637f87010abe3e5a3efc58301fe584a3eec5f503fa18623edc3db2c610076011801d239243ac1a94105802a041221acb69086a2dc23e7c9d5183d126e24d95308ef31964555429d80820a74039476da2a604aa3a5c5a3186d1be6384870b19691b3638e87ce8b5316a452a46958e86195c2cc463b8aba161c281450d9e6e1402095d4551d09037609580dc8a17142c28685091e11142e785850b1e2118ae0bc80f68c0f132460945b18b6217020c2c3ad030918163cd86cc8c0715e460945c987fe43d22d8c5c90f361e3a2d4ca3f0b0a31822d3c53f0a922afa2ceca8f152a0f0c5564599988e314c32d8aa88adb3aa474e862b1cfd159627a8f70856f1e6c96a80110bd106d63ab8577233506c64da838716a106be3aa875917f906a679d8d0b19ba14f465f41498d2217fc15b8674824b05244a08124834f069c0d781a9036a38e20d3c565034e06c470745659c12381a2accf350ce915560a3813f1aad14be6ed81511abd121e1db82b92199121629f94f288ff201c523857f18ed11ce3b586e501c2416221acb770b462daa218d3d71a090fbe389911087db0d8475643c986c238a21c2c05b007e3b221b1d37d0b061604524433f96622cdc59d95b71669040e0a6894702062612181cfa319b90c066908d230c96346a17eccc10a96343a17bc70506aa03bc8eb42e58f3256720fcc4d509ae52ac8ae41d98b0210249ba81b682d705ac63f8689166105ae34386851615035e343868515dd034e44085ce80f30adc2ff820880671c842cd8f7a802b00cc00a876b00f21d2c620407980f21dac01980d680f300cc3ee8079183a1dccb0780330fba312403c8c1d01a61a140ec40d38fba00cc0fc8c5300f23074269876b0ee60efc069816b05863da40b18c4f124a1d5c00a823905ca1c343b883a7231a154ca0e80f905ee193c555832f0dca12f4225869f05fa315c80d88d485fb1cdc0f2912b0b7a14ba17bc0d30066313c2f682c31ed20b94218820b042a2aac197821b88b20ab20fcc03300f21f7460e80d3189e1dcc1df8757002a08e4172870d074e07e4624864b2c1a466a0fcc773006601e43ee960f183905ae0b58a3880f31dac03c853b233e152c01989b680f30b940198015077e0eec16180790fba))) (q (ReplayFast.packedGroup 6 0x4874a8c8674928b54f44c24935959624d432a894488e71a4c2398c5e9563109c47f8616955f2ac43ef857b0afa19545574ab195722ac42c0865518e9324e0978c5e992304bc0784c8f84d654649f8494f828219546478ab90a9e253a647c549296d00be2fa826b005d2ae665486551571260e0c5869324b2510420b952911de1cf43a1818b09621a4c92c94412a52105c4508e91191e504402489830ac603740f885ef0e7a1c44a1d950501e603d49688acd1275323e227829d24fd01b603694b885df4dfc1774acb8712281a239c6ff11fe03acabc835508e600bc7e58aca88e754642394c5f8dfe12da3eec8a10be6239225bc37306e21f74a9544a9896e12a405f49838bde1cf4388943b2a2a004c4c18372980f1ce41ed85b90f2129164d98387169d26f64a189bd00fe25ba511ca231926151c4e54a238a9a14fc4ec45138b0229120c5c5130972062a440c29d08bd1fa657b83ab179d1f7e2bd857d18bd196e57c83ab17a1062e0c581e70a2514362a7854313b1079e39c8b690f4d062e2868c3b0a1a312c44087df03ce1c6c286865b144626c42a781f1146615fc0ed8c07184a16847df91bf2986220c1e095692af21fa496e8af701f205741d9818a980f28cc2a9910b180e4d245a695691f062bdc117807f013236f262dc32f24f522063ef81e70a1a196c4d88bcf18b630944408a23a69255d45a648818b42153c5198fbf1102288c6184c5b98b6163c8c681112985316e8858c070afa26c42a7870714660e1c5a6956915ee1a248ef47df8a1a30ec2868c4b0a1a316c64889b1182e30941c3857b0b4213145a687df14660ef4a2688850b9d1f7e3ef8fad1f7d316e2868c3b18b614346258c1726922d341da94c098b71434b20850d1876143462587550e7e196c38389b1179e305c1c3857b169a1c54ab48af70756316c8e4913101f2043410f88a3052e30c42cd84c70f8645dc230867d0bfa0c5a62dcbcf182e26c451982e91861079e28681e7188914360f3864d18a219340f3850d1879238620a88e08a1b1d5462d864d0cb6079c38389b30a9e323c60c850d184e16841c38b4f2ad255d457c8a350d0e076c1d995d28a1b079c32689b30a9e196c2a9910b18120e1c5a78f832ad255d41178af903e228d404c81db0a19323e0f3864d1366316c1c38b4f076a514c6194c77a67a183262dc64d03ce30f432681e718b631dc6284c838d0e52f263fc6852b2131de3aa864d0cb6079c38389b317a2153c63b8c270b420e1c5a795692aea2be451a82f10d0e0f1a63bc9b30a9e1c1c8858c090d0a15f41c38b4f2aea477c51a4c5b8c9a079c0a08c510eaa193432d81e70e0e26cc5e88c190af6316c51a8387169e55a48e48af901f21a1c1d59177098e30ca62dc64d03ce0ba4619465b83ce196c622865515490bc617883ad07662b9a5fbc0250036090232dc64d0cb62a9a5eed53d06d92f662c28c5c886310c46714bab89fa115c2804207840e19da5bbc88b0e092dc609881ce886b3bbc1c38434956315ec2c08ab096d71c0cafe4b6987b60f6434a4b65968214025afca1716831dcc1aa4695895a1a5258bd57b11cd2ade55b854315712b764ea8f2495ab0f6405f41e78e7a144c25881e6959f090c26e4acb805e0dcc0e487f31fd229fc549c7712a892a4640f942895130f3c1e880be914f006c4534a8186ea54f496e4a7f826a03ac1aa4a178226285a239c77108e529a640f91c894c7399427e4a5d8ede1da437249838e06149c9f243e987d214fc2a389d08d2b12f405f45998b32334c2a789de8b33150ca5a45138a26260c32b864d1899144e4c186570e86166450789830c9a195c62685130d29293e85589808a27144c130873d1306195c5a88715149b0dbc1b981c90bee20620bdc0ed02f5144ea738982823f10bc08f8512947f1a1c9b549418eb2250234ac695130528de51b8ccf0a8e27ba51bc54f0a86276a518c26113420aa2512c5b3056d288e2d1871d1e7e21ac79286230fa1286e899845e85ab1a2416a4a178216009a0abc4c502ad21c62d184c906de0dcc1e0811f10e10ade3cd82b6941f17dc4bd49c58a4e1c124e1c12f11a5268622182610e7a01c41b7837307b24492221c4430d964d124c2c0eb1599260e623865d154a311c32894c30e2a311439e85f704c225ec4c0d5232a5925ee130943e92ef10ac2c18a6292af0a5c9e649558ede13ea4a5c4d9120d251e0768116903711ac032443b8a9a10ea0c0c3ad078655842cd81630302239a2a8c551103525061d593b89273166c6ec482d82c615e441648d18f463d4a43fc7670ce920b646a882d11a120ae36186c5017d1266361926d09324522183d36f07a63edc43f830725b9029e03f80a68f2713cc8d4427d8f321acc345882b0f4d038e359868b04fa1e9c3c986ff01c60e8241bc90506ad20ae41b882a9263134c48342b7856e1e32494c73512121c12492d42310a924861dd850106b2135c26a82350446009a48fc329065a02fa48ec7350d821e5248dc1bd027116ee2dd80be923354dc0be85b925a924566ca81471c6118161ec8604833b54f40ce491184b2009a487c177050a090cae8450d80fe36f202dc05b0a19243602d92f28edb016c3b642b780b60ada095c05b0255074e02d81d28b57016c2d541f980b607e217bc05b05ed01de02d80768b5b016c2d6401180b6) (q (ReplayFast.packedGroup 6 0x1934b204b698c9a3afa5b0cc190a9a26ca528cbd914a12d6e9e78a5296af52845db47db8fb628ca58cc05f16321934a514b1980be2c1e1778b8a8387070c5034af9946a0ecc57c4ab987562f3255bc73b088a154c26983cb23192ac65ab8b610b022d6a557d131152b087c5344a91970e15f42bd8b9294b307340e4853094972a4452c858114952a462c1858518c92a3650f8381150324ec2c189a8943f28742c18b808317062c5cd857f143d290e2c185811485291e1c08a1c92ef0d4c1aa82432c5110ae2158977194d288638e871f174d000603f800085df0e044d942eb85de0baa34ec69d07dd256e57d83af16a124c638989308fc333cc2cb8cd68fb70ecc57b44e58e321df2000c0ff00010b6e57d83ab17a508ce2c18581148d088637984e483870ecc53d418b8b06288204cc3811765017e0c5805f0132079c21182db03862abc11082330fc21f6a16dc05f03ce0b6a4a8c1fd04d5026602f818b01321b8c0f392df04621f6a450c02324c11f6e4ad89508cab04b41b8461581c20ab2308c0b1067103860708338897f1e6c6038739045a588425f80be896f0c44155441b8836543217bd5232952197204cc4b705ee017c04c85c18f36301c302889e8b4f567c87d84178d8e11ba066c73907a60ed4a02921d1501026632a818b0e86017c30895292b9a105c30a87710ede17041ed943b0476089c3ed87390ac602640668441114203d454840cd910249fa04cc6110e86158c0c5952900be50ec74885ef096e169c39c871101323cf406681f1159a1b2ea828116882f12dca9486110b4e1d0c0c58e9128761f6cae69259044e08ec55880f5082e15942b188ef1519170602f86110fb612dc54a87390ece1e443c786cb2416170254ac18b2a52017ca1d95cd0476089c39c861f15612a3602481f1159a03323edd33703151ae61d48a948cab12dc17b461f81e60dc225bc05f03162da435c87390d2608b43cc8791096e072c34a461183161fcc32a818b151a1f6c30f8aaf0fba23943088c928c3f2de430f4aafa5be062a546c05f0e72062c38887430bde1114a8a927f04ca109ca2188e52a112a2e03782a895130504328892c8cab19543ed895b870e26cc32889b492ab481c15649358f36448c60383d9113d1f6e02f86bf8fb608b434a4655831617bc4bd93d4845b0f6435f957c8437108c10d41c38462070a02fc22d00bd186e44584fa843715748c5861b09aa135c32e405f8316195496f8231126a017c3288a89169d017e02f818b0caa2554118956906ae44c48b595cb2b7e1dc47af804d022e03acaad837302ce097419c821a92ab017c5a88935926a194432a818b12aa11cc60c4955926a194432a818b12aa0ebc2f88e8708e62be24aac9350ca2255432a8a890baa256c3aa875719f1256e0c586ab080a1a342f88e870ca210843a38a8d1516256c9d5858118e12a363418681160d2a2e58c868327563312544c18b0caa11ce346847293071604604497d8b02302a4adc4c50a7e256c91285eb2669256e38393ac92ab19543f9818a92a32d443288b4e8fbf1f7c63a8581195124d602f934c925b3c9c655854f13991fce39f87110d1a4b7c35587f327a2241232ec2330442009a308c61111c9195602f82db85b60bde32a865c85b7062c346818b2a52466411d822715621cf499b9199044e1c442f786170932541417b91e32af20b6a30fca8b0ca22a3230dc61b0c3e1c0c4aa48fd86aa1dcc02d465d8cba2aa20e1c61b038617cc2fa8a168fd754343f5802f8dfe1c0c38880f101d604d405c81c9005d19763288aa68cab197432a8c4c902f02bc05e84c08b4f3cec32e85a7156d1f86445943a80bf12e402f441d877a463a02fc05f045b062c0b6c4230d55017e0c58693083a017c993832f045a086a02fc05f0316107434981e3002e12c447e816d2a7a03ac09684bd234654020b6c41d03161a4c9e881e30046017c53488fd03161a4c20e81e300461d0c258805f0b7e24d42b187e101ba005c139835b086a116440b8ef502da1a5240bce2f2346116440b892c91fb062c20e86198d26078c011801727a21cfc30c47f38e2217c4a8a45c5839a171230cc7110be223f202fc41d031656843a3818b0d2610740f180170e8612c404c81f104e60d6c30c856300be3d7c11883571f0656fc07580ed06e23ee422c80a51dde24b202fc619126a062c349841d03c612c402f42ed8fe62a4a02fc7430ac6005c04c81f10046017c4a287f880bf4e1408c87430ac607c451e95110ff258f43aa8acd02ba1f842028951168a017c3448ad880bf1c1c45f886305da017c07f897c92a30e1c91d47e18d26185c9fc92610dfe52b230cc18b083a1a4c0f1812f12a23d7c11887e10c3125460c58693083a078c097811909b603dc4a8817300b21a524a8d19500b23fe24a7cbff0d122bc2496cdd11b2638bc4968e6a926b062c349841d08e71cf42f782612c2e49fa20ec18b0d26260c49a95850bea108c20e9529142e4fe411d82370d5e11ca49ad52903164b7c355841711de1d0c0c589832a524b7c2f888e50ac6089c3558427046e08ec4a784b103e202644a88945126925460f8895092a7374473581831d4125460c58693130617c4a9492df044e26141b6874311ca158c11b86ab09622abc25684bd08b22a2405283331086567c6bb869f12b6254c9ad8950930b) (ReplayFast.packedGroup 6 0x49c68449db824603044ed8a03139a46ec4f74c699936232c463880f111e183c4fc4bf994ee32fc67d8bf914020ba46854bef8d061a1c68b496188820ff4a8547cb88d61302129cc8d04a61f2c2cb8ce0901b3b747788e311cda203478946e988da13022b3c6710f4a239c38486e910ea159c678495f8a8e153c634493796722ca45898bf1164506064af893712c225b44b5818112e927d6341868713e929b6341868714da34045f78cb305d233ba71dd1330a6938e6898822314d1065eabc819710d138ce2cd80c097e3166c3e14bb594de33c45f88cab17690496860835481d303a40924e2d82fa39da710d58d032621a270ecac5152e2af4504895905d22b1a70dc5f72632252c0134d95a3c60f823dfc5f70f7d24566ca8155122a4be47514e19857e4ba2017c5ef005d38468dd89dc9c1b3a8c0a18e309b0756f42374b25964a2cea313c9dd13ce168c5024625901e189c3124d7b8b1a1202312c6251af6188c6c14627901e05540a38e110c4e3832705c82b04be452423680be85f30be487c4e09a5763802703c0070ce9381670085df000e17f47c04e018c6e19d26c8c04d0d9518963128d909bff012c7bc87050b5617cc12040c5818a3f9a6becd7d04f60a046c34d7d9afa0a4c762481390260d841ae8e2490273874766480f901e204a6feca2120a137ee1d68bd89be7008c00d81169be3443c1ac40379b2a00dc6e941858e160612686d5052c85333e026804f06b104a666e8cfb0b46348a091c1290245331e2fc85fb19a12e8664b812117412986aeb95f925a90f9e5028d0f03b629e20e6c5830aea2982091cccf1a1a168c0914129998e04a4091409b839a026c05e83e683eb0d4c1aa804b03e93286222873b0a6a0d4c1aa84db2c51211e1d6884683b3192c2f681d892fb25f46504def9802151c4d34a2f935a151c6104a29945e300c2bc8a288c07180c5154ded8e361c74613417582ea41426f3cc05081230526f1c71d0a864142673cce70a9e153460a46b98d722a1a6e0cdc116790c8e383832320a12ec65d890509193231c464888f053d125624a85309747160c5d14ddda46e30c2517c5850aee28ba6ecd32116a131668288c590e0e2294123858118092e8e2ba8a2e8c0f51cc3034b9f841602aa55ccab915e92e6e37a87b882c34c540b04933821e042447f451ba76a24cc1098ad88157146c0554b9997362e7c5d180331731053607f858310162b42081c103029a2732577caef07562f126eac45d18dd16f62c5890a8b7716f42dd4dc7846239426e1c30d04e110763498f5e85a304e48e595db015a06f4168437b8e2a10720fcc1f906f5301e523893a944b4c0c61d47af8e1a1eba511c73714490c1e3cb830690a31524428401d877a00723e6c71d0f991f4639187d08c1319fc304456587ea15923d8c79b180d106e2f9841a8df31c1c37c46fb89aa1bea1a5c70d06951b9e2bd9170888f1d64223429f8e120a7a144c759051106ae1dd81aa80af015c3d841758dce05d2137c57304dd091e2bd824685171c5414540cb8526032a049c69101251ece51187b2871b09dc1c648ef91de44c26e0c3af15c136f650e81db170d36e657883ab178d36d61c08b889b5b36b42a38db09b6736bc1c08db192760ecc4b14daf943a0ecc5704dad95e60ecc5164b7b96f60eb450e4daba4462f226d4caf1076628aa6d3ca2907662bba6d2c9af0af626a26d1c45708050ca619482a49b4342646cfc04d08592dde39a8b769b3b135c26a88d306ad366e28e86872c7536666a9918a920f1c54269923d0d52042c4834d93aa0e307a5bbc90916ed35d62fc945c9adf1cf413083730e2a04bca5288d29adb0ef41ac4a33946615e46184d65942e234c1ac4d63905e0ed41f14d619cda380c751802d1b292eb69dd857b175935763cd814499cf339c4d44b9d87ae0f5405f46efa0a21bbc38f8b9c8c0f181c6084d5ba85a41425cec35306aa082c07c95c709162e726acc69f246135561a9810b11a5354e2128415142e353e44595fc9a7315c427d850309aa285a694ca87075e29ea693c3a917a134969fa8b4e84b7096c185c2a505520824185807106713446a408b4c94ab29541d98b1299fb4d4c5a84ccba716332a674c6510cae3112673c54928b531ae68c864d1a3d104e2098aae89d313b42748581098a31aa64ac4570bd12ade2698553156e1cec222877307960d525ecc4c90b46111a529ca53070227ee4fd89f494d70e045c64a6594ca19445354bb3a5ee1c12242c485192a15344ed4b5b97b215242a7898e94cb29c43268a6c94a7017c5d9864d177116a62d4857b0b0629922d4cca90afe294a289cb5b279e144a119c2330b5132ae1d6882c94cf299c52a857f1955299e2bd858314cd33965a783b11469337e22e82aa84f312b425e84d304f1334e2a9919099a3285c1aa4ccd87be07c40e7444b8c864bfc320844b29c53316212804b0a0531c61978c70994b4d5c2184c99a5ba4ba40b782bd017d324e229829d0c8531d6074909e98e31a5c9b842798aa609e435ec7370d790cc6198807118df58d415546bd817e44942de853284f31e6474186bd04f131966378c5d0aee3272528d47d1875290e5218a5097631bbc38f871b286e2ec45ca4c5f881230625d8d3b31761288638d8a2097b3264c2a68b9a824f049c2cd8ccc9727109c3de4b798282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b20e7c35300620ad410f822f20f625841aa829d00e2159c44581ce8acf0d4c01882b5043e08bc83d896106aa042c6b284d322162adc11483df01f20a843da907b0462087c1058415087e13ec69c83cb14ba046c37f871729ea11843378567001e06040cd8b1d9dd23bdc1638dce8acf55dc17881f1163a159c594c51d16d2332258ec3df164658ec28e8ebf0d0e26f62f68e46901b204c75e880c92c30d5438a8a1711161054690896108bd0ad622e82b48b5b18dc358950a856b00c425882b52af213dc27c8353045e087c4458a171a2a157c2a9853b006208c411487152112258437082ab06d2331c201940f0b59237e4dc823911bd04ee5128ca519ae33cc09d8d048b5b08e42d68db11dde269438480d713721d5483b89ae934b07c451289bd1b7d16b60f880c104a60e045944495994a335c6798bb727fa341215ac35508ba0ad2248d5db02f616fc6668490856b13dc1a9810b006208bc11487150dc20aac7a791ad0d161b74700403186a608bc10f82b5006201c41aa810b092a285c44583cd02b6381224ac353045e087c4458353056a00c414e835500e208bc10f874f092a073e08581370e9e0f7c0f88a17082a13ec2df876f0ed23d940bd81cf0216124431b85ac892b0f7c1a982b500620d54085821f1aca01c421f811b092a1302018c2b506a608bc1188229043e09cc1aa810b0062285c44583cd1c0a02b40adc0bb098100c608581f107be0bc450b888b079a10548448b051a7205ecabb89a5026e16fc052800f03023bbc0ad93b91e0a396c74a8d8d1c4e239caee80c90062230c84249a5882a13ec3b783cd156e205c1608b1c856b117415a44918e2a285c2fe8bbf2a150ad61aa84f709f213cc085855f0f46154c1a9821f0e2a0ad450b90db12c217f42018491098202b470242b58aa60d5427b84f30216157c3d1853b06a608bc11882290e2a09cc86d82f107be576c0f89089160a20c438b920d02f62694725815b1dde1c2472d8e951b1a389c6e682b52bb926963d181f1001e33244d28b2b018134b60c1893a8f9b27c44ee8a050f9a128a4d2d0db13492f66abc8947235d275e2ee8132934b55dc6648a291ab526762c28f7e928726644cb89952b6e26722d6c17b0a6e073c2d6415baaee26f44eb8943134a27e44f18d2d17b1051e0ad8e25028e362a0adc14b02b6357a729d1f3055539466c581551d25393e59184311c4e050c74a4e4b9c9605540a18d5e9c97383c0a38d689c93254c49d4e478e124d9267bd2291275206e4fb94a11329159e0f88b1902d633dc6c4856687df106440d83ee9c8b26b42cd89ae8cc71a2c3318672927f204c4c542b58056060c49f82b49c67003c64e4e31817202b419c4e0582ee46ba68ad53921be0e82523ca471471327e1ef81f1001e3a5caee89b5144a56dc4d94c9d8b7e3bbc7884be9867248ba594d52517212c9e0918e1f17192c8e71481431d2d24fe49c893e8c6b279c4e789f70c6a2702590d3b709152bae4ee89f1139e27dc4fe89c1013a2802574c7370d8e527a508c7570eb22fa2377c6ef2b8e1d5c4058c9c85d31a0c33f896f15d22c445908b2705d22842536ca6d13e9284e4b88a1315d62c4c59482e916452f9e3ab875917cd31ae38a887d19a1010e3568042836b10240da4bfd98d6194432b8d14978333fc6458c9f14f12cae0918b2b0cae335c82d8cf2886310c40914bbf9056190a595c1230cae329258ec5fd1a46205c7034a4ba3e63812521c2c11c0d211e67f8bc3108e3302181c7b3165d04a609483028a27533c3d24303997e2efc1818a768467290c11985132b6e292a423ca79108e2ff2571c8d51e7e0e043be8bc0943f0e0450f472b963a2cac5718b3b0e56128a68dccff1916346c31a8cc087bb1c841ee4d2388d6447a4f7c5bf101e3bbc6eb8d971d4a440c73849ed93e227bc4f9933313d9345e68b8d0a9a43154c20a843f08bd347e2fe867a99c732948df4ca79a0a329c6718ca50f85347644791ec9a2f32b463c8d0303b2341a678cb2f19e247b44fb4cf1965e47b46788d03247232d2680c45b05551f2e38084410c7a100c03887ca9103110484c88810c8918f6155863d08bd33ee038882b192533de6558b3a99db165c0604c9f8eae028a5cdc9fd1976152c6834b9985fa28123fdc7fb140114ae5f78b9914de33fc53c8a0519821d5c2954b9997de1be452a44898eae1222537c6f90eaa2ce498895b711ce340ca5e8a6e967329cc4fe8cbb19ee14ae1d9852a94ab29dc68e8cfb1a46342c1d98721127102665208bbd1936231c462888f10c23cfc04c8a55165a327c65b4b2d8cfe2e6a52acbbd26662e64341867f1659026664d88c7111e2ef404c8c7d1a321a1c59c409990c229043aa88cb11c61a7c2ca85390dfe19cc230893714aa41449dc809913e92e6e8f6860b173632f2655ca7907ce322c1d980a69953102465f4c9fa46e33ca63ecd1f238a34625ccd33314be1ee491b86f50c1633b252fcb991952558464f4a558766295491b8a5e97eb24b450049d993fe27648dd89ca965f33dc91b8cba961333dc4fe8e331a0d2c1658486830d0219fc5824b0996122cbc3448c7c96131a143438b08977755dc325865714e634845dd8cf719562fd25dacbb51a351f864f5864b13d910c62188cef0c964d5c3f04cef824e33e42cb8cda886332343258430991b) (ReplayFast.packedGroup 6 0xf0417c88c305fa41ec8d9879d0a761c5c8d685711dde16a446fc7a5137116a63438a2513d6338c4fc42fd846208a4abc83c10e2a08bc2d4820b1abe290417e48c38e121c2c4e444e9937e13a44e642fda89203e417c89f50e2a16a46d881f11dde0bf438b867d11be2894544467d83e257744e889f913be27cc5018d410a7a35fa17ec45d0ea10be617c897483030d541a9822f006204ec04c9449046208a410587150b52266c1ef800f02e6327c4a1818105fa003c1ef8b691b62229447381f10b7e3bbc74a88c32bb906064fa81808b531cbc2b6c5f70d950bf62158a670c9616a20b9c1f116f904ee0b9809906a608bc1188229043e082c018871505fa55e45ec8d1506d2251c74083a102761e748d684b10b250b3e4ea812709da17b463b413b87825124abc8df3017611247e880f903e238c4876867d0ea23d9437f87170ece0f842308a41059e24dc2b68a250fb604ec5448ea51d163a9c3698d188adb07c44f395dd15ca15b43258c5495cb336c2a28d0893cf279c46fc7090f4a237c2f68126926f38342188ea1028638ba167c1f1126e2894167813b0296385249bc9370d0e19fc5898541163519f622e8d5e859f289452081f10cfa0f84230813b194e3a2c70a8dbf19c60b3c5724a5f94be32f249bc67d0d0e19fc1f08461126d2a265d28ca51a7e1e924f3c8ad2b6e2be246fc7090eaa391c452843111ce1e94461872311bd0bf61aa8173013251241a9803105fa266e8d9879d0dfe24bc413ccc70d290bf6a2495db07be08c4114821f041607c417e8751014a3d9437f829d0ece290c05c80bd0b8e29045938e4f05e258ec28e8ebf104e1a1c2f6864b1c8d0bf61ef94492bb607c4105853b05fa25a62df8e4e85fb0bc4b1d851d0d0e290417e48df8e422e9a17ec0550a3a3afc41385ed1c8e192c5fd417381320d4c11780310e5e1c542fb8e0481330d4c11782310452087c01887150df205ccabc8bd91a2a045c7e889471d0203bc1d083c1013236c417e88df0a76037458785330e2e339c4fb8a0513e2259e343893913cd237e1e085671c8a26e217ec1f11c36158c06e8eef1c910be64b3896d237625a204cc17300620d4c1179579128e0e841e0809917b23a0468a8231043e07c438a82f906d20bf4052899b11bd27b61d98a3891bf07c407c8e0d11be2c645d048df83e224b405242fd88ba0bf2465cb1911950bf60f8880f04622c6462b8d8901810be670d86b10ac6324c052417386a608c4018822907be0bc40b982f9001e206c0fa88df0b2a0bf414e845d127e266e49680dc91bf1be42b38b0f0d0e339c034899b290a281217ec03106a608a4118822f05f207d440d817301320bf41aa8df311bd159e4db8b190acd237e34588df055631bc7a780bd063612c4237867691bf0cac34a42fd85fa33344a3835485fb0f7c0078b6905e2165452081810d0e4ee446f88e70ce2281217cc17306a608a417883df013208c401886f903e236640c5829d03ea2c8c17c8dbd01ba2de40348b9b05fa1c84295c453096214c40b5948a85f30f7c0f8803106a608a411881731b3211740c5c1f51c9505ce04c83530452087c72a82c11e9e47cc05c8cfb055502661a9822f046208a41058031031655e45ec8d1501f2045c05c80bb02e63a047e880ef07420f0417c8d5f0d9e14ac04c89ed17ea34845d78a891e392ebe0f889b90d4256dc5128ea893db07c44f68baf125a276440d8b191a79026629d856308aa116c29c86ff033636c404c452b8a561174496c4530a6111f62a681412c82153c49695b7195d0be60c58353045e00c4abc811717b205cc1d083c1045238c47e880bb015a03e468a87a30462087c0f8871504e6188470d85f70ac60374365852b08fa0a745d782f9144a26d432b95dd139e38444f842f99c7e39ec70982f91d112ebe7518dd31a5a39b223ec4c10c7a11f486d452b81ba158c0f880a5053a38342958ba19742291c5d4c1db18812e8673d8e1306c22e845e18baf23762ea2295c1f129aa195c5128e7b1c260d845c4418b86a608c4105818b103614ac4fdcc9f13f627f469ec64b140127ee32b89fa8a5700c40c5800f07be34f42958ca1177d381636583549a7b00c40fa418b86a608a417883df046200c437c81f11a7a0a740c5845d03ea36645918b691b7a2c3c544879f97de01a45cd82fd0f3e1fea6dec8131b7a3a4a6ccccc91b2615346cc4dcd8cae294a6ccc2f100aa58ec28e8cc91652364c34385831b1703fc0ba418b86a60a7411482f107be08c4105803108ba07d465080dd1026062c5c68b8f1acb571c5c44d3d87be0d4c118822903e200c469e852b1abe275c4078b291c95357e05c8e3118dd34f60fa80a48a570d4c117821f0062158c38a8e1a813314ac4dc80991482198269dc80b196d026633e80988a5714ac19f4d21828227f2682c5ed13f933ce6db8a4696fb1c245128d3a904f07c43aa87592bba30b44138b7c99af30b40ab8c1e97f730a466b87550eb22fea66bc1571835331eaed817b0b7e33325dfc0dd19392ede32b94d496d307c43aa95dd1a792cae45288bf11ce218c9888b2e92c31114004936c8acf238c4dc4175901605d215ac0b9015a2fa2018c353043e08bc01881cf91163662018c353045e087c38a8031056a41ec4b082a106aa042c0e78d15142e222c20a84fb14ba381474084530a62)) (q (ReplayFast.packedGroup 6 0x36c2604413806209c420980250bbe08a43e5c45d0c8d177e0188271082611ea250cb052aee2c64250443d90c214746c9843d246e300a250cbbd1936414446387e91b7210f4577447b88da17f4011802508f6205c2608a43015a037c716441387e655d423685fd0e2a4db48988a190c860a6c2b187ca84e300c4557803104e20b4401283fd23c2104c3318229065e0a92209c271004a4784018841307fa0b4425084410bbe0f84155876708aa3d92209c2710e2a10fc220874122650b461fc8aae84e300c413882d108262a063e488b9955e17f4126c24d1a4518467128c9d07ef050c74942d184e200c42358aae84e300c413882d107ee46cc37f95692262087c33143f785a244a413880312aea1844667842d217200941fa83f706a608a445c849d08b63d943b3894a91731c5439788b88c2344c41aa821f045e041c31b86110e021d343b395691287250c322894b87c202f452149439e9e19e2434c0af01621b3a168d56900620b441388353043e2abc406c5fd0cc518462018aae85a30b4430884590a550c4618883388c2300c438a845f093a2a3431c9099155d14ae24b8b7c85a300c4557956905a112de6c781551d2d0b4601895750ac6136413882d1004a12dc1fb8662896f17f420142d184e200c416885fd2aea158ca7a845b093b127418d84b6893b1b3c3088c6e85a3006c01180310e2a55d44a5856284e355a40188aaf07e655d424e866b0e2a44c41aa823101f22864295827105a241ec7b58b9685a31d0400486b10f9509c600d82d10416009429d85630e5e09c440643c3878630b2138c6b704e2002466f480d893a0f7c36780af01720c6c0f985c7101a393c7778e1f128520366369577160a0f7c28e8d931d7e2c9c2f6864b03b22bbc723452b8e2a19ac0188aaf14321c5c1aa913104622a0439d8ba117461b740048aaf0036468c11895750df2009433783df04e631b435b827118de21a408d8193101a2c3c9e08b1d16f22e642958db915720eac2a5899e9747127436780b913ae41042984ba18e762e8435b80091ba92e8624e8b97902e1b3a540c3f315012df6260807108bd2cee16d87e90cae26da592c51d176e3322591c1f32a8d0f0e5c183c31791243686c890d073d2c6e3aa9444962333bc6464aed857a348a546c64300120aaa501ca0320a12a263ab8c3884ab48dcb09825518cd295e52b86850d0e2c02540c731208d29c6922874894b719fc3428c0a94af2c443448c5c944f01542c18d92839b0734651857914ad180e5d18602943f312c6239311188920b638488bf11221b4c5dd8c7b060225bc204860d0bda29c45f98cf5105a2ee24b7ccb9197d1b4e38488bf11223dfc72391c50dda1bdc64290510da63062394cebf165217b4abb8e468da7138420486d324923022369cc87190a1ca45cb4647855a370c154443b8dfe198a1d9c6f911aa3cfc45f88910e8e471461e854914bd04ee3aa87591a5e289c5ef807f15d904a6ae394e51bc1026603f8a78806300c404c88bd02763e0cabc8d152ad208bc4a38bd907420e8c74083c1055e12e47188129150236c44db88bd1f0608c4abc80f9045e087c10595691a2a1c542578b05087653ac37c83b30c8d10ee70d836908760aaa1d9c9b50dde571c1d989f88c8f25c4ae3896e825355a47c1822f2af2045c15781bf078202ec11889471be603e41c88a1f095e04a21d9c75513361b4c7a54129917a1be41058b05217211bc57283b3014a0a742298531025253ac2988c730df22a343ed8da71b5256dc2048f1b1e2e38ac72f8c751e310ece45e820b0df22b94582853b0aae04a4a678a890fb636bc61b8da71b52102494e885f1e7e21ac7bd8647164a0ecc52d4a898a76082c572875518e62a244cd8b2b053a11549c14ae597822cea546c75513364e0c5954a8998e603045928bc10eaa266c7a586d3101d287e7c181bf2ad208c410588bd151a029425784530a62287ca758a88951b2a34257853b1f0608c41059569151324b4533c8ad0fb6369c4298da894071d546f08d3a8277026445e9569027516a65db881a83033d641f0413b813212e404c80310276082c11881810b5227d64f58a8d139e160c4a449eb85e226dca7589e7936a571c40d45a9801e082c2ab81f51942062e0c582fd940227f471b89f68317250ca6a881b05de56dc4dc4181830202640188a8d095e0d8a0c0c13b046206042ee8031041616a417883df0316051c14e94eb07be204c4968b8e831700c404c813b0302082c11885a905fa1be4178853b031624b414e8455035e229447389bf13361a7c32189cd2622336453981571975273666e8cbf02ae29da4dfcce11982055c53c45dd8bba04da0c5c13b041608c40c08031013216a41ef85e70315266ea678dba925b0e046b294d485fb08c417e45a985e20154b1d851d19921a1ca7581ed0eb6160ca838cd683db571c5fd4181806204ec118820b07be02642ab81f5194206040a3807103da12bc11941ed8aae328437c82f105fa0f7c2ab81472aee2294473843b0b2a16d433881ed16460c065fe83008877155c49642fd895e2c120c0c6f905e20154b1d851d19923afc59486870e3647144498381151a23045c086f3087504ee0188df100de026415682a91c620c3444f409980621c541a98229046208bc04c9449027636c40c0957917b203e44a38e810742) (q (ReplayFast.packedGroup 6 0x14c42da85e11c5a1762092d539024a067a0bfccc91652364c007854d02fd08a6188951705490696a7593df0941066e434831117d20c6c15140818062020455781692af23e0c1179569034a4abc22081e90c86097c2c5819a834b02047c1822f006255a455781690e2a06941fd8630834b1b0c36281eb0b1612bc0cdc19b074205bc44f419ba9be529c04a9342832f1d24463956f103502060188081155d06461d58bd481031104018835502220644ab491312b9e17740b494cd01020a7432186c30d8a07ac22e822883272c140cb86571b6905fe3a4843d118d020601891312ad21c540408a8d1e9e17e4440845f0c7205fa040c1690bce02020bfc3f31a3d02060b494cd032200c41aa81110bf2573c37c9569226217741ef85cb02fe2a3412f8f4f0536348c5828193001e227c73a81a503362c746c78e971b9e00ac0404229a9d606561ef8229001e06544db422987be383411483f71c4908a6664851d0cae29aa0cdcb3b0b5231cc50286270a25065eabb82db12fa2b8a0cac5a91e25064e1ef880f164a392a0c8c0310e2a44c410f822f1c3505a6018871504522dcc7c19579155e087c07c8d150bfa06549578c6d02d21a2c339846107f22864a07871703220da40c987410f3a41ec71086e5032e14ec1e082a103363bbc0df957313be27447d389e8837f271c3e189e08337189458880c0832708a47c1821f00622dcc55795791a2a55a42fe8195255e05a43458673045e041c700846d03220da438a940f07e60fe407c823104160b4c298853b097a326404a88a907820cf40cf8a5d0542064c0cd89ff037e281432689f88337189462841938326066c0dfcc6d0c6a326c46388c5111e218479f81bf09ce48dc37a89bb036e278a0dfca571392471452f41938c4a203c58c8b0883230fe42004169806208a45579569032a4abc7c1822f0462087cabc8b7302d2064c23d83690322537c9f080950dd2347c45482cc832316fc95785fd1a2a0e840df8191014a24dc06e80711eca1ba4404447b80622abc0ca92af08f605a4018822916e6064cab48aaf032a4abc7c18231160a55e468a80f9074206442208f6b01ba190c14e80a51dde26dc4d489b5134e26c44d78853249d11ee9f094df0981104e0a18e34859b17f468f8673067a39da0c9c22900622abc2fe819516e605a42b18193155e4abc22e956908f506fe2df8eef1c3e26444c78999132e26344ca809d1325064e220932282d308a4abc80311a2a2abc0b4819327c2171421f8530832705a41148031155e55e468a83a102de10fc7ad853082d31c541148031155e55a42fe84d90e0a1c5c5b98195255e31b47c1821f02d20da41698231160a55e407c820b0a7614540c983c129be44dc2098461037e0c0468d8c9b118e223c63e8b2d16ad06fe16681bf06622c6468b8bf1186d0cc631e896f0cae3c820dfc8cb037d064e114871500622abc2fe851505a613643d1957907420e7c0c987750cd2368a169c4d927490b3e6ee8c16859b0b3416788e30f8630da167ce451b120e04a9242cd983630749998c18837f30dc60e8bf11a2d06560188229155e55a42fe95791a2a03e47c1823104162dcc34f81bf28920654358868b0f3a520c83d91b3234e38840cb87010e2e3ddc0c983c1074619bc16782cd08b61252167c53b18da0b34202845b059e03043c188e710c213b44d442cf98da329406b82ce859b11442014195806208a40ca886904e2125c64c4195837e512434f803104522abcab485fd2af2345407c8f83045e08c41058b730e2a1b0c3628fab0e5e11047b587670ed242643828a190c8a14ec261910d053a0abc1668481096601f40ca8c9907820cc43b1875f175a2c7caa1872505a61df479f881086630cc424ac5bf137230b461c8ced18850cc62df833109ce217c79f87810efa5494a0b94908663275406089a8859b13048d180df033e05741668c2d187245fc62142cd98da0cc4273885f10e621943db885b160a1d5424582cd092a3bbc4b688b712d512562df80c107eb215c57a42cd859a3bbc4d688b7135d0b3663685bf0182125409194170db2379c60282cd08ed0cc62df89a90f9e03020dfc665096208a4ab48f8300621994abc86b10d6e0cc40f0816f074619bc74086b519320f040df869f155e17f468a810701f208bc118820b16e61c54636809512ea1cac1f883f514b216b2395c6b70d3e17f436f8c6f08a653d420184c301ba31b4591825302d630743958d491ba23bf4166848a964731b44658c1f09ce219c4678b19193525d629d8563087e1364a7a8539080a116c38b8975183a13b442f8f3f0efa315a31ac80f0c6925d658c88cb101e31a440d868712e9199601882292af21c543d1866504e2537c38a87a3066e1b0c260466587420e7c0c986650ee909c6876831d26b108a60188aaf04e200c411484bd0036008c01292af0d163804ab48095058254fc05c8a5d164508a613892af0451100699184008453559c1148b2708a6357c40b88dd18dd2c9e22082288c7b32c465b86a11965177e22c847b902e0384637440187e655d4200864326da18fc8988563053a0a6c31e42298036008c0128271006217f411486731a3e1dbc34882c1015e02e404a8b22882755d42fe8d0129ea158a114c5fd04e200c42099323045201c43744229804a191c114847a88270fcc236841308be) (ReplayFast.packedGroup 6 0x3124a6389cc81c300c41d383b5077a0eec3b88f5f029602c4105877306a2080c0d380c907be03840c0825f29d604e40de83fa830300c43b58773076a0ef41dd87711ebe03240a580b106a2080c1d3820b034e03846af845f0b8610fc29485230c56234a0b7c6f90466229447386d3143d03862ab825f1abe04e2058c3570296032401887711ebe0ed41ef83bb077a0e9c07c80b10f6a01c42578b0501c20b6495e818108a608a41fb9153032604ec0ca8c4929d61be41b188bf10c603e47898f0302de13a43258c84832b53ac58c8f12832753ac20041818df22c143da80f907be14ec2ab8401027606941b189b702df03e44e68b2b137d03862ae91b70e0613542558180816300c40a583bd02de00c40a580c907760ed43b8855d0226042c8db84130e0602c41f082cd01c105a62ab90908297032401887711ebe0ed41ef83bb077a1dcc1d3871502d2080c0a587b500de12bc198820b043e386c0ca819307660f0ea7581e99bee04fc5238e252a7248820c9c031074e0ed41de83bb04161c543b8806f043e386c0ca829d01ca17dc03883390f6a18841ef82730a761154321869f0cde07a40c983b3a59627aa198c031019205a41ab4193960a55dc19886f903260d8c4cd89be83271b340c9433180aa364c1e1800f29d6055a0a5c0310ee61dc4064816904063d7c1dd83bd076a536c0a580e503db082c1d3819503da097e10583df02fe27d20f6c1370272008c05d84af08dd0656a7581ec82d317dc3b883bb077a0ed438a835104b604a40a5806f00e2045c19c83f701de418c152414b85520ab412f8e31113d04a608981ce8193065401887711ebe0ed41dd83bd0ee60324101812906621ed41f9835703e20f7c105829d08f644f40b483b302b2052c707416983e205a223dc1f11b6e11ec5238cf6866300c41da83bd0ee23d7c0ca80c906ae082c09481f1066202941d9c9fb10350cc601883bb0ee606540648203076a0f7c3b88f5f02520d5c10583a7077a069c0f883fb066217ac17483b288f7291c49e43b387be2da437c8a4108f6391c1d98bbb0ff511ee1ef8b6929462ed21fdce5103150cc6a9c8031077a0e9c1da83bb0ee23d7c0ca87730192080c1ab820b034e0f7c5b481f1045e087c37c8a43015e02446db8a4105d2229447393d285d329b41748a12834f14746cd8a270e5104a601887711ebe1dcc0ca80c9040603a601883b5077a0eec1f9853b074e0d5c105818b0252528c6e680e882532fe4423833f05d229ba074ca41294604a4ae38a6d142503260ca80310ee23d7c1da83df07760ef41d380f90662032407483fb034e1ed4037894703e20374224ccf72452291a1fdc031077a032419881a7257a0fec21ec45322a50fee01883bd034e032416c8071076a0eec3b8819506a208a41fb41a7819200c41a88195077a05be16c864681d3364c66484010a9258dc62140c9866200c41a881950ee20ed41dd83bd0ee6507408984fb03e2576c38184d5111605ec06487b500e20ce41fb82a52b5a095c6bd852a81930f7c0d385bf04e60294058800f02de3bbc2248e951c4e396c6c680c90a1603a2198c03106a206541de833107f5104e31b819a880301546c98d9b144e2ca40ba8cc887f70b643e543f7867219d47a782a487e7366400743318e2a154c089810b09e61d044184195866200c43b88f5f076a0eec1de87730e2a0fdc2818357043e08bc70d83fb0f6a07c406e8195026e25141f943fb8e2a00c43b883bb076a0cc41fb8357043e08bc70d820b0ee6140c7af83bd074e426c1ef81f101ba07b46e58e511d2637dc0c3c187127507b602a851d1b36289c66481ed001d0fde01883310ee61c541fb821f045e016c70d856287ef0cc41ab43f3980e28e2198c03106a21dc47af83bb077a0ed43b987150bee096c19883ab07e64af40f8806f12ae03740ca4339aa820ce21f9c2ad08be38c4aa088dc8757044c30d433180620eec1a885f704b61c5419883ab00de255c2b143ab8bee0ab44b08562867b2864013433180620eec1a885f704b61dc41de83b5156e044c4458a17088209342018cc708da25540388e0b09210b4e2f58e468337290caa0819b0ab20a8a070c6751e9e038415142cd8cd6066c12bc66f000e095c104429181623652138d53919e5080e6ce850083d32c7440240e58bee03948f8867882df0f7c71940e1aa8203820b4cdbd127d04961ef81f12bb61842058c0bd0162381c19c8203054502068998f8128ed00c60b484b9024a1c540188aaf02d222f404082910e8228647c1957903d208bcab484af04e20e841cf816f057a227a138d4df04e202541664291824a3e0c118803116e605a404095791a2a07a4557871509b2155c21f8e3b0a620a4438b8e81235e05742ca88bd041612bc1698071121a02fc15e839f1a3e0f04230818b067a0eac1808b19066219c4473887522b50eae706814b02b2385a19ec19f06022c643be8c7311ce15ac61b42d3917a082c052889f057a0e7c1e0818a833f104c754417f8aaa14ba092c169117a00c41aa8081024a2abc3a08111226208c437c80f9041655a438a909914322a04abb8b0502fe0694639833f0322236c4608867112631240cf87b329e2192c8e2419f98a647b4597412580620494557417f99922ef40bf412580620d5408391312ad205a42ab843f095e162c38a8e75024a)))) (q (q (ReplayFast.packedGroup 6 0x23da119c3b50226285c114c68f07dd07a66d98f83043e00b411c81e883db50b46238c25182e13143dc8651188a110474d41e99f06082ca6a81ed07022e1c0f48b8883db3e0c10583b5135e26c4ae3854319ce31ac4d541e98a9e571a0dec1bd0d061a1c62341bd95f619fc57b41ad97ae0eb451d41a78e12259c4b941a599021a24599419b8eaa1d5c67f419793da2bf20cac25514ad064e1d180c9050906464db8ba91471062e4a4857f13e1061e65288570d0a2c0a0c0c409267e06da092c125066d059621f816482e75904167416f918e22b43ed8d1d15f105565cd8b3916690546a9c91af03920e820a5cc4f181a10249944125895e1e8a072c5f723b63d3c32040e1873e0f94064c39f038a0e8a04bc2db0cae1fa2038c415142d01ae5f78b370cfe2cc2026c58d21b500c60c88afc805b01340648031096200b2024c0491aae05546f2404982a2053c6b4403184620d5a016c049005a42e4018802d019201341da83bb06ae087c469805592062032024c071009a4fcc0188773019246341de84b900aa07c401683bb00920ed41ef8d9d09fa14ec04b8eef0acd0156016840500e200c41dd83bd076a0e9c05b80e080731c5441b402d809a12c4016907b08ba0134018876b00e212c401683b5019246cc1ab86ff0ee200e436f91f30ce900e63728efb18dd00b6072804d083a0324038803107760ef41da83a700d600b425c83df00aa07c401c8b19136e07c404bc271027500e67898df91b9e3a5c0a98186805b00c41de83b507760e9c03880c9009a1074072806b04e612e41a1845d0ac614141ef805503e2049429d802d163200e2035d089288e025a01cc16b03e20f7c01c8e4b136d00e61ef8b6903e21be4a9c8db7176a30742048a48805b07c41ef8f071bf23a5c6c784b7007200b403585671cba1eec0d6913d0fb254cc714405580aa364c664800f0a9a03fc20041259b9237d4747814f030d039606480310ee6080a064c0c908b200c40388771009a0d441548647055a3cd410286df0ce903866cd816e8193013425c8031077a032416c8df306a2013403883b50776191c03792bd128e191c9fc80e108ba41ea070c7b503e20f7c1f980e101ba158c22440e188ba12b4258845322a611bc33140c9809a12e401883bd009a0ed43b980e10ee62a4c19580c881c31adc064d41d104d02c60048e0080e300c40268071076a1ac472a8a9323e60d5a038c071006201341dd83bd076a0b643588e552a7e2a4a038c031009a0ed41dd87730bee1ac472a8f4f0895013607280c9006202c403883bb076a1dc405b804d043e08bc07089030c6e252a026c0b701ca00c41de80b100e201341ab40e581621094038803101ca0d4410f8d4e81cb02c4212841f019200c422c83bb076a1dc41ab810b0c6e0a4420940e1895e42e2064c071019200c41de80b108b222f41dd83b50ee21c5405b80e106a2087c11780e51c3607b2070c03100e203240588357016e0ef4026c04d1be612bc21640c9816200c41dd84151aa617ec10f814a80e302c401883bb076a1dac3b880711f561d347b286ff08b60322038c173024a00c41da83df07760ef41d380b707e601c407083570416062c5b481f101d207a43da8e5081d31be4587847d0f3d038603880b702e60494074407180620ed41de83bb024a05cc05b83f301620f7c1a882d90302064c5df80b1024a00c41a88173077a0b640c983b5009a045c07780eb07761dc40ca8071089e454c0704195856a066c37f94708327116c323418180620ef40b983b5016e02c4026811701d60d441dd812507e607c41ef87711c9601c422d844f01c2454c4b4417380620e9c1da83bd077602c42028125083e108c582816f03e20f7c3b98173030204ec01883bd076a206c092884113f506068c681391b3a02e4718835709fa4aa4680417380620e9c1da83bd077602c42028125083e108c582816f084a07c43b8871506a2042c27c84f50302064c31b87050e824f0c1ef8405083e108c582816f02e610940ca844f0a6214d42ca871711bd065620985ff0191064e085803106a202c42128415076a0f7c1dd87711c9601c450b863706720fdc15282571e6a19e20c0cfe50c6e02ec6ca416f9652332400793c30a3a23241c08c9b0a9e2e1a092c031016210140b78181077a07c41da83df0e2a04940c9821f045e386c2b180dd1bee3a4c0a78c9c832700c4058816f080a06041ab81258bee0ed41de8715009a0b644ab856301ba04920c0c3bb077a0ed41d380551b26289c664800f278203fc276886510c602dc449851d1b362edc14f416f80620eec0588423083e2c1455b8415077a07c420283b50ee61dc41d387150bee052c105835101ca367427e87050a76116c38b816f030224ac40d8193278a11fc32b81968327279c3e64181827202ec8f1416f8a76332400793c31259052e1ab825b142d02c605880310ed63d943a686ff07763eac3b883b508ba032209dc13b029e050c6ed413b9bca04fc70740e187ee0d5c16c82288193127433a8f4f1ca60aa2058c14b019200c43b88f5f076a0f7c1dd83bd0ee60e9c058820b06a2080c0d380e10f6a12bc582813b04660604229816f078627aa0b7c6f90466229447381930a621654338830102dd064e11986f907be54e47ba8db7105a05bc5328bb483031be44608893034e14ec2ab818b125a) (q (ReplayFast.packedGroup 6 0x48b42ea8749118e223c0af8a29160a19846f08c4a845309c404b80fd056a087c117820b2aea0a9c1a8822905950b3631b922c8453042c5148229004d0b2e02f82ca854f082caba805f06aa1dcc02d8405054e17543a488c7111e0b2c3af860f14650b2e0de81b2856b025c07e83570216044c138957500be18dc91682c5160a0ad2162c357049a285c12c830a856b17545148749118e0bc438388a50cc22faa138c0fd012e1c5413883b52af209546aa429f86ae042c08983530e7255d438a829f142e0964885840e853f1dc420c8a19213635ea138c1bd012e017c138820b036615c4117821f01fa55d439c87150472222c0858e430bd6463451982858c16224c4668ded0e9109d66f6905084e3025c07e82478e2a0d5c089810b04731ce431b816f8e0a3b1c12c888a81fb025c0b783bd226203f439e826127320dbc0e48d6f14fd03f604b816f2262087c10591c9021a03e408383bd0e2a091c5348255037a1d0c02f8637025617543a488c710c20b3c447860b238a1bd407e85710472436c235868f0f46129c1f040fd90c203f212ac739280e0f4c43e8876848f05bc12388b91609091e04b816f2262082c02f88b9036608e47a68c64836706cc3f48be720a21c6c62241b383661bb4375871b0cb6391a0d9c7491bc2231c44781b28473260c9df41b385b61fa48f6865a82df025c38a824702de1cf4130939906de07d40e485f7076a2604a2a8fcb07c63fdc41581b282df06f4123809700be08e47c19579041603e4301816f0dd61c6c57c825482df1d240b78a0284ab1c1c33088bf20a2218c38d8cf913fe32f43e38a74848f025c38a8739048e09849cc86c106de07242fb8649138a2062123c097028a06f411cc09705e2180c072c05f0e0e039446392670e921bac45f8863050906d62f6862e82bf1f6c45691ed15f105161da846681fb139c60c40e5911e218445286f10eb22f9c305884d053d025e38a802d01ca025c5b98aaf10fa53bc016871501ca025c557887d1f06095c5108b732af203e410582b5160a08e43a488c727be03f444791c50c1e0bbc62f8b9481fb305c07e8c30812f03947c1821f2af2025c094814501ca0ed40168f83012e08bcabc81930e2a251c08b83a101de3b8483e94ee828b03947c1821f012e55e4094802d01ca3e0c04b957901f2082c15a8b05076a1c545338df304aa08e49bd86ef29a9039601680970f361c5410780e5077a162c0f49575028a2c1438a827104720da49ef8bb081cb00b404b820f0e0e0bc40de80e50e8a057c1b488fb180e28bc583857911aa091c1c094a1036a26ac2f694d2848f2e0c2a3898a836b0e041a0899e82bf025c07281bd005a083c11c82f10e0e0da430194d529de356483e40e5837a00b404b820f04720bc407288fb180e0da46fe85792931039604b802d041e0da40de823905e2180c5d88dfd0b12242a04bc74301c603940af88b9160a025c0da8ce7048d097e8e28c18848f08e412f8bb115221f7c38f926718b2231a0dac02d0e6a1b042fb81b5155e192401283f91a3e210c13a415f8e86038c016815f041f1cd436085f70c8206d62fb86c10e6a3d3c4118675059650920afc74301c603940af8369047206f40da96410e8a1d0c3838a4105e222fc448847116b62c3c1628341041e091c61f8c3d185e131c17a420f9826244c48b8c1922864714924803b041d0b165e382471799083e10784ce836b06f4178823914820ce20afc74301c60bc40728b05147a0184166874702be590458781b506021524162834117010c0661f8c3d1bce1fb2162c7070eca20d445f88910a92304c60c8c1b02c647141cd82c5234906d63838bcb0ffa2f445e981b5178d0b3651e8239176101863ab87590dd62f9c5f08bed17b601845f2425f8eb21bac5f68bc7178a213c5e7423999d2294a072d5750e86038c016825f01ca097c3a180e305e2301c11c81bd22162c641b487071bfa22fc166853b19961d3c0508a2f160e130c07c85ed107a111c14485cd170d0b365f68bc91bc62f3212fc74301c600b41668737156e097c29d84d3160a0bc438394d516324f0c18087591182224ca518b070c1210148c884fb079614dc38a876f0ee60c5c2f594871c8d097e58282f129aa2c649e1825f0eb20ce6828871b0e3e2e2a12fcbcb17a2097c5e242cd8e86038c0168411160a1d0c07182f10e0e0ecc29d8a3719960b3460393c306020ce43b284050fde28bc6f783c301f2367427f43c382c60a240c6815900fe258a1d9cb0505e22c649e18d5b06d31d5c3ac8bca86734f0c18087590fda0cc62868c3c86032f342a7899e85cb0b94a9f80251eb10b363ab87591346151c5f142b5805a1d0c38a83b503d2038a072c7350d82039213ec7990d661cdc13e429f8eae1bcc2738be085231e64359827d84fa1e32142cc33183226cc3e38a3484e31e6c1d382db05e21fa46dc81e90b162bbc42981458a760514a774097812e2ae43f48db910a22bba12fc7570d4d096e4da854d1835095639a86c10bee41f498e41e98d1e11e2071c3b5005a038c0f441ed805a0ed4071c0e307ae0f5434a41e9876a00b438a81e929922dcc7c19579155e087c4eb80f910fa03742b1825503da535212bc5fd0e6a1b04899863e83db07b4a1686070cae1ee4a4a425598da2eb419b92af0d821e141b4881283f308bc10f81f9082a) (ReplayFast.packedGroup 6 0x1e42093c6890d063222004d5690011046e23686c70ce5038e3cd91230aae2ba435e40cba1324a5a004c0b70011025e3c391d30ce5002604b80090d1618cc01680c78e7a098476740b19f960dba01bc5eb22e900ae0a089bd2c81003651e905080130a8c006822f043e025c071802b007a00dcaba888b01620ed4abc800926d101c65ee83a08013087c50b85fd0e2a01c400482ab08ba13ec52e866f08a6100a004c68b05421b8427b845f001257a433940b181c600dcaba82f1001a087c123822f111600ac01e820b012e017c05884b90556031c038957708ba13ec52e869f024e332c1a086870d0a257c4b240c7911623f422d83388163025c01b800d045e087c34591f3018e042c05840c7911623f422b8338806f038c123800d005600f401b957901f21754105809700be1d0c25c856301ba1d24463888f10c216fc63681951e562c448e28172812b087c34580951b3e42e448185fd0dbe19ca04ac2a10d160fac22f92612bd20ff40048672807b08bc10f87150e7e04ac1b985fd138500de04b800d043e08bc02a802b01c6017c3a18037012a087c368827309720b441f580dd007a031c421811b06d9025615083eb08be07ec9304037812e003410f822f00aa00ac071805f0e8647241aa9089006e1b4413984b91526158c06e86b70582031a01bd1f305421a2c00483eb11423802015c00d045e087c12380970d16038c02f86d10e2a0a6c14e80372aea222c8448095076a07dc66881f10bfa48b4382836706d6203c2df8eef1bae3c047528f151b2e00ac17d80ca812b003410f8247045e00dc44580e300be025c38a8095025617f42a98a17067102567a7957521120a74117821f111612e404a83550ee62eaa04ad57503e2222c139871502160944956817b13dd00de006829d01c60974117821f012e017c3a1871506860b1c1da9579006e04ac31b80ed07420f4434a403786b609cc25c856301ba12f404a8915006e0e2c3e042c7812e00341c083510e2a08bc071821f058e04ac2fe870304ba0eae4698695025e03dc0e2919487031c54006822f01c6087c12382c7025617f4381825d155e0c961aa873f2c8607d416782f9a32a547c2288538858f025c006821f045e015414e829b0e860b441aa8a93058e0fac22f42d18972158c930845f101a0b446f941e183c219d2163d52f03f757a440640c79dba374c7788eff018e07ec163832480ab42e402a842c801b0034151c4b1012d00360718357001a0c5c071800d0e7e44c47c18357012e0b646f9825b04e21c0c008833108ba4af4229853480231a2c00842718d16176c33186750d6a54c20d2d13106e63fb4151400d81c60d4c3b98f8306ae025c345800d0226042c31b81a505f2009413842f99d8e1c0433188f309f6117415441a58d1609647a7888b0cc623cc70084fb08ba0cc20c3c67323a611bc05d91352055049eabb8a290baa41440d28f41024e32942478186834b2c340d2400d81c644c47c18357012e1a2c16c8df304b6003401f833100233d6433b400d81c60d5c7c1913105b2096c6f9804506a61dcc3b580f9048e025c345805f0e86045c0758f5907d6198c33b955b0d6e00241e080112a3e00342f48fc71c1a0be2126c637049a009a138cf5904e219ca198c009055909c600482a484b73d3c421953f04e20db2123c09703ce038e04b8743048e12e40714247812e096c258821f005a1c54148824701f9079634581e523e1096e04b802d0d161acc38a8f8306ae44c412d81130216380431b867309620b9212dcdf305b212c407e42478dfe203417286ba81fb0a447ac843a812f025c12d8229012e096c12380fd0a76134c19c83178216044c1664247862e08bc10f80fd04b614ec445833900e2096c1238317045e087c44580fd0a76025c19c8a17079a2c1410595751b5a017c8db8d39199616643aa8330868314ec8db8d3919960cc672385ed06610ce6add8354862f025c1a987730ee2096c1ab810b02263e0c12380fd0a7618dc162831704b23b1c104870109f6365405d8ff720550c5e03883aa8617042c0898715004e42641d5424781fa025c12d853b048e087c11787150472222c011810b16be13f2123c097048e096e04b871504b61cf4130939906de07242fb87052a462604a5285270c921b043628d6285470dbc1ab8f831fd20a8a180d5b72b724702177c5c30bd204c49ca42b58e720f64824425b81fa025c38a825b1f06087c11794ef025617f4557809701fa096c1da8f832af208bc673894726d20e8415e83d1113d096e07e80970e2a53bc12d821f045e04ac2fe8aaf0e2a025c07e82b529de096c10f822f02561c0c29d8ce7027a05e431b82cf01f5096e04b80fd056a53bc29d835706a644c416c83a70ee21dac3b9957719ce0bbc381813d0b8616542578603160a1c1c4528b6111ce0c04992825a860326e42a68c1e85df176c52180b301720b6e29285c2859f005c077812f05fe465402c951e859718dc09542b58e2a0ad4165887d012e03f410f822f0e7214ec38a812b11a61c0c09785330b66339a165c74329d603f215ac0fd0a76025c1a991310ed61dcca778ce7054f1ec42d985c285470dcc138d2bd0545057e31b8027143219cc33c86c9058103f604b80fd02be08a639e82610bee3b1a0afc09701fa55d402f827104523e0cabc820b043e08bc08586370466))) (q (ReplayFast.packedGroup 6 0x55e4004823101f22dcc0b987150d16552c0f6405598e601165908c1c807b00041de8715007a011401691c906a60434083821f05950116000803d077a1c541a9887d152900f600083bd00121c5401e804500aa00b4ab4916b23920d4c07c810d020e082c10f8637155e02048da880d035e318c0b580310df203742b195e9114a23042df82531642239c4498f1f197632d46568c971982471431187c48103082c07c809d0e664e3450c80810ece250a04ecb05035e318c018823880ab000438a80552ad207948984055816e011401e80091f2a0272022c03d00020ef400487150b1609fc022802d2ad245ac8e48353160a03e41059027006255dc6398238808b00042c58715077a58448e480f90d1a09fc094803daaea000601e944900020114016803d1f06087cabc83b5045e1c540958637025e46541e885fd19a2064c33382bd113e164c3ba86950f4501160008f83043e55e4117803d052e55a41da819301f2422411880090e2a21f49b18cd10cda199c83e859303b21dd45828797014d00f602a8001076a3e0c01e9579043e08bcab48045005a22f42df8a3d0e6646d407c90890462082c13981f5128e056c0f88371053a0f044ed89ef086203046d887e1134a19f418089d880ab3e5401e40458e2a042c44586370e0a4ef4396802c807b0024022803d0b260004abc8f8301f208c425c8172808b002400095691f0608c40b581972af20ed40c982af045e082c01e83630df2011402a825315ca1ab43d283c1128e4b7202ac009008a066c0008f83046200f41b19569032e0ed438a827f0295011638a80011f0655e41da81d9007a08c400480f902e500f600480012ad23e0c118816b2af2087c07c9089045e07ea008c92b136d0006000802d00aa00442ad947e80230004016803d008a015439f82d902b60974008822f06a2045c077832480230004016956900aa1cfc022803d02b63d3c6f982d902ca0024104827100220cc495e845d0879059601e8045000200b402a873f046245ac0d2877127a23d7c12e81e3025e0b3c8ca844d2a3e465a01ec009000200b4ab4835704624224117821f00aa011438a803d0256097414e87030bfa0eac31b829b025e03ec0c3892a82b700b40d2837306a207d202ac001005a011402a91b5271a22f4399876b03ea0dcc1b8825d1f96056c1f1405580120004016956905e255dc05b804502ca03e40b5836302de082c11c822f043e01541a88df303ea0b4414e81ba84731be44608893189208e468991ed04a105be13e8001005a011400483632ad202dc0b586f902ca0bc416c8df318ae096c35680110d3e12e40b7427d80020024ab480b7008a0826178957706c6052a0ddc68b06e60db437f88431b06198a0c3c1bb02f105be1298b1a82cb0114000802d2ad20d541ab82a10ed64e32022c001005a55a405b80090e2a059407c80450216044c31b816f0e6605ac0c384b9014d061e0048001005a55a405b871502ca044c085863702de1ccc0b5804501f2061c10f81fb839e029a0c3c10b005a55a41a987710ed601ec0c38a432a820a920c3c02504120aec0c386cf01760f8c815416586aa0d5c3b9821f045e222c5d540e38e12435a03dc25904ba290a000d569000201ec38a827c80f701ec178800901c628f405b8f9503f5038e000871509a6038c08581130c6e4d8a071cb41231901ee00088fb0b6601ec2ab890b0ee60d54b2181f501de282a03dc001224641f418e85b30f3601ec05681c912160594071877309b620ba148ccd5196a470c68142519952322211cc8db1182219c449860d0dea17b42758cba813b314c6248c4f181a30ac620809d183907ee508814a81fb1ce41b896610f21025e3d8889e8003000404b8df3016e1c5416c956901fa03e4094c0091f2a05ca04bc0010e2a042c08982390002044c0858715012e3d8c39684f31061025e05b80012ad2025c10f800901f205ac0228129014d025e000810b022618dcab483530ee2025c35986bb05ca19ca04bc009000203e4ab480b702d6011405383530ee61dc408581130c6e55a438a809702be1c1401284f301ee0adc15d85b9113d025e08581130c6e04a43b9876b0ee2009404b80f71e6a0aec1528f612ad903de70084170cf10006ab4800906ae422407b8f95000103de7ca80f70e721c54ab4829106ae08bc10f80091422073c9f7956906ae08c41aa877305e200241018c53080a31243f68c4e81ef0d543b983570462082cab482f100121c547ca82a302d60a84128956906ae3e5415083550ed607ec0a08a6101ed0a868448009000103de1aa877106ae08bc10f95690e2a367407b815e84a3002450893ef04a1079614881e5054109460048251080a080a163cae90d8e21fa0a5c6f90296314a000c001136d0aae61592351839094662482511efd0a8e41d829105ca0a8637f86ba82e705cc629429b8df20d8c0cb8a0112e627044fe89cf13ee2524204864b00fe34cc994400195fa28e460680011839029e0f893c5032e029a128cc531892091e3258c4e83f71c04afe41d98f3246b2053c0a715f9071e4db8b8f185630dc0cacf9f188102f61608843017202f43648194829731240a58c1c838b0b04421866d017202f40cac5b10f2905ce62494eb189e30340ec8c1c814f28e46068191014d006e00d80190d921b1c160846f0cf105060bc81c5038e) (q (ReplayFast.packedGroup 6 0x6a636486c7017d069e0d38c610d122c4a0d3c6830d022c020d2c0411aed0256000949d28c602520cac32115f9061e26987150be24d8a0b9c77918a505be00092e506a50596266840c80bb102402e415b87760d4c1118cd0824f2a745518851153503a611380e8804b009454186891565049625d8ff081d323fc5c940c18486382204ac0012aa101160938b0b0d022cda016c63701ed0096341868114f90026113823b0846016a000c00100120ed4012826127320d5407594a9105d00960168025012a0112053ccad081231e204ac009076a1c540008d750e6a17dca82882e804b1c54000802d0e6a011401282b30e0a041c08884dd00021c5412b4025808a000401687350e2a0094048cdf31ee210ca012c715000200241da802d008a044c0858b77004a20ba022d57900130024048804500021cec1309399025e35bc04a8a310349025608989308123000402280091ade0d5a040c71506ae1c1410582d280cb03aca96404580021c54022802d0e7a0132022c0010e6a1c54022804d84c22932022c0012ad2083a01ec81d16d5007651c83ad17a90026ab48001041e00b2000c00900021cc43a880090ab600060048715007a00743998307000202045574001808a002400e803d060e1cccabc83b50002056c0fa825d06e20f442524045803a00f40229578807b000401e95691171011600487332ad2000438a810b022654b412c938d0ea213e4032403d801244a400082730d1e0074ab491b50e660bc401e80a7008a4e34a3f8a410b7e0ba40f8876b0a760d4c1aa81f5045e03e422e817b02b60dc412e8f4f07823f2c1f18091017627bc36784310cee030433e8461118606fc3d2872113b1011600e9415001100f67ca8008803b00247ca802c80131c5402283b5007a0d4c10f822f009a04ac004801d0c6d0026022803d028a0ed41a9822f043e1c54026812b06aa082c07c916b2ad2000400482330c6e251c097805907420f041e884a9039a066c37c819700d60cfc17e88db1182219c44984b514aa03a4678404d808a000438a804d012a525c557809d8dba4aba04ac03d009a000402287f12ad20ed41a9821f06aa08cc06e8009032e3bb4117916b03ea07c42b1894707420f042df82531c5e3a841f38a2502861ab40d389f0809b01141da803d00021c540268aaf04aa0492026c045007a051400483b522d655a41a9821f04160d540008233032e01ac07c819b039a53ac04e403d808a00f400087f103d900f6000803d012a00b40228591076a1c5434781e910fa0cdc02688d3114650c2026d5d103de041c40f8e19057e1e14700403d808a558c004804d00d6065c0168045076a000438a816503d201a44db8c41183a30dc01e854b091105960b28094816f29dc2bf8d0a812b011404a871500020ed401681e9299202dc117816f020e228c31b8aed094905beabc8044816f02dc06e80092ba203e40338c1d186e4edc273885f10d626dc5c78195185502de0fc915c812b0114ab18001008a0ed41a9820b06aa03e4004804d00d6065c38a802d03d2025403486f9186e1d5c04e88db118206a44338893298e0a4204ac001008a0ed420f80b7012a050615c8192816f574437d929f09ae234a04ac3b504660afc0c9404da8c20116022956911720002022c04d008a00b4ab480010d1e025439f80b7062e056c12e807b0e0605bc117814082df0114016956900021a3c04a80b70e7e0c5c0ad807b0e0609740a0803f0c29050616c873f022e0b3c07582f8816f00b439f871506ae087c117812b0e0618dc07d814102f102560229569001202dc0b780950df201ac07c82f1035e073462988bf11aa315c4318f3f06064c94155862682df000401695690216044c31b824d043e0b1205bc16f001255a41ab823100d6082c17880b682df000420f816e828304b4ae0405594321202022c045009b12c40004045aad2013404a804500aa1ce400080090e2a05cc105821f045e04a43cd814103d209341a880fb025505ce022805500020d5c1a9817b0ed61dcc0b981f1056a2ba425980bf0b760f6c5b841738b66155c177404d82ca01161788009008a082c118806b016e0004022822f043e015439c8715083e05bc085804d00cb0cf4032404d808a000420f816f0e2a0d44026416f8b1a080a022c055056a00040048357012a05bc03580f905e228440b980dd008905ce3d884b4808b0734022416f80aa0a7c00041558af20a22094c6f900d60bc450881cd17f231240aa948d117d01560b780090002025409480550df201ac1788173136e31042a58c1c82e701a450888db10ce28e44db8c1d0f8e30da02ac55700a905be0948165a21600020a5ce470bda313a094c0a7001202546248afd05e228449e493b910da071a05bc6f9142231240e68c531efa531a053c4af000102566e3800080ab16246ae403d947226dc07f8c1c80031c540008aaf007a01540168733010328648da85fd271a1d9c1f084970ce501567ca803d800200f47c1822f043e2abc38a8081005a01542fe812a80ab0204016835b000200f45b98f8304620024ab4816b2af203e41c881730d160dec2b180dd0b7e094c04a8efd00aa307461b917b0f86315c4918c0d1856310423191bb0cbe3eca02ac19b00a9027637c8b21118232ec65a94c5197d02060008aaf0e2a21f4000803d0e2a2abc1de8f8304aa) (ReplayFast.packedGroup 6 0x2bc0168223001202f40868111020e025401580fb0c6e025a016c715012a0024057802b017a044439c8da1021a041c00080fb17ee4aec12090ab014203dc100836f06e60b1c01683db07b254dc89285210a4e035422f95eb1ced037e06f81f281ef02bc2b181f8812f02bc04a87390e2a04ac2b180f7038a025c50d40bda3920022015c0fb077a1ce40008715272608dc113868d0be200ac4c2870511ca008c08380f306ea03d405e83db285216442d340fb877a1ce400087150b1658440f486910d1a090c07d810d215602841b9952d0a2e288a07dc58b0e72246402340e5832a2aaa057d1310011018638e848280571a340af40098012051404a400980c21c5404a80090056099405780e501e308d470d40e5908a02be0308f4f0e2a00240158d750bee0b1c3e94061801200ac2fb86c12ba900ae00480950e7200040158061015e07f445a951910aa1dac07281c701e237cc0d540f1800200ac05781fd012a22d4a8c88550ed60d52072c7dd025e0dc2057c09500c200ac39c800106ae0b64a959519107e1e3a030c0010056487400480950e7248b4269820503ca09aca9580af061a1e3c3b387690ed60184072910b05d5039604a8009245a081400080e52156044c8c640e5812a002491685f3142e03c2030c0950e720024916820509a60794000952b0f1e1dac3b483590aa60c2a015c09500121afc0158009012a1ce403083bb01ca012c1b9812f059a07d2072c84500c300ac00480950e72000438a806106a20dcc09781f509a637fa030c095001203f4015871510fa01840bc818701ca000419a8ce701f5061e0cc835282f3042c08981d281fb00ac00480950e7203f41a883730aa607d2094c52106e503f629d802b001201842a9855701cb0ba4520809500020cd417880e501f73aac70e40618012025439c8715030e03f2015d2bf012a002435f809502f2002400083570416068407d8653005601840948ce7036501863cd87b10b6616242e1402b812a00240008653038228f458282f1025206cc030802a838306641aa40fb86ae025407d800883430d5c10581790012000429d81a10ca6155c0d9c2e9025229040d941a186ae02540d0800881f71f7407d88e483431ce41b9812f0fb906663b9876b054d05e695f819881f71ce407d812f02f20f6c1ba419980120254916800106ae08040788241009e334a078c6af0011024654e8aa5129a2a6c3c48a068037258c2a38af2801303c400d8009012a1ce438a809081fb17c46c8832681e30254004801b05b21ce400080f104d654ac05c881d06e103c60048001012a1ce438a80fd01de03ac07840fd881e025200dc715012a002400d88a70e7203f43818a1704ca260207ec01b0012044c08587151251006e04a80fd0012044c08587150036044c26a84f5038903f638a8095001213cc089810b00350286000871521e1006e39c8830801302540cc8009076a5012004d2bf01fa12c40008009003603f40d080a1040506860d0933701f906860e081f100020cd400d81a101ba07b43298d4d1d463bfcb0d80dd05e20ba45208275032907be02f894883db0024000870301fa4c341138699012a1ce438a89851301070607e80950f6207ec07e80090002068410180950e721c5438187b1103207b498641a18036028407ec199001207bc95f801b00121c0c04a873900021c5417881c101fa08240d080dd147a07c43298b051c7a353413a8aea834308b40d083568413002426a80fd012a006c381873900021c541ab81f9009e293a0fcd261012f010404b41a192a2260207ec0090e06025439c80010e2a0d5c1138355130206843b588b501e603f20e0c009000207e40e0820386ae2fdc56741c1812a1ce438a80090e061ec440c879b003606642c385c309361ce400086790cf60704364878b12a20dd200dc0090e06006c10181991091080e0048199003607be411849b1065006e00482030ac613bc2788921012a0664004870306ae080c2b184d70e72000400d91db0d9207ba00dc0090e060664101856309ae135400d4203a57e0d5c0fc800104862fdc004855d09b9006e00d877106a907e60048357012a1ce438a87030f6220640f6c22703431c0c0008715130202cc13540f7a172032a00dc675003603da004d2bf001104b61ed812d06e9002604a800903da07e438a93db06ae0004120804f034107ee30284b483f307b40048715012a1ce400083571ef24afc5fb82410082013c93041a18e2a4f6c00082410082090c1aa840f0ed607e40d080fc83f31ce43f1845e83df2544a9641ed8e2a025439c81ed0ac61e6c3d881ef1f8207943c685b70bc907be1ab8009257e025439c8001048654b20f2c0010e2a07920f6cb65012a1ce438a83571ef200240008425289d079683195188013025438a87390e0a00242f9943b06ae184c11d81c5a4c2025e000807280131c5404a87390e0a17d4a1d8001012e5464a9588550ed21dac3cd83590012158a04bc0970ac6108c5b24097812a07141ec8096838b1ce41b74199a57e025439c80010e2a06641da80cd07a6501c2fb8bb31239066604a87390e2a3d3c0cc87031301066639c8705242a0712005c00b03320e743c741d99e6225645608545158d071e0008976837f554ca4e4195832a314a0ddc0011db105de7c4817681a30ed400083a30192243a023c04701a1))))) (q (q (q (ReplayFast.packedGroup 6 0x12c38a8cd105fe10fcaf9876c84b71d0c06e805f012a496c463886103ea096c47183c106da556c4c2425b81f2290412a89d484af1d0c06e809524b6231c447871928ca1a14427825e820b3cc41c48105135d095691b96131841094609f8508849b3bac33c86c32a6106b69698dab262606b211cca5b2b89061e2c68187083211ac16e8480834319fc2a49267118e233444787b7173e4712087c73f0002017c3a1810f0b164d3c0d88a452c7a242c2c084090bda54449bb81a10a9a25e41a48300821f000402f8743021d08de3a18ded269e06c452294ef109e19fc3a485ed050a58f4466820b0f6e02aa0e2c89911ce07120bac9790e3617b42c183b10fda391c1a2832282c305841d8817484670f4c1b7423180be22240e3410fa69e58f442881ec80fb0efc000805f0e86296c0d88a452c7a17b438d81ed00f214ec2a98749050a231c466820b10b21edc03e407980a208a412c821d00f10146045822b00de10940878050845f008412c952c845323840674221817e0f6c32a41c7a54e0da472341b9a31618ec380870309ae135408789111d8d06a600488d08327304c2b98c14831b214c0e34163a4b623343db941282ab1d641d488a4828b0ed40c940e781ce4922062c75511b621e43b288350fde22944738163028a05541cc856f031a06e41e280c4819309ec8e040898d1e0edc15c821701120e7c0648b9d035211a433b421fa70a1a7c350959319c9064eabc81bb0325080e8e288031119077626985db0bfa05e200dd2df0036077400081f3954a0e244d841dda5be006ca6140938d6641f200dc01b074e0d4c04941b78a8616847cc4157968e0ec4516409380364a9c04993848037006c0ab800128c9068e6008c0f26262ffa0abc01b29b9039e1a28e4680af039c92d401b80364f0c02b40b59696378c5a3405780361a140f9805f00ae00041a980950ee61d5433086850e0e22fc448853b00be339c05a8f310712068c4d740b589a648b427d85eb0925015e00d81ed00ae50ac05a41058a8626aa05ac0570e860414a8881b703e5015e3a181052a2207cca84805f003607b45188a450bda1c6c428934f04e61fe4342835b0e0e083c101854f11f223d44d68757016a1d948908e4702ae226c41a84050816101c10c8345042250740fd896324921dcc4cf84d118e2058cac4815507361eac02b81b103aa0774b3586a30c5d083e0a9905083db4d845a541058d0a07cc02f86610eaa006c1018387135e04140d1cde31355041600d868503e6017c3308203070e1d0c3838755117e224445287192a12391458d869f034629148e281ed043206c44b1832f0209080e4bc854f1695006e00d81f30e860254a8880918f3612ec04841b78e865424342805f146209d40a9c757295d02463d8873903521e3442a85b715a9006e0db80010036161401bcacb1275006e0f9805f0d0a06dc1a980910eaa1c1c45f8891006e1d943f7866107763e0c000801b02a60e2410989ab133e24ec16a8dfb28ae12e461a4153940e253403f8152806f154401b922c81234dec3aa868503e6017c33081b706ae0d4c1dd87711f0600043bb80910e7a080a104c40909d5080e16c8df30e8653ac25c844510963d6425586c505824432048c1f300be4b7c3838b610bda0174a338090836f28a43a19509036e07cc11487550e0e1a14452889900be198429d85870e3229142f69121080a13ec25c87010e0606c476386a1281906de3a1950903e64dec0d0c7550d0a1c1c45f889100be1984a77934f00ba06dc0d08a4482f305e491e41fb8e260f4c39c84d3283a1da43b9892483f317dc8e841f3aaa61d0c00093ca83db22c4a0941e98bda224444d93412389063e34580b9062a07820a9c15902a6063a0f2c2192b89071e20480ae838b4c94283862c8383086476b8e47080a1bdc9d8863a8367153433041a18bd625ea082c2ad227e04120ccc6c120f906563ad880a823717f408d41878bfa348a0bbc7e50fcd057e21487ea82af19341a541498a82055a050c0a121cd05161d68446827b1c8c251412d86420b5203ec6910db615f4246831f0d3e0bcc0a4807d011611d423b888b08c210143398e4d021218da049c2b90126005c0bb918882231a4415c91671f1220ac70340fda882522413094190552036418840fb827a227a07bc3b708cd02be38380af118e1d24375943c815f218405740df8e0624cc72640cd819a2b7c3448b5c81ab1a043418b02819b1a043418ada817b1d6454c40af8442229204bc30f067502563a1800900022ab43a18009071226e2047c5452801015635885f70ed62a4c016c92f270d002e08387150446207c48285c90f910026004800b00aa00b438a8d751c7100b602a802d001602540048739015e088c0478563017a0acc04b881e8197021498040978e2a2202047d5750011015604a8715001601546ba8009017a0acc40f8265287d015604a8739001255d401685630016000438a80bd020e04341598929019620e426e9133015e0904207829d2b6a4b1a016c00b0b820252015c7390259002e057809500120ef400087150056501ca649405019a0afc0b8921d111221f43ee881f0f42037ca0283d30e72002c72094228057025400480af00560ef439c80010e2a02f4083810d005a164434790db012e088c0478e39120a015204bc739215603043c2836e805b) (q (ReplayFast.packedGroup 6 0x27e07d8061801a4e9c02f87430142027c9a794eb02c625e45a3956b098a231c4308941246a2cfc09f810f00c253e4a88409f814200349d38687000a1d0ca84805f0e12027c29d81b9080a1094114822f0e721cf4a888a450eaa44841d780b592f2151c5a3409f801a4e9c02f874302c625e45a3956b118e250459f83b9021e544404f94ae814302849a78575295d028600287432a1206e420f963d0aee52ba043c7430cc216f4a884005801a017c3a181ed016a00149c287f90afe4e9c3438087269e339c0b08d8b12f1021e00681ed0e7e180438984d3010e14ec885801b014210940259190810f00349d386870e861fe42bf938500be5714105802a800b07b43a19509001a017c0ba934f19ce21442bd963d02a60e9cb16868f02ae501476183d3056a532415f94af148a131c93386e7010e001408d80be82af07b43a1951102ae52ba0a9c00d274e1a1c3a1950900be1984ae29511041628c45228153091d05d607d80b482c71a1c1d781e482af166c7cc41178afa0426885963c81f7163c975918d082a109408481d2816b07b4006805f0e860a6c07d938503e21fe42bf93a70d0e571410c8979016a076c6a140fb801a03ec087962d053607b402f93a70d0e0da4a5785732b8a086405a410f8e720ee443d40fb83da1d0ca88805f053603ec21a8f9881f707b42b994ae81ef4ebc0c940f1953a14fc54f40158e860024000800d00be18043a488c701e2180c00a40f1953a070c5038aad0eaa2b4200ac0150e12082c1098f8315ce0ac450640ef8c02146a067c82b23b502ae5158af117fe517c16a4015ab8a0514178400d802a12bc0064015819e00541dd835304464afc02582970e7e02ac000871501e203ae0d581071061033e00a800128ca005404a80ab001a0eec1a9822304164afc000871500be03ac39e804b0d2217dca8280270bc6033a075c6850e3253bc42782850bda272c1c48aba819f1cf448488808157003400a809d87760d4c044c223257e012c0e7407d8e7a2202006c691002a0eec1a98223257e1d0c0069575020e29a403e8f53013a06a203ec015012a017c3a1871507760d4c95f804b0c6e515406e925b118a3cfc38c820b0002519412b884f04fa016e34f8adc801b00541dd835304464afc02580010e2a0034028811701de07e40d5825a80a3088c1dd818719a1003600a8001006e025438c875507760d4c11192bf009603e43a180090e2a017ca3286850b0a01444a39189001a386c0d5400d8e8603740d6800c80a3005400080370d0a02541dd83530446082c95f804b0e2a017c668888b114e17f42ed8105050a496c2f688cf184e30f44d98887011d00ae885801a802b1d0ca84802b141e00542578a4500a24d3c00a87432a1212e40d8867f00561c6c2f6805f2c7a043c2c0884f0ff2006c2a6820b046254443aa817480a300543a19509097206c401585570e7e23ec26995110602082c14880fa802b00ac3a19509002a0984a54897b2afe04bc4848077151500560f6805f0e862914028934f10a215242bd963d096206c40d087430ff2017c93388c7269e00ac00a867f02c60b9c0b0951108ce2cfa028ca4503da00ac3a195090aa6442c02d807d00a20cbc11482592045016e3a1802b221658f42be86850aa6134c38d85ed2a1209cc161805f0ff2006c105821d0456471417f888d112a224c44785951e7e217444388cd11621d242a7805b036201d4a8887551f76391c1e09161254d01d6116827880b715f403a86db091a174c35186a503aa23d4803402b8e8600ac02f84b90362016c9a794ef00de19fc2c0818c80b71d0ca84805b0e7a08bc015855d01120144114408980b600ac3a1950929521cf411782610aba12bc00d822b00ee222c9cc80eb259d016e6f6802b0e86017c02d934f29de01e6427806f895e58f202dc02b097206c433f8a450bda017c03784af00b6006c105828480df00ac2ae874300f2542202dc02b0e8612e40d8867f0bda017c3fc84af2c7a006c2c2820b238a223c02d95110eaa07140ab8e4680b706c433f805f01ee071a015c05f03da0a6c037873d0e8654241308ecf036219fca54805b0ac64d3c6a588512c7a02247aa87a30886268451887a900ee00ac48f408983da4d3c2bd829b0e86158c6a681f10ff204640448ea31c0606246f1405b8e86542403780cf0156107c0d8867f03da1fe42bf873d045e0a6c02f805b1462544433083a70511016e02f858d0e861fe42bf9509041608acae2805b074e050495340cfa9521cf41178261077e163c0288027273204240ce40ab83da1d0cb1e857d2a1201bc130873d0536017c3fc801b041608e41b783b1254e0f047618b55027a2d1a044c1f12bbe3a8a037c1ed00be1d0c037934f10a258f425881ed269e15ec14d87430ac635346f681b1046e19fc0f887f90232414475181891c0501be14d87432a12022419784b1148a017c14d9267118e223c2f687432a1258f434292a1050a101410582a5055a006c12c806f08ba033a044c1ed148a017c93388cd0f6e231c44787432a121c240d8867f23da058c1059511053e02ac3fc857f05620224859429f80fa006a14dd42b03d90a4612e832885131d0c3d1869c81e30eec1a982230e2a03c213ec6910b924522138c74300120fa20d5c73f07760d4c11192bf1be607d40d588b506e5097e2a984d306a6) (ReplayFast.packedGroup 6 0x316c00640c5989e544439087550e12314c3d1867f0d4236ec58d83c105bd01d62b180dd000a00046158c1d00ce180403a873907a6043c00a87a702322c540358d37100d01d639385ed000a0004384951100ea1a1c57e918922c205741e091e7186d01d63aa807481871c2433f8034807700ec002800117aa006c03380171882079c3ac8c1d189e314c05f8c3700b6152c4db405b983a131c33f85ed00b501d603f8b5280b7016c5a9403b800a005c00d800100ce00ec258807480a7131c2cd87210eb21c2449c8053072a492203ac0050002005c00d8067183a2f5462795110e421d642f68c410e1258f4342840911aa30dc26393ab0f5e261a01dcc4f2a221c843848c530cfe1a846c48b1a8037006c01d8eed000201d408480050002005c03a8c4f2a221c8400d8c410d0a1cfc0028709186e24e41e0919506de04c412e869480eb0004a88803b0036001400b8c4f18820314615809f0b421c843aa8001000a1c2434288d5114a1e944398883078201d43fc905d2b1901d604789b68077006c01d8075000200ec885963d0d0a154c00d8005002e313ca8887210e7e031462087090d1630dc2cd893916360f0434f80cf14ba0cbc19584ad0d2a081c09880c2819f154c269941d14c610548ca812f03a500ee01d81e7003500ee000801b018a00ec342809f896258f201dc0012a2200146208c2b0b4206bc38489b70a8a41da00dc0050002005c627870918a619fc05f803b019e4fb404f951103f60f4c00d8415084a465412c812f004d033e01d80050002005c05f8c530cfe1c240678b5317aa313c3ac85ed0fda1d9472384050fde0d3497587f903223ef461b40cf800a000408b8c4080770014000801718a619fc3898c410e1200ec9f680cf2a221ce41e983712a7a0e841d2876b26de21540e5866d103100ee0028001002e02fc629867f09be31041398709018a26dc491892716a630ac5ea8c4f0a8a4bbc0aa87590bda1fb43db88831c8e00ec10c851f2b161b6c24681df03ae167c7ea40cf985600d462740c5800a4fb205fc24718a5005e50780c704c21cf400080050e12314c33f80171d864ce49cc952d2a220f040798755017e019c46a8f3f018a033c5b68b74819f30749c78c2a818b27c43bf89dc817f1c4c0fc4017800a00045a98005002e019c629867f136e30746158bd50eb24e3a00bc73d045e1c4c00b888b03f1005e130873d002e54b205ac7552aa9028658b87c4813f1d543509230810f17b4073403b8c9617b4393867f1c8e00ec108834505ea132c0b240358e4e1a8401a407f898a33ac4034061a04a182202dce47069a122a02bd355168900d62d08b1a80571d5c61b402199161024660401b8e7208ca00ac3d322c1003657e821916a50016006805f000a000404a802b006e00541c48a7b03861a1c00d8a9d0b0606ca00dc00500421c5400d873f09a61aa491e810b1061006e0068005000200541c48a7b0d0e00ac0e18037012a1c643aa805f153e151c8288579154100560028001005600dc01085cb012a1c643aa800d00be1c24300896311f223d44a68db10d0e084c00a801b12ee26a41da8583133e19847bf8e4709c6138437b80c51359006e2a88405006a3dfa00ac00d12c61a1c0008037012a1c643a1801b29d6005200dc9630002253410986871b621d5402f86010b0e015c29d801b04863314855952d0e02462c3a78405133a37ba02bc9630d0e1c643aa805f006a414200dc4af003500ae0108005012a0004006805f0c0255d489891c904162fdc12180f90096207c95d90ab0402016c39f836f06e60f04098802b07122a74550854d00ad00ae04a800112c626a44d68575098e015c01588e709ca1a7c25c894d136a57541128b6080570004447886100560824a3284b3019d016e006805f0e8653aca96925b0e7a231c447802b07122a7454f8aa70bda10da015c963129a4b9c4d94021800a02543aa8001001a017c010802b006e016c463925b00c2339c4b189af129a36c426986870afe084c72385eb0bb501861c4854f1545016e384805b071229ec6418aa280b71c244b18c83135d00ae010873f000a0254000800d00be1804aba9131239203e402590ab06de0f04673925b11c6231c722886107122a7491b8aa08043001404a87550002003402f8709020a496c46388cf110e008401b802b0d0e52f4a35402b95e62bd404789628043001404a805f0002041492d88c51e7e231c430888f001a1804aba91312392082c5fb824301f2012c40f92bb21560804a96873d01ee00848ed825500b5008606b8127238a0e244d94005801a017c300800500c2021c04f8021274e12bc343934f0e861fe49c28601003658f410590ad211201fc2048d311efd0086354923d022a0084122802a813f1d0c3fc85850b0658f4885934e810f1d0c03087f9001a4e14002805f274e1a1c043809f269e53ac0b08979168e03fc0ca8148813f00349d38687270a017c384809f295e1d5c45f8fa11122070405a409f801a4e9c343938500be058c5a3871d041d021e3a180610ff215e4a57407980be41443ab897e80cb01949cc4061800a003402f87430e12162c9d3868700c2027c9a780a100f214ec2a68a2312f254441d782190eaa22fc7238f7f1f421bdc271834e80f3028404f934f00c200349d38687000a017c3a180872c5a2224a88871900f1))) (q (ReplayFast.packedGroup 6 0x15ec26287230b42032202ec7330ac20172073c0bd257e0eec02b822306a502fe5a283831351017602e80f7017d017605f80e700ba4afc1dd83530096088c445957524be4f0a073c0e7001a01fa07dc0fb1541039e39980e70ea103ee5a48383135903be1c189a681cf02fc2bd800d0abe2a745a283831b4901de03b8a06818719fc06140bf8e66003405f805d257e0eec1a98223282a5124065805681af2ab48dd8a9e81971ccc3a687690ece46cc1dd8353046a4afc38785f709321c1436595051c72002c1ff84c1011a02b40be80ca819f0d4c0f881f506e60a7440740bfa82a0174399800d0c0246cc03f87f7017e2d140678f950125033e3848751289214ec5a384c50e4616844bc80c5019303240a78143249a470a064c4c50ba23ecc442813f292503163aa936b029e201a061c6590e421a840f488b30dae0a1c06440bf81860e0c4d48f9507060854006873323661fd432c807f0c021fdc04980bf0ea2512429d89ab098a16842fb80c522c202341e08461259249544d640c58b421d5438492d720ed030e006807f0e6646cc30087f7153a4e343cb80930eaa512454f894d02024e3c8dd86b907824582026c349009902fe10a8383060226ca049caad2a062d52043c9b307062d3a02ec05d282a1ccc8d98087001a024a05ec08b00b60d5c054c243013f54b445a895106e202e409a40938e661d4439986010ab6022cb058976811744c48e4810d020e42aca964087801a01fc300823f066a1fd47ca8087010a19641908eb6810f34a453d8aad129a2a1c54e86870eaa0c4a042d39115b101fe5518b4b070626ba03bc93b0706285203ac5d70b9e5784aee406f8eaa02f202ec20b0e660034077960b06a5016e16c805780ae54ac98b952c80af0dc41b780a9103900f62cd8ac2802b3ad41498d72801b0014000800d002a46d499793eb00ae2f541978697090e45848c482b9010a0f4402d81e0802b00340008005007a4cbc9f5805717aa458400a9189079e016c088832d1051015e1d48b52807b00f4006876100021a4402b916123120ae400a83c1079e005c703805b1bb24c7c672821f00ba192c988820b11d6494c93d405d85721a440008e0700b64c7cadb8ce480b717f40b8863700ee022c10b405780ba015c1e08001001a33f401e805b002e0004006935107824b5c67e806f0c961a84adb820b05220f8c80880bb039243b40cf405b800200349a883492b6e349c00bca0f002d015e02e93390002003467e805b00de4d44a0a944900ae01340008cfd26a201bc35087210c9617b43b080050e120f743ae838d167e2d1c1c9889c80df00045a7405b801a0d2402d805d8f2e4e3202dc3a917ae013499c8d26809b1d8432591c50d42223c45886d4807b1c3c00680012c5a256c01e834900b60f041e9804d0002506c399864b26221c8435088e9113651fca2481b50a762d1c5a4824910e1016e000962d0e660e9c1d08371289254f201ec0012c5a1ccc387803d07a6506c180804d9a4a09847b58017273217dc290403d800258b49c28733074e4ce41d083711a4a05c4180838f283500ee01d814f093d00ee6ef81431bd100ce2df82531e5500ae6118c15271e2d2a006c00d1f2a0034a24800d117a00ac26f800d236a0004384801728fe14ec019803b0bda00f433f804d0eaa1c8402d8b4b184603dc03f405b8d421c8433f87090af6030c58d859b1841013629d803d0cfe310c2bd8c2d16aa2a249c7403d98aa1c8461f857b18522d4426285a124ca217c430886b1106561a01dc70918a230f43aa857b189a19fc45f8863184e4bb45a74033936626d401989af0d421c8433f87090af6274c58d40338cfe17b4384898913e6277c2bd872700fe1d5c4f4402b801a22f400691b5002e51fc2af8c19183e03dc60d8c110186305200bc7330e1e0132006c0050002005c006802b006630740cc8093189e02fc2f68c37098e15d448585bd0b12016a019c00d000a005c60e802b09720004a8880050002314c33f8755141e313c05f8721186e131c2ba808716a500ae01584b9001900ae00280010056313c05f8017183a003461b85750eae1c2402e806e803754443508c370e46006a015c0050002314c01586e32a2100ae0028c2b0e4617dc130873d0cfe005c60e87090c821a7c61b801b8b4615d458d4017801a12e400680170aa2101400088fb2a220014629801b189e02fc39086a10c12223479f8897262206d41e085188037283c00bc713001a006c00b87390f361ec41e9885506e254f440c866d0749005e00684b9001a006c0158005185600140008c4f2a221c8c00680170e9600ca015c73d04c24ce49cc8ec707a200f200dc005001a006c0158091000254446158c4f0e4e30dc2d184b9006754443848c530cfe1a8458d402b8dc600140008c2b2a221c8c130873d00362f543ac8709018e17dc6298c370cfe22fc2d184c926ba21bc58d83c10d3e0db408f86488037003400bc001000a30dc2bc85770ff258f420f81b8801b001400b8c4f003600ec03a873f00ce310400683d30e7e00140008c4f0c0200543d3806b15fa314c05f802b0065016e58a81812c7900ce60e85ed1c8e08644c3805b186d00360009511183a019c6278c41018a00343438afd231245840ae83c1186e00cc82585ae801b0004a888755183a17b40068409013d003600080e30416) (q (ReplayFast.packedGroup 6 0x13a010c7030e2a04c429082da8033042400e8007001a008425c8018804307740d54019800a003402e8109003a001c629867f0c02002401981170e7e2bf40cb80e5066a084c0938d4717ee090c0bc96430ee210e400c8703039a0202003c601001a0424010957501ce1bfc380913123920434083801d0b160ef402e80090e2a001413f8aab00a21a44111813500a6459c0dd93c7000d014e34880531aee431c861904f1201014eaa08a4a80a30ef42c5871504fe0434855804f866a0142010c05d001a001405b8021003a042402e80090e2a00340028601009e0eec3488353041608d411180570dfe2614029820d03ee07d46f9814506da0f047e5818f1fe20f8c05d846f21ee19cc8f9869f1aee2b5c5698ab50d0a080a029c10907760d4c111800d0d222614105801d00ba00240028c53011207d41b683c118ae56dc627404f80420074084805d001a0014300804f06a625dc55587150b0e09fc19a804b215601460928d76809f0014006805d02120074010835109722bf430080e5066a049c1098aaa806712e432940319582052455e4021800a003402e8109257e0d5c30083550ee200740048aab004202f437f84b900330cd400c8241130a0692010c10906ae003430092bf06aa1dcc3b8805d001212e419a8021003300640fe80c11aee21a47f840218482013c02085011aee1c0c4c2401d8212007401883bb06a608d438a82231c36042401883bb06a6088c11a92bf003a0a5c39f8715001a03ac084803107760d4c11192bf003a017408e401d803a042401883bb06a6088c11a92bf00ba1c54006800500ca0a74010856301ba2aac0198299052a361c1718d5100a2207c159807c80a307c40fa89471ad602946b38183129100ce02e8005021200c495f83bb06a6088c00e813f004355d405c401d8066042402e8005027e042401883bb06a64afc010805d000a55d40a080090e1206bc00e80510ebe0442028c20b0d2e0024029868500a23032029c70900d634147234033800a003402e80b6806300cc010810900ba002400680050c0201a45fb80a700aa55d41de91c9103e07fc0fe8e550e7e0dcc098836f00624f1c34a403180ce00c40298fcb066622ac6bb4055804200cc0348005001a01740848601016e033c02a8976819f1efc053c005001a01740848601014e022c39e80b79556193c62740a7801a1804121800500ba042400480cf0c9e313c39e952d2156012cabc80b680d30034010810906a60154006810900ba0024010800506a63e0c89880b70e7e029c3b9876b0ee20e9c1ab806905b2323a053cf8306a60dbc1b9816706660bb2034c00d006601743008005021200240d7922d221650742f593c502d61014555828f01c5014e5638ad7150a2af45698ac5152e1a1c0294033804201740848009001a001430080330e7e01a4aba9131077a47245fb80f9021a207c85592bb06de0f0472a80670336082c57e868701a200c460e8c371f26131c62b8d8902ba4b242b4406980660174084800d000a180405381010f7e25dc1da8afd0d0e01a44db8c41147230745ea8c3701fe0612080c20b00ba00140cb810900120034300810100d225dc1da81af15fa1a1c0a54101841601740028197021200240cd93c915fa1a1c72385eb2459029e01081091f060404084835701f2017400280091f0606bc0cb800d014e01a45558afd0d0e084c068ce470dea17b40aa40a782120d5c18b803380ba04240048005014e55d42b180dd0065029e02e810900120014384819715fa1a1c06881af014d0346084800d0c023e0cabc804b25760342088c75b00d6062a067c1972c361c245638ad702222a140ec8ac10eaa28fa05bc1970e1206bc57e8687014f26dc035cc4118ae30ac0c893c90a8a4daa010c10900ba002438a800d000a02dc39f80cf2aea44c48e481070096314c0108e3909b220c2010c20b0c0242ac12092bb04020084a1f865280431cfc1b9813106de0cd4072860100d61e8c08a95d50d3e0c7436b92c3222a0f8c457815d066e0084053901b186d045639f85211dfe1fec5cd83011731033e02e800d000a05cc05b873f00ba04240028115257e0eec1a98223019e0476004825e822b0034002805d066a03940ab40b98e2a229c50b40b7816e0174006811e816f042402e800502a602e40848115016d033e06789b6822b0eec1a9873d046a4afc38a88a702b615b205cc10900ba0024006800518ae314c55580c3189d02de02e800d000a039419a80b9016e1cf400686010486017400281f12a5a0a74855804b022a0d94008411582121cf402e8009000a0dc4b3082531e0102de300800d0172082c19a800500ba03940358197021200246a3814b0222045405b40b9801a0cd4002805d01ca042405c8357023a019639e8064823b1c544538265142e158c06e8efe817304241a98771001a001402e800901720cd408e921d2a560c641028e068173003402e8005021200247c183530ee20d5c19a80e517aa02e47a7811d9d562aaa05ccef71dca0e5c72b811d227a02e4aad8e0682af07c40c88e8c82ab2e6c2458cba82a755d409fc0dd0ac6002401941358d220a2c4c241278ca63ada08fc00502e5046e3848c7e822f017400680051555045608a857f14f2030c53941159a1e030c6834111958e15fc504410980ba0034a8441018e7a39547a78ece8193) (ReplayFast.packedGroup 6 0x1d442028f950a76024c0058011089a15ec018402b802601fca8491b50fea1ccc023801d00563e543a880930a761684a2588ed110e562c021815f002215ec00a404fa43a54ac1cf4031a65a1a7c05040278e221c0c2f9873f1922009a00bc12f002e0164135401d802600143eb4013800e568401880130fe6001462494490025005e39f955c8027001cad08031002656840034013802646d400b4013800e568400988bd000a1f5200dc61f0e09004e00395a1000a1f54002938d282a1e5c52880050e8630ec612801b188e312c2d0813d00260f0499c8c44803714ec2a2947f13ed001e003804f126a006c9d38007009e0014a6187432a1212fc0d8868300be014410d801d095e4d3c6f6963d0b02014c087877b015e1014355405380be1d24463934f0e864e143fc8161029a01e2027c01b0e86542400294c30fe6001c25c801b274e1d0c027963d0d12544402f8007000a530c028925b118a3cfca8481b1043600749a78a450b024c9433083af29f101463a19509043653ba027c4af000d006e00d8039000d011e54f8b47070626aa021ca9b01de2d0a01cd0272a1100ae0438aa68037006c3f9802a8037006c25c8006803700ac388801b0e7a098407e85ef05ed006e0038091000e409c6158c4f15fa314c3418039183a2d9c9f5801a807300ac10d80068057001c00288bd18910076388802a800f007400395088067066c46a8f3f00861a7c2f8868d064e19d410582af1e95007600e81ed008e00cc1168739009e00e2019c055007211cc003803900a215fc2be803301ed0146003801d008e00e46f6805100ba05b4036805f0ac63534828962d021e4e12028c039003a017c003816d00da014c2b18d4c808f00e40238619000e544401c806700d201443554069803a019c02f81b7168d019e0039511003a00e402380c702da03dc02f816d00da4dcc46388c510d61c643aa83870e0e29144d489ab262613142d09409068e143c31488ba808f011c02ac7f30071011e0039511003a00e4023847300be015202ec2c9019901560d88a450d4250245a34047800e544400e803908e601541c3934d008e26aa02ac755003a017c029c387269a4e9c4d583af0d06378a028c42108462ac2023c54300be16847a085730d42279201cc01d00630014a61401d8072001c5a98031008e1ce4116801d009f1a4c25e81e3095a0882023c031000e00749f586931856544457e87550e461aac615870d0842108cb1e80dd183a019c344935e806300c401cc0070fe6005a018c007003a4fac6298afd0d0600c2019c7f92c7a0086211802080631aac202842301ba30749d58c3680571cf413085ef1301008606f940a803b001c00bc005189100562d080138b9e46f499240079f2a001400387d728920082008c0bf1539001e8da8011000e1ccc9c6876b0ed21d9c0f1870f0be24b7c16487052a0a03d40234007a36a001468881bd000e51240028c4b184a4ce465293dd0e460f043d2870d1699001ea248005236a311c6258c3b037a3444a0a800714a2309401a8c4480231ccc3878011002a17bc3a8874d0ece466492c8017047a004c0948980802f1ccc3a6876724b246642f7870f04c249fca9183f10cb90056a248015187e310c3aa8011270a50545208017005626ba00bc2c901a9005600a87f5003a1a0ca248016803b021453d4017802a01dc2bf87f5012600449c28017003a577c40081db006a26ca00ec0150e660072010c7330e1e4b7c2f886ab047a004c4c0401d80ee4e140f8930b01261d5407d85bf0b3634fcae94015a89200c4008938d0ed607c43998015078200cc00b8119003a0084aee95df23760b240d3403380621ccc008938d0ed600541e0947f270a1c3ca0a8a4100665774aef95e110024d9a019ca41023200541e8853b270a07c401986ab0be2116c40c892a806716fc7308eef1a82490a018d44900224e343b387330e1e17c403d8980804316fc6f481230d06505c57f401d92ba1a0c08140178be251fc9c687670016185a008c0050fae30ec00b81bd270a51240028a2503e2505408c88f11a6a004200ac8770741004600288f108560464003947f0a7637ac2189242801b00bc30e400b8e661c3c2788704800f1c2c3868b62800b00740848715001a1804003800b000a0044a528e3880234724086810722621cf438a8bf7048242ac9cc836f02621cf42d5852711b20c7444f40058016001c00e8109000a4afc1dd8353046a088c14b809d03ea05a2002c00b000e00740848907002a0034084860112ee10e4002805d00120ed43b9876b0bee176c010852d232a02cc14e901100210056300800d02120074003800b120e0d5c16c800500ba25dc57e8715294a0ed43b9876b0e7a00242fb85db070a36445558021042630748ca84af066630342048014803325640188a088017001c39e801d02121c5400686010bee2604382826704ca006489883bd2392162c045881f00161a442e4827d049a023436182dd03d6169446b4019800e042438a873d0bee2604132801d003200cc95f83bb1a1900ce300800d02120074003873d0e2a17dc4c0826500321c144bb8771076a3d3c33c85c9159e1c543828f7106ad006638a85f70e0a222c26b8113007218ea003c109003244c48e4810d020e00742c583bd001a001c39f805d0e2a001413f883109b20a5c5558e3903fa)))) (q (q (ReplayFast.packedGroup 6 0x15142d080350da241ec3ce9181008a0e9c06493e71702163c27b85bf03e22dec0a8803a808b21d42d087230a8a141438487770eaa229408d80831eaa07c450e81db011e2e142df91bf110a132413793f71d4a0c2443784650a1d00d60168043006a005c7b5802d007215143848043000a2e3433f80530abe2e0201ac709000a01145c68b8b0cfe013401a4045808e011400080051679011e0028b8d01862e2a022c005151d00b600b8f95008d00860218039000a005c7ca802d008e011420d802111de2e0459e854b00a22e0c2d0872325da015c43081432421011e0028b90808b011c0168005008a1c2c3868b812aea2cf2023c00516fd011600b804300720014022814302b201540238005167a005c2d0872300ae05dc5c04057a8de4bb202ac005007201140ac802d00864a0caba8ae117021a240288b8300a703240624051a892005a022c045009f005c0028047a8922e0a022c017008600e400285450b421c8c2e88883110a218443781771702094491a402d802e05dc16480171f2a010c01c800516fe2e0450e8b910e1603fc0ed8755005a4a0c59e95a1285d00b650e8daf005a2b82021c573000a2e1201fc005171100e6002898a806322f400b401d800a00c200bc01d002d00de76a8d76803f0ed400f800a80670f7c7e78f82806350bc4bc402f8e1219fc46a402d8d124e02015cf3327f61f4200ec001003900a640a83c8804f1a843928f3f112e4c441ae81b4804b537c04b402385060a646bc401b8036007600281be803707440028159029e036c7f8803f027637dc2ad8019827204dc056911a802f00149e5401380c24c92008c53d0b4215ec26287c529a2239c4768861110e516491a400d92c60c844da400b81c20c3c9744007951e048454f40058016003400380050bde2394ae5400b800e0014006800b0022000402580128017001c0068005000200441a991310ee6583c16c800b064d004e113802711c90046000871506ae089c11d802702550016006800700020014a24801280133e54004400d802e0044006943b0aca1aaa00bc00d0e7a001c1aa876b0e9a002400383550ee61dac3b8801106ae089cabc800d0bde1cf438a898104ce005c92c842700364044a8f8c94802f001c1ab871506aa003400885ef0e7a260414e876b0e9a390c11d822711161dc48e492830686158c06e81f1266e4964844842701e603d40148d61159a07ba008c00d000e00040028013299a001c008800d0e7a00040458005002655d40654011800a001c00080131f2a001400380010026003439e801101f2005c60b902708561d4429d8cc309ce218444180751875005e006800700ca099405c4011800a001c0008013001a1cf400e400d800e000400691312392041c04f8011044e1a342139308801b001c0008017250600ac004801901f2003411d80230062017c2ea802501d2042c01787bd080a00b425c8104805b4dec538802c804b005c003800d00324a0c015820b004600c4012800126f600242ea805f0e0e03e401982710eaa03c40d18485015614fc579812d145900ce9bd802d0e92231c4308254804b00ac00380090062005c941800d0046422400c83510476089c1058001039e51943d1868d00be0004082809524b6231479f8755006e015c38386fd09ee0094027936900e20abc1e080a31cf100c60118007002e003411d8019005600249418197006203a40858afd03363074606870b136e1a2425c806a8063001c00b92830056008c006908900320d4411d8227041600c41b180012506039419a8009008a065c4a38afd0086307460683a30e160abc7a58755013234aa018c00101ca0cd40048045032e03e40e7842315fa07c49e28cab006616fc1298d44805b4dec6d4894f0cc2307a012c5bf03e21d5401b858505e205ec13a89530d120fd2011c0170032001c2108699000200bc30b400d8032001c00b800d000256fc02d400d86a61dc40008423001900660118007002e0d5c11d82270056009401884b906ae55e40049283000200e404a84af0eaa53aca3282f1005a00643408689071225c201cc20b095e010a018c88b067100960118007002e00ac01c84b900621bfc1aa877106ae089c941957900120004012861680872bf40d780e5181a307438582d51471009619a86ff0a76108422d8019130a35da00cc2f100de00940168018806317c401840398046001c00b83570476089c0e7402d80be00dc13a858528c9008e00383550ed61dc400b83570476089cabc802b00124a0c00080390ac6037401186ff0086185c2108427008e323c22c802d1aed011e84480dd0ac60cd4023805106da35f47e58ff080a3205c4a8404781ba158c0f88047128a017c51c4047866a03742b181f12a7a0dac52080471afa431c56680371471011e1788aab155229ec037868304e9008e1ab823b2af2000404f80310046184c9308ff1053a02c2021c1f12c362aac02f8ea2806300041ab809f0e2a00c201cc3570476089c21188fc8057005c003802b00021ccc0bb805a8063260445a801a80571ccc003801dac160d5200bc007002300040028011002707cc624401180021c5439980e70022015c085809f2a5a0d4c102876b0f261c12008c00106ae4afc0544007800e004c01c400b802e109a003c0132a125124003801d0d36004ca84807f008e1ccc01585ef24b2) (q (ReplayFast.packedGroup 5 0xfc00e803325d2007c016802106fa003c4b1800d1d663b8c1468dc5218e361200fc03f001600b413980051f9a00bc1a9401d80420df4015800912f1002e016802104e6002c141827b06ba007400f83351ded007e016800b050609dc010835d003a007c1b0827b04e600140118d771c4657b4012823d001255e41ef402580160a0c13d802106c2008c71181c9000a04ca011c02d003a09cc19a401f84e63aac1278ebb061e3f1200ec02100160d7413b8283005a09cc00e8eab049e3aec18792c4803b00841be802b12f20084005836104f60a0c13980050776007400f83551aee57b4711401d8042002c1ae827b0506008c7c78ef680170074031800a803b00841be802b12f2002400e8d8100420df41398005004a57b4abc83df001e3b42012c009003a36040108273000a00a41ef94df21963e0a00ec00b002e00841be802b12f23e54147802d004209cc002801d1f063aac1ef80d9066a0fb41dd88ab06b10076020827300e5002e1398d711aee009400e8023005a00841be802b04e60cd44bc82d705c20014005800e804b35dc6b8802106fe00ac1398005004a007c5a940259aee00b413980051f2a0092016c01700420df401b89b1271226cc327803f001226e43ce8005006200b47b2874d0dfe1cc44d585a1008a0ed40dd892f01c1007e00483df29be007a01bc693006200841be8273000a005c1bb89af27121e743a68f951daa4a0c37f873113721ef44d584590b4200dca9d9061027253642e38e1e807f00ac0018978805f0eec19a402b84e6010a00ec00900060072008cb4b00122b22001c017000641ec2af803500420de400b800323661cb45aa8731168e16842e58b4501ee13140234003806a00841bc801716a200bca248f95007e2d1c5aa80110d3e1a845a785f700061cbc31f8461169210bc0154011806a00841bc80171f2a2d54a248b470b42048401f802f29a20044261925f168900be0108379002e00bca248b46805f00841bc8017005e3e545aa402f806a00841bc85cb16b2168402384c91691009eae183490eaa009c01740478a8a49f2022c001129a092c022816f0ee23b52022cedf01360c140144043800a50ba01fc53b00420de400b9403006a15145a3837d0077000454f40238046363c1408ed08073157c00b403580620014a13802d00622d2a016c031135e00040108031291d00860188005170e00e40028043004200b43aa803f0e1200d40278ae10a8a1c8c2d0868700a62e0401d9575143a36bc1e3403b800a2b8434385450e122cf46e082192772490c3b2886d0286053c412939d0a2100d602780170e1e00b43bb8021008600e401880050a0a) (ReplayFast.packedGroup 4 0xc400580230002157c01280d7001d0066004800707be55e47c194df0016000401b894d005e432c0524007800e002c0118001129a576c00c803a800f002c0008007129900460058aac800f002c0008007004600c400080110036383c83c90c31ada07c2008c0230062002c00481471c9649bc9048e270022007a011c0050012000401180170782002400092e9076a57bc02081510ab6007c0108031001216fc01e4041802e3e0cabc804b07824ba40ff92dd01da010421388ff16de3d92020c3c103764ba201fcf65002d00f670f800b002100be410802e803300f400c891b009100f60bf90c3027500eeaed8356802300240008011007a2afa008c0010686165c2d18010806f55e41da8d1480673dac00b401d803a1dfa015c405005500be004802e805714f4015402f876a553a016c003136900ae2bd80a0805326ac005803b000500960058aa28047002c2ce401f803e000c4d6401f8002002c550401d86be51b2007c00f000626a2007c00100162a72006cf95002d002e006800b001e005a005c03f001609cc00295af06a5003e002800b007e00340b782732bde0c6c131835506a6012c0078f6b0bde4cb47d5844d16dd003e1398eeb048100363b88273000a002caf7800d04da09a418d8eda801b00fc1dd800b03fa09cc002800b2bde))) (q (ReplayFast.packedGroup 3 0x1fc0158616804b002c553401d8002005c004802902da0064007853d00fd006e543800b151e009c553401380162a92008c00900360042004c0310026137c07b8023003600cc000801d098a000c0168035137214f4004401d80a200a2009c00100060054380803f0ed200c4028801d0066008c00d800f09f610147778003005a26c44d980131371007600e8015007e008c01980190dfe1d9c30b8e872c2a177a00bd403002d008e83d8016803b51fc00b401b9ec6005a00cc753002d00563a880168013001400380151715001e00385a101a5001e4358f3f0b420072000c005002e512400c80170012001c1ef957901f2) (q (ReplayFast.packedGroup 2 0xa400784c5000d001600c80230066001400b801100120004005802914f6009403f8d2915521a0c2d087ad002605b400e80f70ffe02d2002c005004600040048033004a002c0088aa90d420054009801900fe006c2b9801e80370094325800b003500560008017001200a4008816d0d36005400c800f0dfe) (ReplayFast.packedGroup 0 0x8003000a00e401880f7006a001401c8051001a26e4002853b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37967 : (runProg 6 (evenMask 217) (s37967,get4 s37967 0) p37967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h104 h109 h116 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4901 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7167,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨(R u28 Z978 28),Z5068,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R u62 Z2786 62),Z7427,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z456,Z4082,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z5840,Z2187,Z2187⟩,⟨(R u121 Z2956 121),(R Z7730 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R Z4792 u76 76),Z653,Z653⟩,⟨(R u28 Z1404 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2365 62),(R Z6816 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4959,Z894,Z894⟩,⟨(R u100 Z1750 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,(R Z7225 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3799,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1008,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1008,Z1008⟩,⟨(R u71 Z2022 71),(R Z5765 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2830,Z7483,Z2830,Z2830⟩⟩,⟨⟨Z503,(R (R Z4451 u32 32) u96 96),Z503,Z503⟩,⟨Z1195,(R Z5286 u109 109),Z1195,Z1195⟩,⟨Z2225,Z5868,Z2225,Z2225⟩,⟨(R u57 Z3029 57),Z7829,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z703,(R Z4816 u76 76),Z703,Z703⟩,⟨(R (R Z1496 u89 89) u125 125),Z5471,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2407,Z6888,Z2407,Z2407⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z5005,Z913,Z913⟩,⟨(R u100 Z1794 100),(R (R Z5636 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u116 116),Z7304,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨(R Z1070 u69 69),Z5163,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2080 104),Z5788,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2862 117),(R Z7576 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z551,(R Z4744 u76 76),Z551,Z551⟩,⟨(R u57 Z1248 57),Z5330,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z6339,Z2246,Z2246⟩,Z3069⟩,⟨⟨(R u71 Z740 71),(R Z4857 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R Z2449 u109 109),(R Z6957 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,(R Z5034 u109 109),Z952,Z952⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨(R Z2690 u36 36),Z7374,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3879,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1113,(R (R Z5209 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2138,Z5816,Z2138,Z2138⟩,⟨(R u104 Z2920 104),Z7631,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z605,(R Z4770 u76 76),Z605,Z605⟩,⟨(R u28 Z1349 28),Z5375,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2285 100),Z6760,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z779 u32 32),(R (R Z4876 u76 76) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1602 u96 96),(R Z5543 u109 109),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u104 Z2489 104),Z7059,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u89 89),Z4919,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1729,(R (R Z5603 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2581,Z7179,Z2581,Z2581⟩⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,⟨Z982,Z5078,Z982,Z982⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),Z7440,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,(R (R Z4262 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1149 7),Z5265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z5846,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7778,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z664,(R Z4798 u76 76),Z664,Z664⟩,⟨(R u28 Z1414 28),(R (R Z5437 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2388 126),(R Z6837 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3255⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z901,(R (R Z4980 u32 32) u96 96),Z901,Z901⟩,⟨Z1755,(R (R Z5622 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2625,(R Z7263 u116 116),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5124 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u104 Z2059 104),Z5769,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2848 u53 53),(R Z7488 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z518,(R (R Z4466 u32 32) u96 96),Z518,Z518⟩,⟨Z1209,Z5295,Z1209,Z1209⟩,⟨Z2233,Z6043,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z7839,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1507 62),Z5479,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2418,Z6893,Z2418,Z2418⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨Z1817,(R (R Z5641 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2665,Z7328,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),Z3860,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z5177,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5794 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2866 117),Z7597,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z555,(R Z4749 u76 76),Z555,Z555⟩,⟨(R u28 Z1299 28),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2254,Z6691,Z2254,Z2254⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4862 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1576 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2453 u109 109),Z7001,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3715,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z964,Z5040,Z964,Z964⟩,⟨(R u117 Z1900 117),Z5718,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),Z7384,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,Z5229,Z1123,Z1123⟩,⟨Z2160,(R Z5821 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2936 57),(R Z7658 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z621,(R Z4775 u76 76),Z621,Z621⟩,⟨Z1386,(R Z5382 u109 109),Z1386,Z1386⟩,⟨Z2318,Z6784,Z2318,Z2318⟩,(R u126 Z3202 126)⟩,⟨⟨Z788,(R (R Z4882 u76 76) u109 109),Z788,Z788⟩,⟨Z1659,(R Z5564 u109 109),Z1659,Z1659⟩,⟨Z2503,Z7079,Z2503,Z2503⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4931,Z873,Z873⟩,⟨(R Z1736 u36 36),(R (R Z5608 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2593,Z7195,Z2593,Z2593⟩⟩,⟨⟨(R Z294 u69 69),Z3778,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z986,Z5093,Z986,Z986⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5755,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7454,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z485,(R (R Z4426 u32 32) u96 96),Z485,Z485⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7791,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z679,(R Z4804 u76 76),Z679,Z679⟩,⟨Z1447,(R (R Z5442 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6868,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R (R Z4984 u32 32) u96 96),Z905,Z905⟩,⟨Z1779,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1779,Z1779⟩,⟨Z2651,(R Z7288 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z5141,Z1044,Z1044⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5774,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u117 Z2852 117),(R Z7510 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z538,Z4619,Z538,Z538⟩,⟨Z1227,Z5301,Z1227,Z1227⟩,⟨Z2237,Z6071,Z2237,Z2237⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1519 62),Z5494,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2432,Z6898,Z2432,Z2432⟩,Z3325⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,⟨Z941,Z5015,Z941,Z941⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5646 u32 32) u96 96),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2671,(R Z7341 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1098,Z5184,Z1098,Z1098⟩,⟨(R u57 Z2102 57),Z5800,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z7603 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u28 Z560 28),(R Z4759 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1331,(R (R Z5349 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2269,Z6727,Z2269,Z2269⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z758,(R Z4867 u76 76),Z758,Z758⟩,⟨Z1591,(R (R Z5516 u32 32) u96 96),Z1591,Z1591⟩,⟨(R Z2477 u64 64),Z7031,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3722,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨Z1924,(R Z5727 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2764 117),(R Z7395 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,(R (R Z5237 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2164,(R Z5826 u109 109),Z2164,Z2164⟩,⟨(R u57 Z2942 57),(R Z7683 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z631,(R Z4781 u76 76),Z631,Z631⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5390 u109 109),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2348,Z6793,Z2348,Z2348⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4887 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4946,Z882,Z882⟩,⟨Z1743,(R (R Z5612 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2608 u116 116),Z7202,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z990 28),Z5114,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2016 71),Z5760,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),Z7464,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4434 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u71 Z1172 71),Z5280,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z5861,Z2220,Z2220⟩,⟨(R u57 Z3019 57),Z7804,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z699,(R Z4810 u76 76),Z699,Z699⟩,⟨Z1470,(R Z5465 u109 109),Z1470,Z1470⟩,⟨Z2403,Z6884,Z2403,Z2403⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R Z4989 u32 32) u96 96),Z909,Z909⟩,⟨(R Z1789 u36 36),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,Z7298,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1058 117),Z5150,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5780,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2856,Z7535,Z2856,Z2856⟩⟩,⟨⟨(R Z544 u76 76),(R Z4737 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1232 u96 96),Z5311,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2241,Z6175,Z2241,Z2241⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z5500,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,Z6928,Z2437,Z2437⟩,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3672,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z5020,Z945,Z945⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5709 u109 109),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2679,Z7366,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1106,(R (R Z5195 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u121 Z2123 121),Z5809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7616 u116 116),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4766 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1340 u92 92),(R Z5365 u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2274,Z6744,Z2274,Z2274⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z769,(R Z4871 u76 76),Z769,Z769⟩,⟨Z1597,Z5532,Z1597,Z1597⟩,⟨(R u104 Z2482 104),Z7038,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,Z5056,Z974,Z974⟩,⟨(R u104 Z1951 104),Z5736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7416,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z440,(R (R (R Z3999 u32 32) u76 76) u96 96),Z440,Z440⟩,⟨(R u7 Z1135 7),(R (R Z5242 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5831 u109 109),Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z7708,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z4786 u32 32) u76 76) u96 96),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1397 28),Z5409,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2358 62),Z6809,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3231⟩,⟨⟨(R u1 Z817 1),(R Z4893 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5584,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7143 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4902 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1706,Z1706⟩,⟨Z2567,(R Z7168 u116 116),Z2567,Z2567⟩⟩,⟨⟨Z270,Z3759,Z270,Z270⟩,⟨(R u28 Z979 28),Z5070,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,Z5744,Z1977,Z1977⟩,⟨(R u62 Z2787 62),Z7430,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z459,(R (R Z4138 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z5841,Z2188,Z2188⟩,⟨(R u121 Z2961 121),Z7772,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R Z4793 u76 76),Z654,Z654⟩,⟨(R u28 Z1408 28),(R (R Z5434 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2367 62),Z6817,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R Z4966 u32 32) u96 96),Z895,Z895⟩,⟨(R u100 Z1752 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,(R Z7246 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3800,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1017 u92 92),(R (R Z5120 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),(R Z5766 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2831,(R Z7484 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z514,(R (R Z4461 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1203 u32 32),(R Z5289 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,Z5872,Z2226,Z2226⟩,⟨(R u57 Z3030 57),(R Z7830 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z704,(R (R Z4818 u76 76) u109 109),Z704,Z704⟩,⟨(R (R Z1498 u89 89) u125 125),Z5472,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,Z5006,Z914,Z914⟩,⟨(R u100 Z1797 100),(R (R Z5637 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2662 u116 116),(R Z7305 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5164,Z1076,Z1076⟩,⟨Z2083,(R Z5790 u109 109),Z2083,Z2083⟩,⟨(R u117 Z2863 117),Z7579,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4745 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1288,(R (R Z5341 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2248,(R Z6343 u116 116),Z2248,Z2248⟩,Z3071⟩,⟨⟨(R u71 Z742 71),(R Z4859 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨(R Z2450 u109 109),(R Z6980 u116 116),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z956,Z5036,Z956,Z956⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨(R Z2691 u36 36),Z7379,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨Z2151,(R Z5817 u109 109),Z2151,Z2151⟩,⟨(R u104 Z2924 104),Z7634,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z609,(R (R (R Z4771 u32 32) u76 76) u96 96),Z609,Z609⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R Z2291 u76 76),Z6761,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u62 Z3193 62)⟩,⟨⟨Z780,(R (R Z4877 u76 76) u109 109),Z780,Z780⟩,⟨(R Z1603 u96 96),(R Z5551 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u104 Z2491 104),Z7064,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z4921,Z864,Z864⟩,⟨Z1731,(R (R Z5605 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2582,Z7184,Z2582,Z2582⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨Z983,Z5083,Z983,Z983⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7441,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7779,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z675,(R (R (R Z4800 u32 32) u76 76) u96 96),Z675,Z675⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5438 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u126 Z2390 126),Z6852,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3586,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,(R (R Z4981 u32 32) u96 96),Z902,Z902⟩,⟨Z1758,(R (R Z5623 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2632,Z7268,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3824,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5125 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5771,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2849 u53 53),Z7490,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨Z1215,Z5296,Z1215,Z1215⟩,⟨Z2234,Z6059,Z2234,Z2234⟩,⟨(R u57 Z3034 57),(R Z7849 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1509 62),Z5480,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2425,Z6894,Z2425,Z2425⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5011,Z926,Z926⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5642 u32 32) u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2667,Z7329,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5178,Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5796,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2868,Z7598,Z2868,Z2868⟩⟩,⟨⟨(R u28 Z556 28),(R Z4754 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1300 28),(R (R Z5345 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2255,(R Z6694 u116 116),Z2255,Z2255⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z749 71),(R Z4863 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u32 32),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z7005,Z2454,Z2454⟩,Z3382⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3716,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z966,Z5042,Z966,Z966⟩,⟨(R u117 Z1903 117),Z5722,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z7392,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,Z5232,Z1124,Z1124⟩,⟨Z2161,(R Z5822 u109 109),Z2161,Z2161⟩,⟨(R u57 Z2938 57),Z7669,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z625,(R (R Z4776 u76 76) u109 109),Z625,Z625⟩,⟨Z1387,Z5383,Z1387,Z1387⟩,⟨Z2319,Z6789,Z2319,Z2319⟩,(R u126 Z3203 126)⟩,⟨⟨Z799,(R Z4883 u76 76),Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z5565 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z7080 u116 116),Z2507,Z2507⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z4934,Z877,Z877⟩,⟨(R u100 Z1739 100),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2596,Z7198,Z2596,Z2596⟩⟩,⟨⟨(R Z295 u69 69),Z3780,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z987 28),Z5100,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5756,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2809 126),Z7457,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z486,(R (R Z4429 u32 32) u96 96),Z486,Z486⟩,⟨(R u71 Z1167 71),Z5274,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7792 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z685,(R Z4806 u76 76),Z685,Z685⟩,⟨Z1448,Z5454,Z1448,Z1448⟩,⟨(R Z2396 u109 109),Z6878,(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,(R (R Z4985 u32 32) u96 96),Z906,Z906⟩,⟨Z1782,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1782,Z1782⟩,⟨Z2652,Z7289,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),Z3828,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1046 u53 53),Z5145,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5776,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u117 Z2853 117),Z7513,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4654,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1229 u96 96),Z5302,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2238,(R Z6095 u116 116),Z2238,Z2238⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1520 62),Z5496,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2433,(R Z6899 u116 116),Z2433,Z2433⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z5016,Z942,Z942⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5650 u32 32) u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2673,Z7349,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1101,Z5185,Z1101,Z1101⟩,⟨(R u121 Z2112 121),Z5801,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,(R Z7610 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u28 Z562 28),(R Z4761 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1336 u89 89) u92 92),(R (R Z5350 u32 32) u96 96),(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R u100 Z2270 100),Z6731,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z759,(R (R Z4868 u76 76) u109 109),Z759,Z759⟩,⟨Z1592,(R (R Z5518 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7032 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3733,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z970,Z5049,Z970,Z970⟩,⟨Z1934,(R Z5730 u109 109),Z1934,Z1934⟩,⟨(R (R u117 Z2766 117) u125 125),Z7407,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3990 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1128,(R (R Z5238 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2166,(R Z5827 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2943 57),Z7684,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z637,(R Z4782 u76 76),Z637,Z637⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5396 u109 109),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2351 62),Z6798,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4888 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1692 65),Z5578,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z4949,Z887,Z887⟩,⟨Z1744,(R (R Z5614 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2610 u116 116),Z7206,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3787,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z997,(R (R Z5116 u32 32) u96 96),Z997,Z997⟩,⟨(R u71 Z2018 71),(R Z5761 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z7470,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4442 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u71 Z1174 71),Z5282,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z7812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z700,(R Z4811 u76 76),Z700,Z700⟩,⟨Z1472,Z5466,Z1472,Z1472⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R (R Z4990 u32 32) u96 96),Z910,Z910⟩,⟨(R Z1790 u36 36),(R (R Z5632 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z7299,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1062 117),Z5152,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5781,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2857,(R Z7537 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z545,(R (R (R Z4738 u32 32) u76 76) u96 96),Z545,Z545⟩,⟨(R Z1233 u96 96),Z5312,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2242,Z6313,Z2242,Z2242⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z733 71),(R (R Z4851 u76 76) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1544 126),Z5501,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2444,Z6937,Z2444,Z2444⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z5027,Z947,Z947⟩,⟨(R u100 Z1859 100),Z5710,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2681,Z7367,Z2681,Z2681⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3876,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1107,Z5197,Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z5810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2904 u40 40) u64 64),Z7627,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4767 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1341,Z5366,Z1341,Z1341⟩,⟨(R u100 Z2276 100),Z6748,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 Z3182 62)⟩,⟨⟨Z771,(R Z4873 u76 76),Z771,Z771⟩,⟨Z1598,(R Z5534 u109 109),Z1598,Z1598⟩,⟨(R u104 Z2485 104),Z7044,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5060 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1954 104),Z5738,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7419,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z441,(R Z4010 u76 76),Z441,Z441⟩,⟨(R u7 Z1137 7),(R (R Z5244 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z5835 u109 109),Z2183,Z2183⟩,⟨(R u57 Z2948 57),Z7714,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4789 u76 76),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1398 28),(R (R Z5418 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2360 62),Z6811,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z823 1),(R Z4895 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5585,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7148,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4903 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5601 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2576,Z7169,Z2576,Z2576⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),Z7431,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z461,Z4179,Z461,Z461⟩,⟨(R u7 Z1146 7),Z5262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7773,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨Z657,(R Z4796 u76 76),Z657,Z657⟩,⟨(R u28 Z1409 28),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2368 62),Z6830,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4969,Z897,Z897⟩,⟨(R u100 Z1753 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2620,Z7261,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3818,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5121 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5767 u109 109),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2832,(R Z7486 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z515,(R (R Z4462 u32 32) u96 96),Z515,Z515⟩,⟨Z1205,(R Z5290 u109 109),Z1205,Z1205⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨(R u57 Z3031 57),Z7831,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z705,(R Z4820 u76 76),Z705,Z705⟩,⟨(R (R Z1499 u89 89) u125 125),Z5475,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5007,Z915,Z915⟩,⟨(R u100 Z1799 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2663 u116 116),Z7316,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5170 u109 109),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5791 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2864 117),Z7584,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨(R u28 Z1290 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2249,Z6521,Z2249,Z2249⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z745 71),(R (R Z4860 u76 76) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1568,(R (R Z5510 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2451 u109 109),Z6983,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3359⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨(R Z1894 u53 53),Z5716,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2749 117),Z7380,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1116,Z5221,Z1116,Z1116⟩,⟨Z2157,(R Z5818 u109 109),Z2157,Z2157⟩,⟨(R Z2926 u116 116),(R Z7641 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z615,(R Z4773 u76 76),Z615,Z615⟩,⟨Z1384,Z5379,Z1384,Z1384⟩,⟨Z2310,(R Z6762 u116 116),Z2310,Z2310⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z782 u32 32),(R (R Z4878 u76 76) u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1604 u96 96),(R Z5559 u109 109),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u104 Z2497 104),Z7073,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R (R Z4924 u32 32) u96 96),Z869,Z869⟩,⟨(R Z1734 u36 36),(R (R Z5606 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2585,Z7189,Z2585,Z2585⟩⟩,⟨⟨Z291,Z3775,Z291,Z291⟩,⟨(R u28 Z984 28),Z5085,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1996 7),(R Z5753 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7442 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z483,(R (R Z4318 u32 32) u96 96),Z483,Z483⟩,⟨(R u71 Z1161 71),Z5267,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z5851,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7780 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z677,(R Z4802 u76 76),Z677,Z677⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5440 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u126 Z2391 126),Z6853,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z903,(R (R Z4982 u32 32) u96 96),Z903,Z903⟩,⟨Z1763,(R (R Z5624 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2634,(R Z7276 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),Z3825,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5126 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5772,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2850,Z7492,Z2850,Z2850⟩⟩,⟨⟨Z531,(R Z4590 u109 109),Z531,Z531⟩,⟨Z1220,Z5298,Z1220,Z1220⟩,⟨Z2235,Z6065,Z2235,Z2235⟩,⟨(R u121 Z3045 121),Z7850,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1510 62),(R Z5481 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2426,Z6895,Z2426,Z2426⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R Z5013 u109 109),Z938,Z938⟩,⟨(R u100 Z1846 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2668,(R Z7330 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z3862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1090,Z5180,Z1090,Z1090⟩,⟨(R u57 Z2099 57),Z5797,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2869,Z7601,Z2869,Z2869⟩⟩,⟨⟨Z557,(R (R (R Z4755 u32 32) u76 76) u96 96),Z557,Z557⟩,⟨(R u28 Z1302 28),(R (R Z5346 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,(R Z6695 u116 116),Z2258,Z2258⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z751 71),(R Z4865 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,(R (R Z5514 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2461,Z7006,Z2461,Z2461⟩,Z3384⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3718,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z967,Z5044,Z967,Z967⟩,⟨(R u117 Z1909 117),(R Z5725 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2758 117),(R Z7393 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1125,Z5234,Z1125,Z1125⟩,⟨Z2162,(R Z5823 u109 109),Z2162,Z2162⟩,⟨(R u57 Z2939 57),(R Z7671 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,(R Z4777 u76 76),Z626,Z626⟩,⟨(R (R Z1388 u89 89) u92 92),Z5388,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2320,Z6790,Z2320,Z2320⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4884 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u1 Z1666 1),Z5572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7091,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R (R Z4939 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1740 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2605,Z7199,Z2605,Z2605⟩⟩,⟨⟨(R Z296 u69 69),Z3782,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z988 28),(R (R Z5102 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5758,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2812 126),Z7458,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4430 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z689,(R Z4807 u76 76),Z689,Z689⟩,⟨Z1459,Z5459,Z1459,Z1459⟩,⟨Z2401,(R Z6879 u116 116),Z2401,Z2401⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R (R Z4986 u32 32) u96 96),Z907,Z907⟩,⟨(R Z1787 u36 36),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2655,(R Z7292 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z3829,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1049 u53 53),Z5146,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2071 104),Z5777,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2854 117),Z7514,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4733 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1230 u96 96),Z5305,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2239,Z6111,Z2239,Z2239⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),Z5497,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2434,Z6900,Z2434,Z2434⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5018,Z943,Z943⟩,⟨(R u100 Z1853 100),(R (R Z5651 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2675,Z7350,Z2675,Z2675⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3873,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1102,Z5190,Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u40 40) u64 64),Z7614,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4762 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5351 u32 32) u96 96),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2271,Z6733,Z2271,Z2271⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z762,(R Z4869 u76 76),Z762,Z762⟩,⟨Z1594,(R (R Z5519 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R Z2479 u40 40) u64 64),Z7033,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z5050,Z971,Z971⟩,⟨(R Z1948 u40 40),Z5733,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7411,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R (R Z5240 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2171,(R Z5829 u109 109),Z2171,Z2171⟩,⟨(R u57 Z2945 57),Z7701,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4783 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1393 u89 89),Z5401,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2354 62),(R Z6804 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4891 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7137,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,(R (R Z4953 u32 32) u96 96),Z891,Z891⟩,⟨Z1746,(R (R Z5615 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2611,Z7223,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z999,(R (R Z5117 u32 32) u96 96),Z999,Z999⟩,⟨(R u71 Z2019 71),(R Z5762 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),(R Z7472 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4446 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,Z5866,Z2223,Z2223⟩,⟨(R u57 Z3021 57),Z7819,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z701,(R Z4812 u76 76),Z701,Z701⟩,⟨Z1487,Z5467,Z1487,Z1487⟩,⟨Z2405,Z6886,Z2405,Z2405⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z911,Z5002,Z911,Z911⟩,⟨Z1791,(R (R Z5633 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2659,Z7300,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1064 117),Z5155,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5782,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2859,Z7569,Z2859,Z2859⟩⟩,⟨⟨Z547,(R Z4741 u76 76),Z547,Z547⟩,⟨(R Z1234 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2243,Z6315,Z2243,Z2243⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z736 71),(R Z4853 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1545 126),Z5502,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2446,Z6942,Z2446,Z2446⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R Z5031 u109 109),Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5711,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2684,(R Z7368 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z368 71),Z3877,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5198,Z1108,Z1108⟩,⟨(R Z2131 u109 109),Z5814,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u104 Z2912 104),(R Z7628 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z599,(R Z4768 u76 76),Z599,Z599⟩,⟨(R u28 Z1346 28),Z5370,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2279 100),Z6749,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 Z3183 62)⟩,⟨⟨Z773,(R Z4874 u76 76),Z773,Z773⟩,⟨(R Z1600 u96 96),Z5535,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2487,Z7049,Z2487,Z2487⟩,Z3425⟩⟩,⟨⟨⟨Z247,Z3754,Z247,Z247⟩,⟨Z976,Z5062,Z976,Z976⟩,⟨(R u104 Z1961 104),Z5740,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2772,Z7420,Z2772,Z2772⟩⟩,⟨⟨Z452,(R Z4030 u76 76),Z452,Z452⟩,⟨(R u7 Z1139 7),(R (R Z5245 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z5836 u109 109),Z2185,Z2185⟩,⟨(R u121 Z2949 121),Z7727,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4790 u76 76),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u28 Z1402 28),Z5430,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2362 62),Z6814,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z4896 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5586,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7154,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4908 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,(R (R Z5602 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2579,Z7173,Z2579,Z2579⟩⟩,⟨⟨Z288,Z3762,Z288,Z288⟩,⟨(R u28 Z981 28),(R (R Z5075 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),Z5746,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),(R Z7432 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z472,(R (R Z4202 u32 32) u96 96),Z472,Z472⟩,⟨(R u7 Z1148 7),Z5263,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z5845,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7774 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z663,(R Z4797 u76 76),Z663,Z663⟩,⟨(R u28 Z1410 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2386 126),Z6835,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3254⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3583,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z4978,Z899,Z899⟩,⟨(R u100 Z1754 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7262,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3822,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1019 u116 116),(R (R Z5122 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u104 Z2058 104),Z5768,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2847 u53 53),Z7487,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z517,(R (R Z4463 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1207 u32 32),Z5292,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,Z6041,Z2230,Z2230⟩,⟨(R u57 Z3032 57),Z7837,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2417,Z6892,Z2417,Z2417⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z916,Z5009,Z916,Z916⟩,⟨Z1805,(R (R Z5640 u32 32) u96 96),Z1805,Z1805⟩,⟨(R Z2664 u116 116),Z7323,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5176,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5793 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2865 117),(R Z7586 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4748 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1291 28),(R (R Z5343 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2252,(R Z6527 u116 116),Z2252,Z2252⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z746 71),(R Z4861 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1574 u32 32),(R (R Z5511 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2452,(R Z6990 u116 116),Z2452,Z2452⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3713,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,Z5039,Z961,Z961⟩,⟨(R Z1897 u53 53),(R Z5717 u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2752 117),(R Z7381 u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1119,(R (R Z5222 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2159,(R Z5820 u109 109),Z2159,Z2159⟩,⟨(R u57 Z2933 57),Z7656,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z620,(R Z4774 u76 76),Z620,Z620⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨Z2316,Z6775,Z2316,Z2316⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z783 u32 32),(R (R Z4881 u76 76) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1605,(R Z5560 u109 109),Z1605,Z1605⟩,⟨(R u104 Z2498 104),Z7078,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,Z4927,Z871,Z871⟩,⟨(R Z1735 u36 36),(R (R Z5607 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2586,Z7193,Z2586,Z2586⟩⟩,⟨⟨Z293,Z3776,Z293,Z293⟩,⟨(R u28 Z985 28),(R (R Z5089 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7453,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z484,Z4350,Z484,Z484⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z5852,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z678,(R Z4803 u76 76),Z678,Z678⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5441 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u126 Z2393 126),(R Z6854 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,(R (R (R Z4983 u32 32) u96 96) u109 109),Z904,Z904⟩,⟨Z1765,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1765,Z1765⟩,⟨Z2635,Z7287,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),Z3826,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5138,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5773,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2851 u53 53),(R Z7499 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z535,Z4602,Z535,Z535⟩,⟨Z1221,Z5300,Z1221,Z1221⟩,⟨Z2236,Z6067,Z2236,Z2236⟩,⟨(R u121 Z3046 121),(R Z7852 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1518 62),Z5492,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2427,Z6897,Z2427,Z2427⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z5014,Z940,Z940⟩,⟨(R u100 Z1848 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2670,Z7339,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z361 71),Z3863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1092,Z5181,Z1092,Z1092⟩,⟨(R u57 Z2100 57),Z5799,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2876,Z7602,Z2876,Z2876⟩⟩,⟨⟨(R u28 Z558 28),(R Z4758 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1313,(R (R Z5347 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,(R Z3120 u92 92)⟩,⟨⟨Z754,(R Z4866 u76 76),Z754,Z754⟩,⟨Z1590,(R (R Z5515 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7007 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3719,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z968,Z5045,Z968,Z968⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5726 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u117 Z2761 117),Z7394,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3974 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R (R Z5236 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2163,(R Z5825 u109 109),Z2163,Z2163⟩,⟨(R u57 Z2940 57),Z7682,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,(R Z4778 u76 76),Z628,Z628⟩,⟨(R (R Z1389 u89 89) u92 92),Z5389,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2321,(R Z6791 u116 116),Z2321,Z2321⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z806 u76 76),(R Z4886 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),Z5574,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z7103,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,(R Z4944 u109 109),Z881,Z881⟩,⟨(R u100 Z1741 100),(R (R Z5611 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2607 u116 116),(R Z7200 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,Z5113,Z989,Z989⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5759,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2813 126),(R Z7459 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4431 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u71 Z1171 71),(R Z5277 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z5860,Z2219,Z2219⟩,⟨Z3018,Z7799,Z3018,Z3018⟩⟩,⟨⟨Z691,(R Z4808 u76 76),Z691,Z691⟩,⟨Z1461,Z5462,Z1461,Z1461⟩,⟨Z2402,(R Z6881 u116 116),Z2402,Z2402⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3606,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4988 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1788 u36 36),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7294,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z3830,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1056 117),Z5148,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2072 104),Z5778,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2855 117),(R Z7520 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4734 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1231,Z5310,Z1231,Z1231⟩,⟨Z2240,Z6155,Z2240,Z2240⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z5498,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,Z6923,Z2435,Z2435⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z944,Z5019,Z944,Z944⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5652 u32 32) u96 96),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2677,(R Z7351 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z5192,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2900 u64 64),Z7615,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z564,(R Z4765 u76 76),Z564,Z564⟩,⟨(R (R Z1338 u89 89) u92 92),Z5363,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨(R u100 Z2273 100),Z6739,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z765,(R Z4870 u76 76),Z765,Z765⟩,⟨Z1595,(R (R Z5520 u32 32) u96 96),Z1595,Z1595⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7034 u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),Z5054,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1950 u40 40),Z5735,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7414,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1132 7),(R (R Z5241 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R Z5830 u109 109),Z2175,Z2175⟩,⟨(R u57 Z2946 57),(R Z7703 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z4785 u76 76),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1396 28),Z5402,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2356 62),Z6807,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3211⟩,⟨⟨(R u1 Z814 1),(R Z4892 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5580,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7141,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4956,Z892,Z892⟩,⟨(R u100 Z1749 100),(R (R Z5616 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2612 u116 116),Z7224,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,(R (R Z5118 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u71 Z2021 71),(R Z5763 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z7475,Z2825,Z2825⟩⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨Z2224,Z5867,Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z7827,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z702,(R (R (R Z4813 u32 32) u76 76) u96 96),Z702,Z702⟩,⟨(R (R Z1495 u89 89) u125 125),Z5468,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2406,Z6887,Z2406,Z2406⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z912,(R Z5004 u109 109),Z912,Z912⟩,⟨(R u100 Z1793 100),(R (R Z5635 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2660 u116 116),Z7303,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3839,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u117 Z1067 117),Z5158,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2076 104),Z5786,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2860,Z7574,Z2860,Z2860⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4743 u76 76) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6337,Z2245,Z2245⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z739 71),(R Z4856 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1546 126),Z5506,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u109 109),Z6943,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,(R Z5033 u109 109),Z950,Z950⟩,⟨(R (R u100 Z1868 100) u116 116),Z5712,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2689 u36 36),Z7373,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3878,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1110,Z5205,Z1110,Z1110⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨(R u104 Z2914 104),(R Z7630 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z602,(R Z4769 u76 76),Z602,Z602⟩,⟨(R u28 Z1347 28),(R Z5374 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2282 100),Z6755,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 Z3191 62)⟩,⟨⟨Z776,(R Z4875 u76 76),Z776,Z776⟩,⟨(R Z1601 u96 96),Z5541,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u104 Z2488 104),Z7050,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3427⟩⟩,⟨⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z977,Z5067,Z977,Z977⟩,⟨(R u104 Z1963 104),Z5741,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2783 62),(R Z7421 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,⟨(R u7 Z1141 7),(R (R Z5246 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R Z5837 u109 109),Z2186,Z2186⟩,⟨(R u121 Z2955 121),(R Z7728 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,(R (R Z4791 u76 76) u109 109),Z652,Z652⟩,⟨(R u28 Z1403 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2364 62),Z6815,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z843 65),(R Z4897 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5598 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7159,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37967 ok37967)
