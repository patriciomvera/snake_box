import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32790 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105931) (lf 111062083518506) (lf 155653)) (node (lf 1026919682161262724) (lf 11543314476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 954875284410613892) (lf 7822338323837052616762) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093924) (lf 7305586270103599759372) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42333143965709) (lf 1053936880133685292) (lf 13556891722) (lf 42333143965709)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1080976068271767624) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 6789095454835348815892) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 131948912115723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 9150503889449974857772) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 9150621008329054142554) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 101165136543766) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 8855419039062914973748) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 16443326538) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 12751192096) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 1053928084040663068) (lf 127555160834096) (lf 1335435)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035941177349128326) (lf 9150666026733141884986) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 828739301008474124) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 136353804124246) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 1035947767908483144) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 91269397528596) (lf 2039929) (lf 2039929))) (node (node (lf 14295670933) (lf 1053958868151468043) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 819754093060210740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 1103472077786349576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 891797393312579610) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 7527091322972686172188) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 7896071254737473241142) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 5682272789415183171592) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408215) (lf 747687705479266340) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 972878681964478520) (lf 9463472261)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9150503900445091135552) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913457) (lf 6494019602851450667020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695883) (lf 864793392365174842) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 6715425585324827770924) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 8043744298613848326220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 7969885233938512265236) (lf 1941693) (lf 1941693))) (node (node (lf 7896026205551422750854) (lf 1117012563684425818) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 1810637) (lf 16442884116) (lf 1810637) (lf 1810637)) (node (lf 3309867) (lf 7010591495007622332442) (lf 3309867) (lf 3309867))) (node (node (lf 1297071879269629980) (lf 8412580074508629049372) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557171377) (lf 9150503894947532996662) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 93467615510536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 108862657576996) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 16107233392) (lf 13154238532) (lf 1237127)) (node (lf 97318390243469) (lf 128655746220096) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 8560117989505461846028) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 981890281211904064) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 864785691287486508) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 9150611997831264501844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 891795194289324054) (lf 3227907) (lf 3227907))) (node (node (lf 118759605043336) (lf 1117024658043895920) (lf 118759605043336) (lf 118759605043336)) (node (lf 105016045559963) (lf 1116991671688036404) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087321) (lf 1103500666968145956) (lf 14967087321) (lf 14967087321)) (node (lf 3277113) (lf 765703198936973344) (lf 3277113) (lf 3277113))) (node (node (lf 55528357404707) (lf 9150503880653881835548) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 864793387868880954) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 8560199052099731406856) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424627) (lf 7305703380186586021930) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 7969822198936891752496) (lf 286739)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276964839556) (lf 8855392020763685584954) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 1116987274648551468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1026937269984591944) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 981896874993221643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 9150539918246993887276) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 9150621013826612281444) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 8560172038198548529174) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 8855211860285916020764) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 8855473082258443518004) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1103509466550960216) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 13288128544) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 7969849224932702535736) (lf 1597603)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 981890277923422272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 9395503116) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 1116991672963498036) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1053967664244621384) (lf 14295916739) (lf 14295916739)) (node (lf 8120901689) (lf 7010555462912068419604) (lf 8120901689) (lf 8120901689))) (node (node (lf 7822230220957683957892) (lf 1035945568885194763) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 8412535051706494795828) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610245066955) (lf 1103509461182251016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 6272631660065350516762) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8855256896282189807644) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 8633941017687197483062) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474179749) (lf 693629111553441800) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 93469494558756) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 1138760) (lf 7969885257028256448574) (lf 10000375941)) (node (lf 26941055082509) (lf 119859250413626) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 8486457142587358347328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175169768) (lf 93467883945996) (lf 16175169768) (lf 16175169768))) (node (node (lf 1433759) (lf 1053944576715079738) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 8412526040109193527340) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 9150566957436944203852) (lf 117112149942421) (lf 117112149942421)) (node (lf 2015454) (lf 118757188632596) (lf 2015454) (lf 2015454))) (node (node (lf 12416376969) (lf 1117018059967332363) (lf 12416376969) (lf 12416376969)) (node (lf 1116998273120780468) (lf 8412580087702768582708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832738461) (lf 16442900502) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 107762474844186) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 106115490054320) (lf 9150539923744552026166) (lf 106115490054320) (lf 106115490054320)) (node (lf 135805324288199) (lf 7305739390291907379208) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359083) (lf 7453250308979743342630) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 111063962566726) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 14227767368) (lf 103915460010125) (lf 103915460010125)) (node (lf 182524098150412) (lf 8634112159970596012096) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023651) (lf 108861046964236) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1053947874981527616) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8412580083304722071596) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 9150639019429028773972) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 9150503893848021368884) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818840) (lf 16443064362) (lf 1818840) (lf 1818840)) (node (lf 3440955) (lf 855780690384781344) (lf 3440955) (lf 3440955))) (node (node (lf 10773348927598900822020) (lf 8043744272225569259548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 8412580091001303466042) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 9127706632) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 8560081977201117233194) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 864776894657298443) (lf 7969849220534656024624) (lf 1138821)) (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 9150548933142830039098) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630361895557480490) (lf 7010456379322219577356) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 837768490630152203) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1117009263874179144) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 828743699054985236) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 1080976070084001868) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 9150566939844758159404) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 8855491124144743727206) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 118757322850326) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 7084360458003596869660) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 9150666023434607001652) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603338648727339076) (lf 5682227753418909384712) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539277) (lf 14496235552) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 108863999754296) (lf 1409359877)) (node (lf 102816082649251) (lf 12214403126) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964745) (lf 1080969471201968192) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 6272631652368769122316) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 981884783653765174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880044) (lf 131956697071716) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 1080990361923141704) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933528) (lf 8560081965106489327636) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777031044682629126) (lf 1117010364661170262) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1405158271937331252) (lf 7084387492795500675124) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 999920078253867162) (lf 16442818572) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 738675008666370074) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 8633913981795782049820) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 954863182198407222) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003056068993060733092) (lf 9127067656) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539291) (lf 8560081973902582349860) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 1351106279510409228) (lf 136351925076026) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 8043744292016778559552) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506990739632) (lf 7305703363693911605260) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1187857) (lf 105562444988480) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 819749695013699628) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 9150639015030982262860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16510599358) (lf 972858890755178516) (lf 16510599358) (lf 16510599358))) (node (node (lf 14563844233) (lf 1117019159478976523) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 9150449850652492824628) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 16442933274) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 8560181047596826542106) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 981870486714122268) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185963206) (lf 7305793433487435923464) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3506539) (lf 7305766428382346068006) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 819749699509993516) (lf 122059079008326) (lf 221195)) (node (lf 8707655931444491223180) (lf 15435874376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9150639008433912496192) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 111060070252556) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 112155286896651) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 918828887084433452) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 9150566962934502342742) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 8855392017465150701620) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7181475939) (lf 1103509464403476536) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 1044931877552914464) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 9150566931048665137180) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 954865381221662778) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642313) (lf 6789068428839538032652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473785) (lf 7453367404769078444074) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 963856091224653852) (lf 7969885249331675054128) (lf 1204359)) (node (lf 1035927981531652230) (lf 12080185396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821732469624815622) (lf 9150611983537613340730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129758144512170) (lf 7969687071156861091852) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 112710479093893) (lf 918833285130780683) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1053959967663112264) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 9932374036) (lf 2023607) (lf 2023607))) (node (node (lf 12147990677) (lf 981901273039798283) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322647) (lf 9150638997438796218412) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1103458883646619656) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 765696601867157530) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873420) (lf 9150395794262824747036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 9150422830154240180278) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727093284) (lf 76974940848136) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473749) (lf 118754638495776) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 118759604551736) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 125356540198966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 8043699256020504772672) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929839) (lf 8560027917512914272268) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433745) (lf 1080963975187660854) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1117024657037197384) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 8560117993903508357140) (lf 2007277) (lf 2007277))) (node (node (lf 14429642899) (lf 1053962168901124186) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 8412553066105004310580) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1103475377126588436) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 6789167515727921758234) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 7527136358968959959068) (lf 14966579351) (lf 14966579351)) (node (lf 4362477601) (lf 1053942375476953142) (lf 4362477601) (lf 4362477601)) (node (lf 65428391796839) (lf 6272640657369000624136) (lf 65428391796839) (lf 65428391796839)) (node (lf 3375461) (lf 828752498772082724) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 15301959780) (lf 8560199085085080240196) (lf 188423)) (node (lf 103915460059301) (lf 117660629778496) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478226456714) (lf 9150548936441364922432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 792710507613519884) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 963875882433953856) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869924) (lf 9150404810258172526636) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 8855401042256591503444) (lf 52232775720983) (lf 52232775720983)) (node (lf 211114286514240) (lf 7010456384819777716246) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 118757323341960) (lf 1080992562758418538) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414162721943142426) (lf 981883680853655604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827023) (lf 134704670638112) (lf 1827023) (lf 1827023)) (node (lf 3522869) (lf 999883787054333978) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 1080949679992668188) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 8855473083357955145782) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185733798) (lf 108860778528776) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3441009) (lf 108862791794726) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 918828887084204043) (lf 972886378545872966) (lf 1269899)) (node (lf 3288719403) (lf 116561923440716) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097464460) (lf 981896874993221704) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007269) (lf 5682272796012252938260) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 125353654517832) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1026915279751938092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 8855491115348650704982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 96767089967126) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107381) (lf 8486466143189543338036) (lf 12685107381) (lf 12685107381)) (node (lf 15369789635) (lf 1103509465208782916) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 12348489760) (lf 3260743) (lf 3260743))) (node (node (lf 125906229436549) (lf 9150638988642703196188) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 1035930175722291258) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803301) (lf 7969660049559096819724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 127554758180906) (lf 286725)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 8412634134196832010298) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549880550) (lf 82472767504396) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42333143932933) (lf 1080958477629521964) (lf 122060286967896) (lf 42333143932933)) (node (lf 4228243499) (lf 128656551526476) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1117004865827602504) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7010456383720266088468) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 136347495497739) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7896161321232462676012) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 8855491117547673960538) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 8560117995003019984918) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 9150566944242804670516) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 16443490398) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 972881979022753824) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 1080949679992307723) (lf 11812061232) (lf 1597579)) (node (lf 58827831894059) (lf 125356405981236) (lf 58827831894059) (lf 58827831894059)) (node (lf 1035945575395639430) (lf 918839882200711232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726117) (lf 855760899175350284) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980976582794) (lf 1080962874132037639) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 1080983764853276744) (lf 6107586579) (lf 6107586579)) (node (lf 8121147449) (lf 6494019607249497178132) (lf 8121147449) (lf 8121147449))) (node (node (lf 99516339626117) (lf 1080980467862077524) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7527091336166825705524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 1103483072902791176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 10335027226) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 8043645207327418089526) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 675614713043927048) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 6789167521225479897124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 12885426187) (lf 1044936276002537528) (lf 10000343173)) (node (lf 26941055131685) (lf 105565599039546) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 7896161332227578953792) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210993) (lf 6789167508031340363788) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302663) (lf 102263910105146) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 7084360466799689891884) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 9150548943038434689100) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1810621) (lf 8560181044298291658772) (lf 1810621) (lf 1810621))) (node (node (lf 10134659209) (lf 1035953265466703883) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184565) (lf 7822284277342989189172) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810589) (lf 134700240994326) (lf 1810589) (lf 1810589)) (node (lf 3375405) (lf 7453313352777456877594) (lf 3375405) (lf 3375405))) (node (node (lf 1297071879269629968) (lf 8486367050803601473564) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115624304824) (lf 8043735279319965663286) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214755541699262988326) (lf 8560054936911655288840) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539301) (lf 8560181053094384680996) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 16107044875) (lf 8560262135479863541828) (lf 1368199)) (node (lf 130304007577765) (lf 131954281152576) (lf 130304007577765) (lf 130304007577765)) (node (lf 182524098199620) (lf 8634103152771341254720) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 7305793435686459179020) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 1026926277485690944) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740197) (lf 7822284272944942678060) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 8855473099850629562452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 10066591766) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 8412634130898297126964) (lf 103916399583387) (lf 103916399583387)) (node (lf 14899970264) (lf 1103509463061299236) (lf 14899970264) (lf 14899970264)) (node (lf 3326265) (lf 11140382752) (lf 3326265) (lf 3326265))) (node (node (lf 55528894341157) (lf 8634031075386093895708) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 7527136375461634375738) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 118756383326216) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473779) (lf 7453277332776530870314) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 8560118009296671146032) (lf 548883)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 6272586616372495335436) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1035944469373550664) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 84672327663636) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 981896878281670732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 8634040091381441675308) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 8855491123045232099428) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 108861718052886) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 9150620987438333214772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731139264581) (lf 134705744560232) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440973) (lf 972886377069330464) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259987013) (lf 1026926274868215872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177933) (lf 972854491231813644) (lf 16175177933) (lf 16175177933))) (node (node (lf 385031) (lf 864791193073483830) (lf 385031) (lf 385031)) (node (lf 132503030833297) (lf 136354072559706) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1080989262411497544) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543862660726840) (lf 7305703368091958116372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237015) (lf 1053959967663112203) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8486322028001467220020) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 1103466580496564236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 6493992588950267789338) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 9150404801462079504412) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 6125012661583527231496) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440987) (lf 8560054952304818077732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 127556100358206) (lf 11074117765)) (node (lf 1351106279510458404) (lf 125356808634426) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113813212455107) (lf 8634031095177303195712) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506990739632) (lf 8560054939110678544396) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1695903) (lf 1080966172666970123) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8855247897879028072492) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 9150611993433217990732) (lf 121510599237829) (lf 121510599237829)) (node (lf 2015422) (lf 122055723565076) (lf 2015422) (lf 2015422))) (node (node (lf 14563860617) (lf 1117018061242564708) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 8486367063997741006900) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 134700509429786) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 8560172040397571784730) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 918820090991411228) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8412679167994082541622) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 101164197019656) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 96768163708966) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79174032212100) (lf 16643981323) (lf 8560199086184591867974) (lf 79174032212100)) (node (lf 130303739076749) (lf 14362001480) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 8855473088855513284672) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 7969885229540465754124) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1053947875249963072) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 8633941012189639344172) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 9150666041026793046100) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 91269531746326) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 10469572636) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 7896161325630509187124) (lf 102816351084699) (lf 102816351084699)) (node (lf 1802456) (lf 134701583810602) (lf 1802456) (lf 1802456)) (node (lf 3473723) (lf 891809487940616224) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927599370608644) (lf 8855401011470265925660) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55530505183301) (lf 8855301948771138011194) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 8560262102494514708488) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375481) (lf 101166478721066) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 864776899690758172) (lf 107763951239216) (lf 1204357)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 8412697184591615311930) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 7231817308207136849932) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479126669) (lf 864790093561856052) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (node (lf 122059683872966) (lf 981902372551442504) (lf 122059683872966) (lf 122059683872966)) (node (lf 16712130743) (lf 855765297221861396) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 1117004865827602443) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777877) (lf 9150639029324633423974) (lf 1777877) (lf 1777877)) (node (lf 3227927) (lf 127553416003606) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 810733699665920028) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405487) (lf 837769591081353270) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603338648727339044) (lf 630578716770140168) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 14898937888) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 129205167055019) (lf 116560447045686) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 1116998268757803072) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 6789140486433576091660) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 1187979) (lf 1187979)) (node (lf 1080961229026328720) (lf 136354743648356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 1117019159478976584) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 792714905660030996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777044239291965446) (lf 1026940568519524363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11511308769138242404404) (lf 837768491569725492) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 999920078253801626) (lf 1103466581033435156) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260709) (lf 6272640667264605274138) (lf 3260709) (lf 3260709))) (node (node (lf 12819095707) (lf 8855274910680699322396) (lf 12819095707) (lf 12819095707)) (node (lf 4362592289) (lf 963870381587365942) (lf 4362592289) (lf 4362592289)) (node (lf 9003074083391570215076) (lf 7231862342004387381256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 7305739405685070168100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 97318390292645) (lf 12885491776) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509461699) (lf 8412679173491640680512) (lf 129206509461699) (lf 129206509461699)) (node (lf 974947) (lf 96766418878476) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 918839886428602432) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 7822239236948668891180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406036) (lf 9150666036628746534988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991345) (lf 693636808134836246) (lf 991345) (lf 991345))) (node (node (lf 14564139157) (lf 1117019160754192486) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629418) (lf 918833285130944564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1827035) (lf 134701180551200) (lf 1827035) (lf 1827035)) (node (lf 3424565) (lf 8560199061995336056858) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1026906483658915868) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8855419040162426601526) (lf 13356277955) (lf 13356277955)) (node (lf 1108013067185963174) (lf 107761266884616) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539307) (lf 7305793449980110340134) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 864785695515344940) (lf 127556637229126) (lf 352267)) (node (lf 8707709976289488486540) (lf 15704342600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 9150666030031676768320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1728691) (lf 118756651761676) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 112159514787912) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 954857684640268332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 9150611998930776129622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 93468555034646) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 119857237147676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 9150539922645040398388) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181492323) (lf 16443228222) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 96764405612576) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 9150611967044938924060) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 963872580610621498) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 7010429357724455305228) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506553) (lf 107763548586026) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 981870486713761803) (lf 891809490625151024) (lf 1335431)) (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 9150620990736868098106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129758144315562) (lf 738667307118886924) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 112711552966797) (lf 963869285364187188) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 126458199326806) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 1080981565829988424) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 972858889278324756) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 1026937269984591883) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1103463281693196296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 828746997589868570) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651824268) (lf 6863008536317934354460) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 864791188845625398) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 5682263782215928414216) (lf 130307766132963) (lf 130307766132963)) (node (lf 3490133) (lf 127550731649056) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 122058139484216) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 126456051843126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57730333745161) (lf 8412634137495366893632) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 738667312084975628) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 1080963975456096310) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8043735291414593568844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 107762072190996) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1080983766396960858) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297269) (lf 8855274923874838855732) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 1103483073708097556) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421881) (lf 1080963973643829302) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 7453232278088559411208) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391845) (lf 104464611000356) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 15436177510) (lf 118760409858116) (lf 319495)) (node (lf 95119232770189) (lf 119859653066816) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 8412697187890150195264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 7010591487311040937996) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 963875882702389312) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869908) (lf 7084387488397454164012) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 84672461881366) (lf 3162371) (lf 3162371))) (node (node (lf 118759605059732) (lf 1117021359509012586) (lf 118759605059732) (lf 118759605059732)) (node (lf 11584834533905444192282) (lf 1026919677798449204) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826975) (lf 1103483074781839396) (lf 1826975) (lf 1826975)) (node (lf 3522871) (lf 747687700647411744) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 1116978477548503068) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 9150620988537844842550) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 7969885227341442498568) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3482023) (lf 118758396592166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 981879282806915083) (lf 1044943972583931974) (lf 1400971)) (node (lf 3288719399) (lf 117661435084876) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 1026932871938015304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 82473304375316) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 128649974579211) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1080958476085690412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 9150639020528540401750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 8560081966206000955414) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 136349911810076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 8855401024664405458996) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 134703328641092) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 972878680487821344) (lf 3293511) (lf 3293511))) (node (node (lf 810742502000967812) (lf 9150666010240467468316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 1053944574500208698) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664621465828) (lf 5682272791614206427148) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3416479) (lf 7969885246033140170794) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155659) (lf 131950455947275) (lf 11409408042) (lf 155659)) (node (lf 1026919682631049348) (lf 116559775957036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276495052932) (lf 8855355991966666555450) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355549880548) (lf 8559964867118130970636) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 42334217805837) (lf 1080958476085461003) (lf 127557845188696) (lf 42334217805837)) (node (lf 7449468971) (lf 131955086458956) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 963886874261880904) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7231817312605183361044) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 136348770959432) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 8634031084182186917932) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 9150639022727563657306) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 104463671476246) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 8486529193584326639668) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 16443572328) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 13153894432) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 1080949681804935196) (lf 972874283917967408) (lf 1335443)) (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (node (lf 1035945575865442438) (lf 954868679756546112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726093) (lf 882782497342226444) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 1080962875676033076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 126458467762266) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 1117012562409111624) (lf 14430150867) (lf 14430150867)) (node (lf 8121032793) (lf 93468420816916) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136348821) (lf 1080980466318344203) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7896026217641687826484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1103486371437723656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473693) (lf 972862187813208090) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 7896026204447548293148) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 8412580088802280210486) (lf 12819292335) (lf 12819292335)) (node (lf 130307766132933) (lf 7305586267904576503816) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 7231889378995314442276) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 8560172060188781084734) (lf 11074084997)) (node (lf 26941055131661) (lf 12482838586) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 8043735284817523802176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138928) (lf 7305676342096147333132) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1433735) (lf 1026922976333217803) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 7822230229749414133804) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 8486484170782192386124) (lf 119311307530437) (lf 119311307530437)) (node (lf 134156258083004) (lf 891794097462362132) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12416376981) (lf 1053967664244621323) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 7896071253637961613364) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1103483073842315286) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 101165404979226) (lf 3391789) (lf 3391789))) (node (node (lf 1297071879269613584) (lf 8633941003393546321948) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 106115624304816) (lf 8486457137089800208438) (lf 106115624304816) (lf 106115624304816)) (node (lf 128108608643271) (lf 765686710825992200) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408231) (lf 118758262374436) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 16107266160) (lf 8560289157077627813956) (lf 1630343)) (node (lf 103915728511117) (lf 136352327729216) (lf 103915728511117) (lf 103915728511117)) (node (lf 182524098199564) (lf 8855464081656258527296) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 107761535320076) (lf 2007251) (lf 2007251))) (node (node (lf 96766755176584) (lf 1035933474257109003) (lf 96766755176584) (lf 96766755176584)) (node (lf 103915996995749) (lf 7896071249239915102252) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110882003) (lf 9150621005030519259220) (lf 122610110882003) (lf 122610110882003)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 8486421107193269551156) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899970264) (lf 16443031590) (lf 14899970264) (lf 14899970264)) (node (lf 3359035) (lf 792726996127137824) (lf 3359035) (lf 3359035))) (node (node (lf 55528357404677) (lf 8855392004271011168284) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 7822284280641524072506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 122054918258696) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506547) (lf 96768432144426) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121500) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 8412679170193105797178) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098538) (lf 6493947545257412608012) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321394720901) (lf 1116987274916986924) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1053958868151468104) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 7969687075554907602964) (lf 2040055) (lf 2040055))) (node (node (lf 10537312403) (lf 1053954470104891403) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 9150548925446248644652) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777879) (lf 9150639028225121796196) (lf 1777879) (lf 1777879)) (node (lf 3227925) (lf 891795196973989910) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186389) (lf 6715425576528734748700) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 8855491096656953032756) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 5460866824533992112136) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457357) (lf 1044943972181000224) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 11543085067) (lf 107764488110136) (lf 1089541)) (node (lf 129204227498147) (lf 102266795671606) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 1035933474257174592) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1044912086343483404) (lf 16175177901) (lf 16175177901))) (node (node (lf 385055) (lf 918834388870463542) (lf 385055) (lf 385055)) (node (lf 132504104607889) (lf 126459138850916) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698602707) (lf 1117018059967332424) (lf 14698602707) (lf 14698602707)) (node (lf 136905775456441) (lf 96766955749396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 1080981567373705302) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 8855256909476329340980) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610245001371) (lf 134699569905676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7231862351899992031258) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 7084387479601361141788) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228145) (lf 9150449851752004452406) (lf 35738356228145) (lf 35738356228145)) (node (lf 9003074085041039229124) (lf 84671522357256) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473755) (lf 7231916400593078714404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 13691347020) (lf 12751585342) (lf 13221601413)) (node (lf 1351106279510458380) (lf 126456320278586) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206509478091) (lf 8855392024062220468288) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175169712) (lf 765688909849247756) (lf 16175169712) (lf 16175169712))) (node (node (lf 1695919) (lf 1116994971498381370) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8855473095452583051340) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510599358) (lf 127553281785876) (lf 16510599358) (lf 16510599358))) (node (node (lf 14564139159) (lf 1053968763756265483) (lf 14564139159) (lf 14564139159)) (node (lf 34638576115739) (lf 8633941016587685855284) (lf 34638576115739) (lf 34638576115739)) (node (lf 1576312102153994270) (lf 1103483074110750746) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3522861) (lf 108861986488346) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 954848888547246108) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 828737105609293832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 7305739406784581795878) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 16644137080) (lf 909835983762571334) (lf 1138699)) (node (lf 6936768500368374268044) (lf 14630469704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9150620994035402981440) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 8560181039900245147660) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1080969473014235200) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 8855301941074556616748) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 8486484176279750525014) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 6494019608349008805910) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 112160655638556) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 8043735278220454035508) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 11811553312) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499043) (lf 9150548916650155622428) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 9150449853951027707962) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1044909887723470856) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408249) (lf 8560118005998136262698) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 85771235688476) (lf 8560172052492199690288) (lf 1335429)) (node (lf 819750800901554310) (lf 102266661453876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 9150566947541339553850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 7305604284502109274124) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 864790088797028363) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1026938369496236104) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 882786895388737556) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283283) (lf 1117004867103031372) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 10067230742) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 7822230220953321111580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405471) (lf 7822257256844736544822) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134550210374361710628) (lf 6124949611188743929864) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 15570108448) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 12080734260) (lf 111063023042616) (lf 4630585349)) (node (lf 129205167022243) (lf 117659958689846) (lf 129205167022243) (lf 129205167022243)) (node (lf 57730333745221) (lf 7822338327135587500096) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855504637150434525356) (lf 7231862344203410636812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187975) (lf 1035927976698888203) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880016) (lf 128658296356966) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569875) (lf 1080992560946430024) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 7231952420594004721684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671546515) (lf 1035947767908483083) (lf 10671546515) (lf 10671546515)) (node (lf 1405189058732695604) (lf 7822257255745224917044) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 990912328639266970) (lf 134700106776596) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 91269800181786) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 35737953509409) (lf 1026920777310076982) (lf 35737953509409) (lf 35737953509409)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342687) (lf 101166076067876) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 14630871130) (lf 891820485741428804) (lf 1105927)) (node (lf 103915728511147) (lf 112163071557696) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 8486466149786613104704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 954868683179196480) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 8412679184486756958292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991297) (lf 6125012669280108625942) (lf 991297) (lf 991297))) (node (node (lf 14564139145) (lf 1080992562489983082) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814629402) (lf 954862082686779444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 134702522892320) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 118757591285786) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 1035913683047874588) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 1044962122311188646) (lf 7969876220142187741192) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3285391) (lf 107763280150566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 864785695783780396) (lf 13288456262) (lf 614411)) (node (lf 8707709974640019669132) (lf 16107044936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 954875276826345544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1108019663920054450) (lf 127552744914956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 116557561364552) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 963864884029227052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 8855473100950141190230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 765694407407386646) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 125354795368476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 8043744285419708792884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 855785088431357984) (lf 3162439) (lf 3162439))) (node (node (lf 125906229502117) (lf 9150620974244193681436) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 981886979388538938) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835916005) (lf 7305577262904345001996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 8560172049193664806954) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 981870490002604060) (lf 111062486171696) (lf 1597575)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 8855491099955487916090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 747674506507845644) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6346382602072256233604) (lf 981883680853491723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 128657222615126) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 1117010363385823304) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 1044916484389994516) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 1035944471588290644) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 1103464381204840456) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 855768595756744730) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 7527136373262611120182) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425541) (lf 666607513789169672) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539285) (lf 6789149506826970382372) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 12483354682) (lf 127555697705016) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 128655075131446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123534404) (lf 8486421113790339317824) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13503516619794991923246) (lf 6272640659568023879692) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 8855392030659290234956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 8560172037099036901396) (lf 2007229) (lf 2007229))) (node (node (lf 14429905047) (lf 1080983764853276683) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 9150422829054728552500) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1103489670777962516) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 93468823470106) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808796176) (lf 7896071240443822080028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421873) (lf 1116992771199664182) (lf 106115691421873) (lf 106115691421873)) (node (lf 65428391780423) (lf 91268592222216) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424613) (lf 107763145932836) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 15704580202) (lf 122058944790596) (lf 581639)) (node (lf 130303739125925) (lf 125357211287616) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478159274122) (lf 8634058116775067467840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7453313345080875483148) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 981890280943468608) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 837764093523214380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8855419056655101018196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 747680004065984534) (lf 3187075) (lf 3187075))) (node (node (lf 972878684649324680) (lf 1117021358502264843) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559987) (lf 1035926877187407924) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967070935) (lf 1103489671851704356) (lf 14967070935) (lf 14967070935)) (node (lf 3178809) (lf 882795691481792544) (lf 3178809) (lf 3178809))) (node (node (lf 8338730055520019054755) (lf 8633995046589074866204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9150639002936354357302) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 127554489745446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1663115) (lf 1035922479140667403) (lf 122059347443786) (lf 1663115)) (node (lf 4228259887) (lf 119860458373196) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097415308) (lf 1035940071326974024) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007221) (lf 6125012668180596998164) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 128652189450312) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 792716005171658774) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9150548929844295155764) (lf 12685107357) (lf 12685107357)) (node (lf 15772475619) (lf 16443293766) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 1044936275599491104) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682631049378) (lf 102266124582956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 1080966172667084858) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465828) (lf 675616912067182604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3383707) (lf 8560181056392919564330) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548875) (lf 136348502523915) (lf 972870985383084074) (lf 548875)) (node (lf 30239724199971) (lf 117659287601196) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172895966150788) (lf 9150503897146556252218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295879) (lf 14496415832) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 981901273039798344) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7305604288900155785236) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 954875276826345483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 8855392013067104190508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 9150666044325327929434) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 107762206408726) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 8633850931400998748188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058205) (lf 9150611980239078457396) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 2007150) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375437) (lf 1044942872669356064) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 7305766438277950718008) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 128654940913716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489704943750) (lf 963875879145504832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 891789696731185164) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 1080962874132037643) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 128657491050586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1035953265466703944) (lf 14698586323) (lf 14698586323)) (node (lf 8121032761) (lf 765693307895758868) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283269) (lf 1117009265149542484) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 8043600170231632674868) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 16442785800) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 6125057707475405668378) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 8486367065097252634678) (lf 12819292319) (lf 12819292319)) (node (lf 130307766132901) (lf 82472499068936) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359067) (lf 7453250307880231714852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1105992) (lf 108864402407486) (lf 13221568645)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 8412670166292385923136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057856689) (lf 7453250294686092181516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695879) (lf 1035930175722176523) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 8855419052257054507084) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577716415) (lf 111060607123476) (lf 16577716415) (lf 16577716415))) (node (node (lf 14563860629) (lf 1080989262411497483) (lf 14563860629) (lf 14563860629)) (node (lf 16711688377) (lf 8043645206227906461748) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1103489670912180246) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 8560117997202043240474) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 8855301932278463594524) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 8855392018564662329398) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108608643239) (lf 96766150443016) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 127554355527716) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1188959098322862084) (lf 16643981319) (lf 1044942873072304196) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 13690830920) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495237412451287052) (lf 9150611986836148224064) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 8560172032700990390284) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1035933476740448320) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 8043645201829859950636) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8855491114249139077204) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 738672809643114518) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 8855355988668131672116) (lf 105015911276699) (lf 105015911276699)) (node (lf 1818844) (lf 1103509463195516966) (lf 1818844) (lf 1818844)) (node (lf 3391803) (lf 93465870680096) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 9150539909450900865052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 7896071256936496496698) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 127552476479496) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539315) (lf 7969786166841337839658) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1106053) (lf 819740903416971292) (lf 104465416306736) (lf 1106053)) (node (lf 10847144912193109417990) (lf 131952938975276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834058006599) (lf 8855401027962940342330) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545428901930) (lf 6789095450437302304780) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 819754091852234763) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1080980466318344264) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 765693303332274196) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925139) (lf 1080976068271767563) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 8855419034664868462636) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 9150666049822886068324) (lf 16711885015) (lf 16711885015)) (node (lf 3162391) (lf 111060741341206) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 6862999529118679597084) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 9150639001836842729524) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 5534653800828964536328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 108859033698336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 11543863340) (lf 8560172056890246201400) (lf 872488965)) (node (lf 129205167038635) (lf 105565330604086) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745223) (lf 1053947873035092032) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 6125057699778824273932) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 128658162139236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 1053968763756265544) (lf 14430134467) (lf 14430134467)) (node (lf 136904835801273) (lf 7969786154746709934100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256632915856606773254) (lf 1117010364392734806) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023605) (lf 9150404814656219037748) (lf 66524816023605) (lf 66524816023605)) (node (lf 999920078253867210) (lf 1103483073171226636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 8560027925209495666714) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 837755297430192156) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228129) (lf 918834384642572342) (lf 35738356228129) (lf 35738356228129)) (node (lf 9003074085041039229092) (lf 747672307484590088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490139) (lf 96768029491236) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 108864805060676) (lf 11074183301)) (node (lf 1351104630041640972) (lf 131953878499386) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 9150539929242110165056) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175136944) (lf 7010555458514021908492) (lf 16175136944) (lf 16175136944))) (node (node (lf 7600842271574581133446) (lf 105562176553024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 7084369473998944649260) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 9150621000632472748108) (lf 121510330671253) (lf 121510330671253)) (node (lf 1818814) (lf 9933013012) (lf 1818814) (lf 1818814))) (node (node (lf 12416360585) (lf 1080990361923141643) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 8855301945472603127860) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070935) (lf 1103489671180615706) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 7969885237237047148570) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 963856087936204828) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8855401025763917086774) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 104462731952136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 101166210285606) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 810742500255236140) (lf 118760544075846) (lf 106507)) (node (lf 8707709976289488486564) (lf 15301640264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 8855491103254022799424) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 891789699415851020) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 1116998269764829248) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 9150449846254446313516) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 8855419057754612645974) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 7305676347593705472022) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 8486457135990288580660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 16443179064) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 972874282441244704) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 8855419025868775440412) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 918836583665827898) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 6272559594774731063308) (lf 66527500738633) (lf 66527500738633)) (node (lf 3449251) (lf 7453340383171314171946) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 954848891969896476) (lf 108863462883376) (lf 1597573)) (node (lf 1035923583015338118) (lf 105565196386356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 8634103149472806371386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129758144512202) (lf 84671790792716) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 95118293049477) (lf 864790093830291508) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1035945568885194824) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 891794094777696276) (lf 2023639) (lf 2023639))) (node (node (lf 10537312389) (lf 963886877550231636) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 8855491092258906521644) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040025) (lf 9150666053121420951658) (lf 2040025) (lf 2040025)) (node (lf 3293463) (lf 747682203089240090) (lf 3293463) (lf 3293463))) (node (node (lf 990895282651873428) (lf 7896017197248293535772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575611) (lf 8855274924974350483510) (lf 12953575611) (lf 12953575611)) (node (lf 1603336999258325028) (lf 6789032397843495747592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 901152) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 8560199078488010473528) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 119858981978166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 7896125303430559924288) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 90169349013516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 1053942377691824182) (lf 1302673) (lf 1302673)) (node (lf 1080969475564863632) (lf 131956831289446) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8043744303020015894674) (lf 1117021358502264904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9187586568371679461560) (lf 101165002326036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282159251) (lf 1053962166686400523) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 7896044232040197341236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810651) (lf 1103472078591655956) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 6494019610548032061466) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 864776895194464284) (lf 12819095703) (lf 12819095703)) (node (lf 4362543137) (lf 1035927976699035702) (lf 4362543137) (lf 4362543137)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 15301640203) (lf 111063828348996) (lf 73735)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 8855401031261475225664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 8560081960708442816524) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 954868679756480523) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 8855256905078282829868) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 8634040113371674230868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925761) (lf 6272586621870053474326) (lf 925761) (lf 925761))) (node (node (lf 101165137297544) (lf 1080992560946429963) (lf 101165137297544) (lf 101165137297544)) (node (lf 1414164371814563866) (lf 963869282075738164) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1827031) (lf 2007072) (lf 1827031) (lf 1827031)) (node (lf 3506485) (lf 127553684439066) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 1053928081825792028) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 9150611981338590085174) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 8560172030501967134728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309935) (lf 8560172046994641551398) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 94567328710700) (lf 8560262136579375169606) (lf 1155211)) (node (lf 8707709976289488437388) (lf 16643981384) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 963882476215304264) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 9396142092) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 119856096297032) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 981879282807144492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 9150621006130030886998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539944263818) (lf 126454307012636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 8412679166894570913844) (lf 12953559227) (lf 12953559227)) (node (lf 15772459235) (lf 16443277380) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 891813885987192864) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 8855491083462813499420) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1026922976333332538) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803303) (lf 81373255860236) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 1035913685262712860) (lf 118759067680816) (lf 1204363)) (node (lf 58826892337187) (lf 117659824472116) (lf 58826892337187) (lf 58826892337187)) (node (lf 963883583311200390) (lf 9150639005135377612858) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 129207784521898) (lf 765688905285763084) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7526974222789667537028) (lf 1026919677798285323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 1026940568519524424) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 90169885884436) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 134699301470216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 882790193923620890) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 12819325111) (lf 7822284278442500816950) (lf 12819325111) (lf 12819325111)) (node (lf 128108474425509) (lf 81372987424776) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 91270471270436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 12348932152) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 131953610063926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 9150539935839179931724) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 108861583835156) (lf 1941725) (lf 1941725))) (node (node (lf 118209782145171) (lf 1080983766665396314) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 864790089333997620) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 1103492969312894996) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 96767358402586) (lf 3244331) (lf 3244331))) (node (node (lf 1297054836638056464) (lf 8043645193033766928412) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115691389105) (lf 8855355989767643299894) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 747672312316477448) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 8560172045895129923620) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 15704612970) (lf 127556503011396) (lf 1122439)) (node (lf 103915728511141) (lf 126456722931776) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8855419045659984740416) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 101164465455116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 9150422824656682041388) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 9150566961834990714964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 855766396733489174) (lf 3195139) (lf 3195139))) (node (node (lf 118759605059720) (lf 1117021359777448042) (lf 118759605059720) (lf 118759605059720)) (node (lf 105016045559979) (lf 1080962874132201524) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038159) (lf 16443015204) (lf 14967038159) (lf 14967038159)) (node (lf 3227961) (lf 11006148640) (lf 3227961) (lf 3227961))) (node (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 9150666024534118629430) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 111059801817096) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391859) (lf 7010555475006696325162) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 1053936877918584843) (lf 127556905664586) (lf 1155085)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1053954470104891464) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 6272586620770541846548) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 131950455947336) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 8633995055385167888428) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 9150612001129799385178) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 7305739397988488773654) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 8412697181293080428596) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 1103509465343000646) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 891817184522125344) (lf 3408201) (lf 3408201))) (node (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276964839618) (lf 1116994970222919738) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957033582820) (lf 6051207673089068548108) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342721) (lf 891806192090267690) (lf 3342721) (lf 3342721)))))))
set_option maxRecDepth 524288 in
private def p32790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197a3eec7e30cbd1b863ee865e801b1b8400646df8dbe003236dc6db0019457e06c805722bd44b602d912ca28f03b402c9146a34f06748d3516980c645a2872c07b21c9439e03d90e68d6f19dc35b445580fa1152052c0770149028603b80a08b5f19e42d742f78cfa0bda17cc67d05f10856031821488af01f422b445b80fa116a10dc0630435085e03182168433018c10c423f80f608fa11bc07b046d08e603d8238847701ec11d50a580f6429211ec07b04791ac633b86b089a719ec269442180ca10820a0c0610281027e03b809e813b01dc04e40a380ee028a2d6c6790b5916d633c85b48b6319e42d845b38cf216ca26bc67b09ad134633d84d089ab19ec26a42f58cfa0bd217dc67d05f50bce33e82f28d6719dc35946b58cee1ad284ac079212905d603c817482e701e40b9417980f205e2211c065084510960328424883f019420f50fb8d1e43ea864c67d2191430e1ed90c2a16b011485a508d80c64232134c2690d89457e8af8066a34f01c4075817f02cd46962c1802aa347189436251a18eaa1d263ed8748a28b036c8a2519f870209ba0cac62f0d89064e0ca86c3032545be0d3916f0e8206f28cec04101be42ca8b7c1a700b60c148b7471d8e3a1fe439581be884f019421340098606002238dc7f70e3504be074812ea337009c203513181d244c28ccc1cb03fd465e24885daa32b06044ee518380b6460a8c9c01b002a01aa8abd157011546462228a6ca31f1dd4375518d8e82070a896c2812259462e03d828d019d116603e84588e0b0aac06740b181621c1409851898a1a15aa22ec07d08b9461e031828f019d46161828008a2a300bc045473f8dde1cfa89ac05702611f7e09d831e8dff1bfc058473b8ff61f7c32f471780ae00cc03346f381b209ec004c0570de61ecc39d820b0012000c89a46f380ae1bcc38b9150a27702c489d81c2a30703b40d28073069e0c140b3916f23031c4c38f5141801a02c48a086dea2ff0734139477d8ee21df288cd11922c5455e8ab80b0a2fb012c12d917b839a07ea380c701016145e607082aea2bf457c0de517783961c528bac1cb03f545ce02b80d3010e01a48b8c6ef0df145be076812ea24f018c893422780e6089a3b3c7fb0ecd45b602b80d9033e06f409787418e261cb237ec7410f661bf28b5c0e104c20aba8acc07701c209848ac5169851e08520a2c1450785449e14791268f531fec3d447078e0e02c23cac7fb0f29459e15e82daa2cb0af41aa5163857a0b623bbc0df0eed45760b2915ca2c30bbc0fd515d857a457239ec7f70e791cde3f48736a2bf1cb4377c7e90ddd451602d9144a2bb0b6488783548ecb1ff43b246f78ff21bda8adc593225f197c89787b8a2b3012c04e51578dfe1fdc37a477780ee010404e47038162105c38187e90eed455602c86e2a2a72aec1108a4ea2a3019c000812ea29f0114859514d81da1b8a8a5c059025d452638280b08dc71b8c05847138fd21c4a382c7130fd21c0a371c6e30e0944c602c82d7066204bc3ae870f8fee1c3a895c0590066036403380b122561baa38ac29700c60c2410a46e38dc61c540974735a2621cd28a3c1a5025d45160188066a2871fdc39a47758fee1dd28a0c7f90e0144fe0398279076a037489ec1bd016244ee895872882ef01e40bb5139816e0aba36ec0b10dfe1b7439481bea26f1c543ea8738a26b04bc03391338e1e44c63fb86ea8e171fe4385512f8ffa1f72102c07b0409430603e90c08f971fec3e54205852a08ea0fec1fd002a08120bdc07902f544b60e4820a82f703e40bd512b8fee1bfa894c063052e449e0e58214a24b152c2b35123802e00a40fd475b80f205ea373c6e70eb5443e8878764a24307540eb8674a23f0e0c875511d827a0c8288dc09308f9061e0b28186a2331fb43a8c7fb0ea1445633e9114a22f1a1c20984dea22b0b0417a5113a18a00aa888c04b03fd443e3fe874ea21b126425f47e18fc2197a3cbc7ef0f2d1e9e3d387fd0e41442e34686caa213156487646e98dd21e9c28e51078a2e15aa882c51f06aa440e3d787b70ed9440625e851d21ff1e4c87ec7fd0f4d43ee33b85f70d611b9626f84450f46147437287aaa1f3150c0cc50f78a3e43d632f87ab0fde1f82879c4df21e31e4c3cfc7fd0f3d43be39187538fde1d4a876c2ad054a033a875c54901260662874c3830d89439e14a8236a1cb0a4c11c50e389fe438624b84bca1bf004c0138400a1bb0dbc1b990db80f6073414a8238a1b30e5c1b750af87b642ba86bc07d091a0f6c22e50d59bc6379c2178dd8a1a70dec1b950d187021b123bcc779219f1f5438a50cd8842432e2e285c90ce943261bc82c305e5431e06080c7005543160e781d10ce913d634d84f500ca123421050c380ca123420f50c1891e117285fc0f7096d42f62a08478a17719a433784f68d6f1a3c35b50b98a8211f285bc6770d1a1ad285ac05f01c601aa859c05f00d542c634686950bf542be03e848d08a913ee27d866b09e942b603283d3084142ae0fc81f1005542a62a483890d89429e2a486c4a14b074c11b50a3888a183a850c7ed0f771fec3dd509f8c6642762a086c4a13719cc33581b103660c7a84cc4450a45425e07f8196a12b03fc0ba50938cde19ac2e85091895212ac015508f857e0e3c1a9508d83a60a4c10d508b89361472844c32d147d) (ReplayFast.packedGroup 6 0x59a953c29107514a96122914522e2021a951c07b052a033a950d0d7215e4a7e3128618a53b03f43ad529b8aae13da058c05901611cfe39f8226a5330724113529780a600aa94ac57f25271a7433a52918b6618bc31880a4a327033405d9193042d4a3e0d880f902814a36274928b89221092932c48d24c945260cf914902654a26160838705e94a1e0d98369052a0ea2942c69306761ad2941c267056f038405042b1856e02e4158528187220b241b6527f8a92026c0cd527d8a7e15aa93dc56f0b25456e2b7915aa4f3150c2b2527782320bd293ac12106820bd2939c53f0d8949c629f84d0a4df1a4c2fc86b2a4db12b4298526b81e605ca92cc51124b149a631086c4a4cf0d1c35a526587b61082204c5910f121f321ffc3ff002e1022931c04d08da49861ea8400a4bf1d6416c525d8ce216ca92dc78d08cd496629c84a709a5495e1618372a4ab1e543dd85910cb212f2929c4a709a949460fa82f8a49f0d0417d524d8d3e0c7a925c4a509a549261bf86c4a48f0b0417b524586fe0bd2921c7710e8549061fb85b2a47b443c8b34951845e434a4a7c7970ed1250e2bb8616923f14ec228852e91cb14f40b7853090fb15ec01548038f561e5c25f435b8af615e4015435786ae253c36b835b11c91c16151870486af0d5c2ac855b123e1eb43e489430e92200c036806f00e6193414c90ed11ca25443658291019e0aac126887c92a31a3491e4357923e1ec43b786c90d9e1a341ab8950a47f0dec362523d8daa25421abc6d506ad48ee2898562a46b046c2694935853e093248fd235123e24a449a5239820a062291bc74d049d24a62a98566923f48d40388075244e1484291891f0a96126c49485070ac548d603880750a6e14fc49a9227123d48ce15483c486af0d5c4725231845e1862463c153032d0d5e0388073071a0d5c1cb88c6a45f08bc1b6522d855219324a6c2bd06b122d60e682388a4b01d4039922a86b70d6c34686d312a10d6e038807500e61b24365854b0aa6155c1c68399072e24d449488b5118e126c15f835b220614924a1c07500e618a43108943129a48ae2b88610a45318b486852278932148a912c01303f5447e2a4911f0706033c03b8198a4471b043618472a4430f4c20f521f837a46f4043521d809a027a90dc45908ba0f5485c521985de013c1004e4f84fe0a2c727504da04609f48265215806e016406a9215025e485e38786f4a42b061404352138afa185a8c7c543033500d601a842d082e463c03452118082027a907c0790ab2154c067801902e948360d880f902e5482e2959094a4130a448e282b2a40f03f41618172a40b038c901c047216548060d58305229547fe25685370a9e14ba8fec14109d605828fdc1fd070e07f40ff82c505e946d631191b4a3f305cc0bb80ff0a5d46962c291a4a3ef41f42439068a3eb161c33a51f38a8e1b128f8c2650d8947be34c86c887bf0f7c1ee8674a3db150423951eba2c20d4a8f4c26b0801479e3db87ab0a3947963a4824aa3c70a4415751e1893214728efc1c70e2e1cd410551dd85820bca8d0d1a1049500f6075803ca3b7124421351d987821b128ebc6970aae1b328eac6250c39474e2bb85aca3a3188430d51cf808642ca8e6c1bb0751472e1c4862d04e947261ca80cea38f15f430e51c58c561b128e1c7fd00cd47060788140a37f06fc04491bd8dee1caa01ec03d05ae041a8ddc26b080946e6017818122bd46de181914686330c64188867489e3124427851b58aee187289bc087020e1c3437c420f8606451c89b820e89e313c421251b387a613a4896c491083d09c6138912ca3630af41a951af805e019a3fec7fd0de146b617e8348a35700a420151a9a18a07fa8c0c6770d891c263878708a2e7423c8b0c76f0cbd42b624890aca2af13f42b54169826246040b451518a8a1b1289ac6e10e9d09c639c8761066109b613886c104d944ce312862b157544ae1818322a1ab16a4202471b8f4a1f8a37dc0ed033a1be437a86fb0e261c6c397914b02ce06f417e834b07560ea23f4c7e90df1433e1e98404a19b021c3fe86fa8fff189c13947fd8e5e06fa135c3d907ae19d2134c26b04d11fee120809c8ff3019c89991468fef1a5c2ab86c88fdf12641f484bc8fd31bbc0334323a25a1ce4867914686370c6c33683228fcf01bc8ab47e580ca43323f0c19f225513d627a84f68fb701bc8b947d78bba4352097c19f025d01ae032806a8fab067c89a46f3833e1bca3e7c06f22a11ef6027916080cf015c033406980ae01a20b3c07102cd082e02d820a811701bc045416980e205a220cc05d0831105e02e8416810f01bc043444980ea112220ac05d0829107602e841c8837017420d420d80b60832107c05b041d04c602c813082670164099444780ea111a044c06f01111ede3f787e08f471fbc3d147898fde1ef23c0c7fb0f111d163fd8744801b1fa4006475f8fd21d7a386c7e90e191bfe3fb86fe8db71fdc36d47738fee1e023b7c7730edd1d663b987588e9b1dcc3a647af8f6e1eba3d2c7b70f491e6e3db879a8f1f1edc3c747278f6e1c9a3e4c7db0f9d1f1e3ed87c68f1b1f6c3c647bf8fb61efa370c7fd0dc11dc63fe87c88db31dc436c47b58ee21ed23d9c7b30fad1d863ea87608e5f1f5439746df8ff21b7a398c7f90e611b663ff86d88cbf1f9c32f47e38fca)) (q (ReplayFast.packedGroup 6 0x1d6a283c50725994bc63e487aca5df486c85e4bcf8d061a1433f86d30daa1fdc5e78c5707321b2a940c3772501162e3a787590dc21fd42c586aaa5d3018402f8158a5cf0afc0b290f6a5bb0ddc36252d58d2a1b22965c4a90805498634985ff0d61497e1f691c78ae2164232ac6550cae4b828dcc5430acd466e19c9288a1e31a641cc86cc9f930fac2f785909e830fb492a4f3b88c61e3c3e04f398b5e16b40299260881315c4204860a9e5f0b1c08a82f89e5318dc2b9860a9de3004c8cd4ed7809a0292747c07d00f6471a6fdc3bb0f7a37ec33b83811d1e18c4362868d0d92158435a4e8f87761ef46fd8e8f0d1a37ea747c83b1d1d3a463468e8f8bfe1aca6fdc7bd10762194369886c92b315c44a5c593115b497c3e1480d80ee01ec31881f504e91ef641f83bb109a4b24456880d07764b1444688290f7a1504974888d259220a405f807b004201e40b2894b12be088479c8ed706060854799494b8a822074446807d002201ec0108079236a1894699894b0c3a19ec2be86c5120a254c2fd837f0bc622a410181e31e5d1ef696280bf00fa01dc03d802100f2245404289590442257c3de894102ca37ec10d8e818afa187a4acc07700f601e470581650f7a250249fc6950d9524461bf82f291771da41aa48b79c06118478348b1833a46e2456c80d117e0eec42648558a2242da426c68d101f145c35a480d905e4b24406880f109a1ef4458484d82ca01dc03d80790da622ec72d88b70442382c04288ad103b150440e480d905e4b24740880d07764b14973884d0da62074432484d8da6030405f807d00ee008c03d802100f22134488893f010a05947058dfb0442086c4ac857d2536186a426ce5b109a3a3c7a0822110a93a3e05f8077004201e404282151bf534ce03e807b236a01dc01180110c4a34ca72dc6211cb53a0641792c90a6e1504740880d0442213442ac07d00ee01ec0428e47088a2152740c6bf1d0137ee7078dfb06063822740ce5b10bd39fe1f78e798fc638363cd84bc9be71e6c3f14df18c521b12485ce911d0206046f843bb868e21b41dd890b105d2076315881c9a67101423d490b8da638321a7cd331be60d3c4854e0d907621926f7c59312731efc3aa483b870201dc03d82a925a9208615d82da87770eec41f47bd8a6e4b9a383c7b30e0d0eee03b807b00f24b241dd87bd101a34cc7e492dd0a8a21544268165010a382a3dec3bb0d7e4b1496480bf0042085403e807b04421ef41df861b116e208441d890b0a7e3f22485c07700f239e46f947bd84420eec010824100fa004403d890b0f7a3ca40ff91b510bd242e96482210d7e01f403d861b107714dc7a047bd80ee01e412382431c190eee964880d0482004401087bd06fe07ec1e083bb0d824b2403e807b127237bc6998df312160d3c8da883b1e5137be7e492dd10a924e61208011004207ec978881d109920ee41a81e310b1207603e807708f11ef6962834710da4b2441d87bd103a2034699822110be090405f80b300fa004403d8021236a188431281ff05664bc442648258ae2164a40ed2c5068e21b4964883b0f7a2094973881c921734cc1108dee903b207449c82211a6520961a3886d259220ec12080bf016601f4008807b004246d4310862503fe0acc9738825121537be03e807921e224e2699c07b1cfe34cc0c081831d1d34ce73f807700f637bc0bf8e1e907701f403c86c50cca4b2c29a880d10aa01dc03c81651a5634cc0c28d4a8f7b008405f821510763f2496e802104821ef49778ef11e761884426882590aa4bc43698824a5e301dc03d807902ca02147948e0d0486382a79dc07d00f601e44068855109a217c0b28f3a9de309040598fc925ba4bbc05f83bf05661884426807d00f6217c7788854a5df18ac36988649e833d0441052ed888a182a975c4450a394b7603e80790a724b72974c94125cf01f403c90f18aa614ca7f7d0f1097d3f2600f8011068204a2778c221088a3bc47f74fa7844211147d34ef19de20c147e452e58ae20884971c4450c214b8625f92df85b63cae3ac879c9e5301dc03d80791c0e3ca41228f2aa5bb129c29a4f3b8442111479d4e7d868207ea73cce7d060a39e476981851bf54b6e1bf92cf05f54b662a586cca5af152c28f4e7d80ee01e478b8e7d030a382296ac62d04e54b4e11083590c1a4b463e4876a9e331efc2c84e7f80ee01ec03c8e0b1e32061473f4f4182ca24e2749c3270791396e03e807b0c35051636181449c4717ac4324e119cb63d026f9c07700f238446f98e930306388a708ce111e394b3e85a83c8a49319f492452cd8aae1592965c01f002219f433d8128a2e300bc03491710f9d4b261c190f8a58f0e0c1e150f980ee01e487c52c5803e02f40a0850d2589385e0c2817f1c2d4b1605e801f02823a0e2ab85689c233a0c0c28e109be705fc0c08df29c57060c7154f758d22143c35a4e5b9cb606047ba52c38526074c10b52c18872163c53752bf851e4ae295eca8d14f20fac53450ad827a129426884f7215a13e295dc1d903b619d295cc1cb042d4ade07680b0a56b01d424186fea567038412b80a0a56306cc1b48172a55f181c11c52ad851a094c955c1cd046d165e2b88596a5531b4c62f529b8c3e189422a4e719cee121473846fd8d224a6a113c1c9010e1bf4113529b8a164a6a0b3c1a501da) (ReplayFast.packedGroup 6 0x411c9588ff8844f01840328f0b00c63f6406c8031018a02d4007801b0e7e1c5c7e082271cfa0aba113c24104c2094c73482271ff11cfe0cf80d90ff91cf638f800101b2030c05a806500c6018400c800f02fa06140bf8fd91e1639a47a6819f013a05cc120834b0e7a456412b8fc11ff21c5c0e382810e7d1cf600c80c302e60d2c03080651e16018c7ec9017102e45148c286eb208e1cf495892991ff1209e99e86c48997132c200481780ca006413d8287050240349588fe08f4b00043d2881702fe209a3f0c2810fc1209e0328e6903223d3240bc71f00020364018806500c23c2c0cf91c28f4b1b0c2b3854b0ad61c7c00081851bba13f438f85130a1a145c40b8819104e125c34184df0f421e943ca87f30d5610e487152a5818a030c1b083a880170004081800a9bbb018c0328fd9018a02d400d837d07120e0c11b8ff91bba0abc80b4ddd830a036401892a48323030c05a8019001e06446ee809ca35b46b490a52f785120a047ff51d9818a02d413282aea37f031405a91d9055d02260c280889f6b02d4007825b0139072603981c90dbd022606a80888e3f017c0328dd88e1b0424386871e9d4b0074007853f26c13a860c291be9b3f16b4403c66f09a9201602f8db08fcf019402f8dd92692379a000c00100be372c9b2800102a64d323dac06100be369a0c6c6bf0acd001636185668003000400287b51d49022e40286d3100d00069b28001085a3aec0a980058002019497b4001a6ca00740079353000a4d940a98fb500024d342198ecc8003017c6cf9365000a1abc0c68fb526da13740d6854108be121c9aa80630fce022c6fb846d1d423ab40008ec681174d54243845f0a824db40d686af0fce022c75647e7a67a47c48ec8df7005e034c3f3536d80c239ea000c07500aa00028f8c0c5016a47648f882ae8fcf018c75080c5016a015415782411d9e0a243f3408b81a600bc0318ea100aa003c00d827b01161f9c74f82410b5207fa7dac0651d7e00143dac15326c91dd6110908e84131e743ac82de8017018402f8156800b4d9400284cd1d6d001602f818d00c6018402a936d090e372c7808fcf086606b426e903d21aa3ed47bc803301b2019c37587750e1e04cc3ea80050016082420e454d8e321ed42a6536d80ca40c29b3cbcf0d554d960c680b18a9615a2000c0db04f61bfc05886eb0002019a6e8c42f086a37429b1c06100be057a828d36320a210ec8295363886e10e483b5063885a10cc21890628b4b10c42199084831b16940c6936726ca10b4218936d26c6416a9b6c18d0ad54dae0f182df26d324e42cc53658b4a06349b3806526d210dc9b2904ea6d3019483750ad8d3e42b29b3c18d0b4a019402f8dd900be378c02f84291ba64d962b59363803a003c26793618a8210026eec37b02e51cde6ee84291bad104631686c4811709ec0e382490fce022c20886f90e6e08329afc68d0d614d660cf81c2a6ab0074007867b0cf2101281dc0c5016a0ad20c6c5a5031a40ea9a0cddf08c2366281dc05f268106362d2818d07ce01949aa418d8b4a0194031806100aa0074007903b0ac24d6406c81530a2640b4202935b0cf21b140c690311e023d147e7843300e203b481e90d51f6a00cc0e387170dd61c3c36d840d0fa94d7606c80611e0e3ef40cf9356a6b7007400784050c5e10029acc1531ef140ee0a9903aa6af1ff438b50a78cf218bc853535582a64bda99ac305208d3b2e837843b20e516962d28ea580ca3afa2d2d34d08663b349a6842d266a10c405a806300c200740078ecb1cf63a8475d8ec90ac23a6406c819f0a2643542d284051d3e1b142c48033038e1c5c37686f10e621cbc0f481e7037e070c16a824102fa0eac04e838b1bee06041238e8b06c63a929a9c51308014d46355934f8dc21faa9a6c05f1b3d4d2e34a85daa69310ac6e953478aea16ba9a2c66f0cd213e29a1c67d214d4d060a98dcaa67f181430185750b654cf606280b50c8e181431882b28bb31d4416f45d58bb219a42ea533b8a8a492a99cc63321a14cd600e800f0cf619e42028d3c9e2f067c78b52f7a0624ade216902ca1ab007400790d4800f001c20e418d81860064007818d25ee0de40944e159c2a3c840c18e269c2b06140bf8e149b3b114430b4d9b818e007499a4d93834a4ada6c6cd931b3a36340c08d9a9b274ce46c981831b514ce60c2817f1b214cde0f18598a66b18ac3108456a6330df498c53338d1a1aca998c6290b594cbe2b78590a65b125c88b532b87020aa41e45329833e1bfa2d2c01d001e169420253278c624342992c6310d89082638b86eb04121bfa991c347216d4c86349833f0d6900d61e68034a63f44d416c531d915a49ea98dc689225d49fe1c4927ea63314f40b78196a14f0e1c8535317872e0ddc1e253159e56459a989c2a903f54c4634492e6a61f18c40fa925d05e540ae20983ed20554c36007801b04020e140ff471b8d0e1c6c88b431b80c601841cc831aa617005410a53098c2a1742983c37b06dd10561e6842908294c160e3828904194c0e1ea8454a27b06841d7913ca6031a64365452b8a561d6a3c2d121042918ee224863b0f661e1297fc37d214d4bf603980711b820da46d652fb87c619d297cc0b501660f54028802a82d30694076817f02d11c1e383863aa5ef063493552f587124bce0cc918f01e6))) (q (q (ReplayFast.packedGroup 6 0x1be66f385a58b4a3b2a37aca6f0de717c455946e387de0fb4533452b81fe14aa36fc0df24211b6e4c0898507de260a265c1cd03fd112633a826b08231604015440f83a64392206c0d900cd0f068f783a884f70e1498741e7868a1aca0c8c6250b06113c30b416992c625d40f1896482cf150c1c48410825b08bc13741078cd2198c337912100ab0a3c10b4031809a0272000c0010e79002e2a4819a8003018402a805f1b4e059c02a81071d4a4d54030800b00020314031801d001e006c01884331e263bac3578ee301b2144c202840121aa162422f8ee5038e1c5c37586ed0ee61bdc398808903ce380c120812d24c63be4787824309020f4422492af1de5041e03087b5085a3c1a06ec54509a9031e2ab92d4816b126425e408b8d5e181202ac1670002002c39e80c70116041c031805f00aa007400780dd1b7a36c405a845f26a502d601b806f01d2067c06a80b50111037602f8db11b3203746e384cb26aa144c9ad91f081bb132c0cf805f1bbe120403a80631b7a4d54074805501ba09ec1e086e305fa0c146e78513037e070c9ad817f07561b149528dac820f022c39e801d001e041c9a940b58df21bdc38980b5026202bc20686f4820f031c02f81071b61042e0cd8174820f022c236845f018e017c0838d98821314b40ba4107833e000401b80d51d41030e0fd85b28117059c063816900be042c6e3827b0016201406e819f000203a402a808b1ba60f3401f80c3020e0f0405a81bd03921b7c0be81851b82071c6cc8fb51b69041e02f80751bbe366c32640c382d209ec06e80c50186017c00c83ab0762373c083807500e24bf46ef8dad0eb60ea4296830d0d91041e02f8dd3007e0f340cf816901d2015405a86f70e16072436f8dc1038e1b6c6da8109020e0fa416a808922fa366205ac71103221c02045c167018e017c0858dc70e7a002c000840f1b321bcc0b4827b100a03743f386af100a067c07480550c0a180c2ba80b5037a022c1e040b580be349c06180b50032003c0be817f013a027c9488dad04d214ec0ba46f380be031c0b386f3091237a2379c05f018e042c0b38dc7000220141d8816904f603740cf80e900be01546e98dcf079a00fc40083c10e0207246e081bf0db7017c00c817d02fe4ac46d6440f82ce031c0b4805f0216371c13d880501ba067c00080e900aa01bc0c281bf07831cb439487130dfe064620781308217031c39e800b000220143f386af021606421aec185040f035490f410b8fce4cf402f86bd0d860f048ec91bf021636620c8c05f018e374c0b3805f018e0004005873d0fce37a424481690b7e1abc07483cd1a4e209c0c884dd0e3e1de420e4191818e1cf402f85611bc905a6031805f1b79031e0b380010e7a031c005412da67a47c2085c241070a46b2063c42d018e030c00e8019021614dc2a08ea50a8615840ba84551f0a41747a4905709ba146c0b4410b8a2e1434289842d032210cc085812d040e1b6c7c2905f104e0d748ec930d1cca06149ae46db885a064421980c5016a018c00e800f080a0d747ee8f950db605f40c28e7524c602748b5907f04ae3f1c03a84810fc2400a36dc19f0df50d7606280b52076209c2f982af07120e141ae86db020a2064209881e8db7245c209891c86bb226c20988a0840f00c405a8063003a003c7b6902120263f2c06c819f080a43542c48faf0e2e071c8e186ed02fa06143988e530ff6079a096c33d068204b20c8d3551aed04b61d58031106e213c4298831025a0414404915f0706355c7ca88271ed9042e286803101d2018c02a80db00ce042c37586f107560cf439788371002214c096840d081e070c36d86ff040e3d8a085c0db0a2610cc216803101d2018c03386eb0e1e042c82f8fdd1f2a36149ad9201033e1bcc8e186c520960bf40bf92a51ead042e06d803100ce1bb438586eb0a1a144c21680e900c601540c8810b1002214c7ea8f85081e09ec994419181b600c403386eb22861c3c074806306ba4d540c8435d885a3f547c28fbd04f61f520c8c0e901b600c403386eb0e1e1bb437b914300c60074007840126b6101422f859d06ba3d8c0cf91c3011205fc71f86c503223cd21aec0db04f648042b386c50ffa0d7417e86f323be3d7a3fecf811f761f563ea81c7082608321aec0c50186007400c83a90aa61b1c1ae87a5896e19d239fc18502fe386239ec00102064ba237ac03700de03a40cf808901aa1be437a8713001a1bfc103914a89970074007846f09951c7e0d684dd0261042e007801b21aa16a410084b905aa042a38ed04f087241ca0b3c16700ca3e220b3c0010e3e0194031806101b21cf40b3871d033e3ba477b91450de21cbc1dc81c48e3b1c7c00086fb81b200c48e142278a861b120b3c73f0e7a1e9438f800100ca018c03090311fb23c2c074871d02ce0eac1df933522d9059e03281671e9a031405a82af056a18b403180651fb235f406180190d8a41d429e82890eb60d2c113416780c20194785816706961bea39fc73d0e3e000406c810300ca018c030805f02ae1ff47ec8f0b1e9a1c740b3834b0df60eac1df916f208d1bee03080651e1600c439f806100ca3c2c0318fd901b2031406180b50e2e3f041578261255a09047348ff9010e460c37d90468e3b067c06c871c8ffb1c7c0008019018605cc1a5806500c63f6411382870502) (ReplayFast.packedGroup 6 0x116c36486610cda009c065843f0c5a48fc32485430bba05d4869821d26e61b5452e922b0f9a1e248e383ef14a94dce559922b0f9a1e248e3937187de2a1a9aac62926a94dbe19385dd26654db60f189fea6cb1a2487a511b8a92446a7dac62b1f691ece1f78dc08ef71ecc3bd5361842a176a9aec05308094d6e1f79254a6ab030c8ec845ca6a702ec06682aea69b0cbc52e53498a82159a99ec6610cc617423a5cb730daa2d0a321c74b0c854cd610e922aa5bf4b7c2615329820a46fc2cb5183a3061f02987c01522d14c3633586cca5fb13f49af52fb857644d44a152f585761a24370487d8b6a16bc1fd887ca5d30aec16c493992720b7a957c69d06411a4628786910d6147ae1be816f23d54a9634f813d09ed4a6e35385928d6717dc3595299867e1aca948c5ef24bd49de15d832905b149d615d832924c7078c16c5259a3b2115a91bc04b014948ce19588ad0e7d487e15d832b05b148461f092faa41f17e4324520b86ee4602900c6b30bee329a8fecbd70652319a061c029002e030a8ecc0cd017647628f8c08508cd47ae29886650d894766157864c81870f8c1ea80c2a38710042d951bf8f821f0c3ac879b23360b72484c32f121146b629b8566a337197426051858bba19228c1c79b098545f61c686cea2eb0cbc530516f83be0b628b6c5750be616ba8afc66d109524ae082892aa2930fbc870514587b6123422b478b8f161b3287fc38124651e9e3d39226a1cb01c40378357258616fc70450d98d2e19d286ac68f0bb543362f48aaca15b095432650a5865628fa83fc5eb0bda32da831c3812301417688183589f6b0dec7da5051971e1b545a6504b851a08fa81dc7c92455403600b82009fe73cac25e4fef804a1d6a7e5c32f06562e92637c6d518dd3eee1f1845c9e6b0e7c79a4fb5a13a3db633086c89ebf1c143264f358d321b42792c6950aea176a779d10f23613bae2608ee98f361f02765c3e307aa16b2752c31f1d4306c407c81749cfb1fb43a8879505b638ae32e84be9c330f9c2d94ddf872e1b3a6eeca63065228fa6e7c4b10ce91be634686c88b4b169437c4dc18932489c87f84bc9b6b0cbc55e47a78f4e48e26cdc6610d891f5e3eb815e9a67006c062823e930b0a9c13b4983929a443c8b145c1882617024c0c2bd1be525763db87cd0c21255e1f690e29293107c2ed4945857a1a1c2b791ea92870ca4410493786562082495c759104124861fd891d83ee16ca48bc7b70f99244e28b8562921f0fec23e490d80b24522484c32b1751082610484c2920f074c149823e920703648e1463b890a18ea480c54325e923ee06a90cc837306e48fe473d8d061cf2478c509215923160da920e825b189c09641c980b60722450c4332691226e831905091171b044a147db805e1f6a084c1b5021121fe1c39276811300dc044487b8a8234ca43cc37f24e9218e2ef927a825f0164097406b81c601aa3e7c0d30f9d212e1bb90d890030b0c40048278c46250a295c1b50a55041e2e38106901b0e1440648198232466a40bc3471ee91f4e0da920a8f230a4c852460f9ff23fcc2168dc08a23183c288474d8a4a23123a5c6bf0d921b3c33583690a61190e36086bf02de14c433983728a4b01c4039894c8a23144441987d300ea01bc039852512ae190c314894503c6093c3a5878f08ce0fac47d452590661f4c288852510c618a4037807310ae20b4445885703c620b2292c07500de18c431689470a4a1f443c7846707d62402321c9570c5a21fa288c8330c1e1afc288856a8c1f06342a5807100ea190c29087ad0f1a183a321c6230c4e0634419806f00e6183c3c8874d0aa6205c3c3887a8c1f20cc3e9806f00ea1192288c60f0fa6144432189208f1719b41b6478783c6093a321c8fb00ea01bc1f484650f161e5c871850d1255144630787d300ea01bc28886430c461e1c313882710960fac232878b0f122062425c6d31205209e2f685eb120520662cc81e3104d1e1e36989488c871b4c4ae460f8fa6183c038807500de01cc32185251e5218441ab856d0cb24b5440c84650aa61e1c49990fd0a45206634a86cb25aa18c441385f50d661ac42e985d1052e0c2424884e9244216c40e582148c871f4c03a806f1031183e03a806f00e6190c307881990321f42321c06f00e6212c321824c909701d4037874b10331e3c23247d38fa618bc42547d38fa6215a40bc55312651f4e0378073102e206443c862b0c4a255c442852503c648dc3e94879903201bc039890f10f218840f1890d1117093c9218524903318b4319890e902f206440b806f00e6078c12787430ee21494478862511f5209e369888a903f0b2418e4817902e206641686331095205e2f6807100ea01bc03981e3049e1d1c3a187530f1243f43b885930b32149432c865b07da148c16e86d30206205c312895d1242496449b48179212241c92c891290130e5c365480587324c02400c37906d9086614782188ffb0094009820084170c0c10547fb8aee188c2d747e7a53618623f0c04522e910661e684188faf47040b0420b838e082a3eac55d24d91ed602781288e7b125c39e85011fdd1dce81b90430c123fb239fc3ef0b2d1cf6280849709c51c7e39f8e2b1e491c4e29f84d28de717b437947118d3a15d42e8470b94ee179453845a58b4a1f5a380c0e305691bee1b9825321b9)) (q (ReplayFast.packedGroup 6 0x19dca01801d2712150ca0c946311ba4dbc49d81e315ce1b5c587536f98ba1b5c681493b92761b5c677936f17a524ee5d1936f18a123761be85432832190c46e86d7127650345c048dd8c862374a068b46a8c7311436b8cdca8c31564367545f872e0f0ca2ec1530ad5516e2a591b8a8b30fb463c45818bbe18dc706941307ce10fc8f5409982d60df42c093af013246e42ac8fbb001601448f554578932126c66d545584d60f8c8f554538246507aa27c1ff05e5503633e867502d6190c1be93c3281a513c17c90c503fe005c0299451a3d64efc22e544f8cfa048c8dc85591f7646ec8f5401d82d619ac25b801d04d60f848f5944d87421b2a8f5c54308ea024c8dc8559019d190e2a185530c8647aaa25d2f1213144460e69110a89343b41e4544789364c7a456c8ad0b25511633785d2882315fc208458f8d0a163a9c2d38500550fc61f884d4a887014c2019441805207faa1fc54b0d9150f61cf869926fd50ee2a59439887e14728d0c21d06d20f0c1e283270532468416c5437972249d45ef473f87de1cfc77480b4a86b18142eb4cc99a0e50bc664458f85760cac3708e790b161fac16c858f0d554c7e15d832b263d50ce1cb837d0d320cf49bf54318d1639e2a17c62b25fd1ace34786b2a80f3cac2604597a80e165a9f5d3eb0e9d50b61f783ed19011e8e24d87a2a85713f4a14c79b0169145628a935ea84f078c9b747a38f46147a4a5c68d26be1ad42ee832712954dbe15d8571092e1a2c32f87dd0eb21efc16c936f1049509677485968dd31ba43dc4df39be613029bfc2c926fe207a9d6c37d004a4eb289ac1e30576126c345913524ed508e3459421857644d2a0fc099001550761f68e78a5fb177497e478385761a2c3db444782c6065a006c00d090a1e0c223541b87ce10fc23a54198c564602a0bc5710c1950560f189588f471e8c2705413a44e5046978860aa81f00a425b540d8742442aa05c44508c550260f192e8a66b11141f780b51b821e640b187c9266a0dcaa01d37d06e60094a015407a1fa1ee2a02c3df084d500e01484b7257550061f780b527ff3ba42cc53fd87de38329fdc2c310fd4fe61f4905aa5c30aec24c92e0a73700a49cd53f78d0e125c73c53f582320be283bc41320ed4fce3d593d6a7e30e3488548ff800223fa43fc34110fd4fbe2478458a7db12bc33a53eba1fa147a9f4c12303f20be29f3c57307d239e29f2c54b0df14e261cf9388a7530e5c9d453e387d2438a87ad0f521314f860e693a2a7bf15d42d8516d8c5245b29eec66d0d954f6e31485b4a2bf14748af8522a7b31e343cc53d7893242629eac015005210029e9cc2907d230e2949c6790aea4a4a9e8ca8f0bd229a29e7c3f30b654f36509832d142d2f1634286811789243e2a4862f0132243a9e5ca41065229929e4c32f065628ba9e3c32f14ad4e6e01284b727350b46168836c8463006c0ee8231019d4f1620f85d4a78701e4010937ca78311649dfc48f0df1457e0b1915ea77b15cc31b860ca7771a143418b24a77317c42f38b8aa76f0a3407082b2a76b28a42f88a18a2bf152c8af53b380f201ec1b853b1894a43629d7c37d05a200ac9d6c16d26f90b4616782d100554eae0cd80df02b14ea61b793a78cda20228afd15f273d4e961cb83c2a7470a3411c53a185920e7c34c937f06494e7e1cb86cca73b0d240ab4df18cf237c29cdc679059e15ec33a514d80b245329ccc11b03354e5e33c862f25fd4e5686281faa7131a4c164837d06da103c9c4539385920e7c1b7539185920e7c1b647d98f2e1f629c7c3d508b51e8e3d187aa9a17342c2f585f11951342e68585ef196922b632b88aca71b1d143f6538b8c5a48fa6dacdb518e14e2619f881e860f0c1c91dc53f24754e1e5888c6124ea2f529c2c69d2707160433a53818092038404e537f881e0db29bec37306de0a5411c5355865628e2916c67b0c56151496e520f83c62822217c435085e413a8d6d0a10d553ed608188209d6b18a42ba85f30b59344e29c84a700a6013c26a47898daa312a061c62901850c1e3c48a910df20c1a3a5c629241d0c1e6ef83068df718a422d922d01851b9e316922c860f1e248d6874b25aa3cd437d8c4f18922e7c195857305761b9c3149185060d1b9e3c48f35173e0aec96a8c490ae60cac8d68c470bc20c1e3428c45087e1b243678697071a310c24d87e30cbe1b843d786e70fd6147418384d90d551bee8d686fb0e961e248d68f35087e1b24336867f0d2e1b5466f8ce11792336c2b882bb0652126c3f1865f0f6e1ebc3ac87cd0a460b64915816303c608748698b0898d30b241ba474b8e961e268d68ddf0df61be49a487891bbe3cd496a91ad08b2116c06680cb0d9200a4013866d0cc219fc34b8eb504724ddc2b184fd20a2344c36a890915d6318c6348c5d1752078c2b7849905764c7a689ccfb1a262f746868cd1092e15bc15d8e7e9d6b116c01383d5002e18b491f83490a8604a48288a610daa36d46868cd113f20fbc0828eb48f13377c8d686f90f121bee33c862926aa0dec7da923f08b2116c2a180cb0d92193401383e307aa19b40ba86fb0b651e269a487889c1b38348e3537b892e4de61f6925f1c1b38343e04789a35a116422d80cd01961b2401480270cda1e2411c856726ef1b0c2a1817506e54dd624c9373892e33c23c4d1ad08b2) (q (ReplayFast.packedGroup 6 0x262321c7ed0d5508c69d386428133003c36985710b160df44ad93a9179e50cc0b1816f01320ae433682c3273e152c118873f21ee224a118cb07178e2dc466e8cd903c6511a04cc58b06fa0e5c1e293a902de05ac4ad9433001e1b4c964836d081e0a3411c801b00521e24439873f11264cd404c8b89177e46e48608ad723d6078c1f3892e81330e5c1be836d039a076c1e192c90a862d9c8dc856b0ab20264118489397022e245e94873960e2f1c5b882bb03c646823c4c87f0b151cfe24c849719dd190e964837d11fe0e5c1b683c5054a08e48dc801b2211162e00786430ce60b0c164873f0daa312c472858a8e7f190c16482c30cce0ae4339800f0ae21e2436a8893285e258443988ab09322e245678b9d03c61cfa455cae7174630e40f1923291271b543698bab169e23945c4849918bd21ce5a38b1f168212643428e7e8f1315c432182c30ce6003c36a88e510e5190e576800f0c862c3c46a878911261b542c5cb4d18ba2bac5d481e312120aec24c868505b21d5c2c5942891272c3c36a88d511fe190c1be93c314b6126499a8893171222ac4748b9c971315c42c748939682224c4744b73857650523c4c00f0f12003c5768643161e15c436a887291d350bc3158661289a23a258cc39f127d21ce2a1837d1686311457181e311ba310c341849b263e2e7c9d0869910e52c3e36a8a5714c20df43218a5b266a19f4a178a5491ab1a6446a4aed9246003a496c6d50da62bb2491c6d311df1b5453148d98932125c62848838da6339a2c3c6d30daa3132007c00f0cda222444188090cce50bc16482c3057219cc2a188e511de248c46c91890b0d236658c8cd11a0a2f7463883ef161d161e2b88587093223645868b0117122b6246cc4990ae2078c49783ef1782310446c8cc292472da45c78b2f17060fbc2b884991cf21a2c3448b7d018e2e2a477cb7311ba23ba441c00f11122374336880905920b0c33988e51106345c36b8c709107248c47785710b0e515c441892c8b0f33c424b858691df336c5848ce91792313c66f849b11dd332628b86b097130fbca184b0fa4ea3cac05a45c18c6e17024b0c67311cb154c472495b872e475a4aac5431277142c2b5400f91ba003a497d425016924b66308c7318661264467492396a21b5c5c848dd8aae46e2467c3ed0bda3832452c51724cd003e47f837d2786150c007839707860f141b6828d0472005400d88a511734acca2f819a914b150c8dc856b0ab2033c04cc09302a6002a007c00f0d1a026445288b9157a1a341be9335150d22e63468a94914b1a34467488385aa1b5c46e4863a25e218a04cc68d0c86198422f888328ae50bc45c8695114a1b5c04c8c7091ff0df41d1816b06dd22963468661285e2afa04ccc7318da177c04c8e0c9107318436b8cc8801f150c1be800f1112233ca2b88a511fe220c4918b1918e233445ee83ef1fe649d2491c571266a31045808cc311b22f0247fc37d0a86336c5848ce9189e15c446c8883179122960078889119e515c321837d152a23fc33e940302c6248c1f788a4924746e42a5851f0f561e5c05a83ed190523fe5b4933520a1233e3218aaa917b43f496b48a5897a1e4c87e945b0a3d22262a191068b03177428b935e803b0fbca2c400f8c860df49e1800f114a515c00e867d0d7228ac467858102d62354a2688e912b6222445e892f11df15c446c48e9a3721564067809325dd237668b8b1b19fa50dc5ef857128452366345942124e916061be937d00361602467c8a528ae007433e8a2b189e31c462c857111aa233c5d648d586fa150c44148cf8d160aec73c809987da30ca00ec8a528ae190c9d6837d278650bca01801d0d9619d41cf83a10ada233c16a80990dae2c6c5ef8cfd284650da04cc56d02d650bc321837d27862bbc6398bad11de31640f1868b057651543ee80990f7e218c63648cfa85e22e41be93c3275a190ca01801d0d960e8433a816b114a515c46786d712c22e44a2a9453275e43149fa48cf8cea15b41be86cb074205ac0b1942f0c864f0c2a18c7311de31c45a8945528a602649d78c6d218a177c31b82f91c1a504c0c5941a9173313c36b8cea914b117c321854306fa31846828cdf19e21b5c2b88497199219f45c1858711074e84439c39f26fe05342b5458797aa508c9c3458186fa0dbc1b990eb07464a8c2ac91b8801f190c9d6837d2786150c33b94192712500c00e86cb0cea0e8446e88d5001e16042c386d7110624b44aa94271171161e43988e91156509c46c458182d619dc321837d2786515404c8587002a1014a28400f89320df42a194190b021b5c007940d119e2e32007c01b001e2294a27832711fd233e1be86770d960e8433a816b0a86506432193c3281a515404c8b8916be0fb42f18e0c8b030df42a19419119e50345a785811699233e00d800f1126513c46783270001160624c86770cea15b41be86cb074205ac0b1864327865034a2a80990b022d2a46ac8dd06fa4f0c9d686430cee500c00e93890a86506449188d5160e1b5c57148d586fa4f0c9d686432806007433a856d03c6235436b8bc7226a336246ac37d27864eb43219403003a19d42b686cb074205ac62688d5173e310ca2a868b0576126c04c87dd18921efc431492386fa150ca0c893b0dae2dc4491940c92772354a068b4291bb0df49e193ad0c86) (ReplayFast.packedGroup 6 0x150c0ba549b8d7e1b0c13953c980824f2257fc461048e2bfa374c4990ae20fbc2c884450dd143ce870849721e54bae24d92eaa933189c117837106da19c407e81090c39524e2be92409c1f524c70781831e35525e31785b4a92b154c9cf5493830a383a78fc1cb062a3a6e14b82149d1b091c2308a029c4b500c3664e218a8a135a696c3eb0b2134ae6968d4b030a34aa696c18302fe34b2709ce13030605fc7124e139c26061478f4df59c4237d26fccdf91d1a060474d4e879d0a060474a4e219d2e06047434e0f9c4205fc70754918bca2acc55f85df1571523e5598883145517ae3698ab08bcb17ac55885e515594e563698a3e8bd717842f58ab6a37b01149ca408981aa061404491bd038952361bf82ef0791522e01184029b6f00bc01c8db6a9130e0c0cc5487a57608daa42c1b306d247e2a41c48f26050f661ec8402a9034aec873547f8d42181276cc1a11db112061e88481082d01a60178068a8f7004ca3d4355857e0d52a3ec07300e2382aa3dc02708054636014802705a609aa7e8c19f231a452a04cc53f01313f3640287bc860b3f447e68305204d3f4618183011fa151e6022820103f618c42d654778712189c5d1429383a60a4c10a547581c60a3c15a43db891a0f6c213547383fa4664160833706fe013c17a4107820e4afc2d9544f8c46513a8cfc62d233d14c629b85530a6151c6a388b9d065e2c8aa38c32d06562d02a37c105104122b632988aca8db08440fd546b908e00ac08782f4a8d30de417c5029867251a261cc339058230e4814546986fe519e1cc83c2a8cb123c22a52958cfa4a528c0c6252301517e1bf945ea8c70cdc88a545f866e4772a2cc05323ed40a619c9028a8ab440c28f44838906122c840545389de13b495d545180f601dc136882ea42f07ec34990e6826306b426c813083b708ec11b81db0c2d04be0449217025d513e2bb86188eff1e543bf52d9871a4b62a23c57d246148d62a3923489bf125c26f5437885a417aa19c54721d150c615e86e0a85f18b4154864aa45f0dec91752318c4e48c29f4c4590c56486a9abc20103fe498e1c282c106720bd28d0c54b23414906310861897bb0e1c5ee4921870e4fa2407c63312411ce63179240825b0dec09641ef8c6207ba349c37924c5141e29f850688ef1a4c19f880e88eb03649ab420d88ee1afc23a40038e721bc403380030419364e0388d92a85301148895427854e0a8406749298a6e24a2a12c57f083d508e0829166a8430e14362541ba1da5124360864ca833014420054138ab6159a877c18721de459a389c5130e2550361e19403873a0e6c06753ed87361b2a9d2c37727494f3613b8275054208fa4c2c091130937ae02680510325376e30c87910bb5375603b807d08f513e644d8dd51bb637aa09fc13f09f23fcc27b4cd9859633629e5c13706414f2606f80a09f0715e41fa85ac875b0eb480883b51f05081e01b81a1040d4f1e1c1918ea78b1a742eb53c3894e12ac3ad41ef8af607bc2d753af8af647229d6c69f27d94e9e0fd8c39839630e294ac2c125294e86146864c8497088412548e991d24e262808505184d47668ec8458a70f0df4113537f8eb21fd4355537396820fa459f536f8a9e15929b4c3f50952135299ac07900f60dca8e4c62923913fbe7f78236a3ef01f48fb52ef83760dba96bc0b3017e0aba22bc4570af23ce234dc69b27890a361468618a5673ce441352a5851a08da94cc22106a531be2bb85af18de49d602985aca273032489c526385860bd2919c1b30eb548960129224a3ef0f5401551eb88b615e41ea85b2a393005401491c2826303a409851a1890647da89ac2a904de0f1488ec295047d44261f08454a1ef144c26b505181b206749ab5029827a30e49269009852e085a7f9c49108413f261108b149ef713746c94dc79b8e404c21690169bb710ac6ed4e7fa8ae4dcc66f4dcf8b7e2ae231dc6090c7536d6529832f143134163b8860c99df0f4c4234b8f9b6a2e3a628cc5114b133769e38a1c837306e40ab4cd98d3e373a66bc5af0ce20bca089c113005531be2bb861d22f616ba423c2c5058e00aa165c2cb108d04e609c8156908f0b3401540018002211a628c32f143d13ee79782f9058a00aa257c13d254a13ec257842098731a7c88e4bdd82320bea5e9cc15211e2f525d4d02920120ec47bd43ad875a0ebc7b74ba38a86460207bc0f501ee19d25c6c6270d892e2e3499298969b02440cc4b1f819e02444804b0f96062c3a58bc6270712089a587d3cb14552c0e9e493cc87270e4c8e44af58a864342576c4b308ad2bae5bd850316bd112e85e921b08964302573d2cd12112b3e56785050a022bd2567cb030a062bca4b0c9610a0a140464c4961991a140c66b49098da61b546188c5709fe3132474cc250a06310a34dc69b0ba52396947815891ab150c8ab800e91734da416c48ab8ae23f22449c6d318dd165e2cb90989107078c50848738a8615aa3c4c3d30845162e2b8860a846317bc2f58a74801f003c0b7c5430133144c2b5400f8b1608c400780990f12220c2c5837d27520e5c0b1816f07860c9c43982b90cda4e7c2a588930932147c3d587530da62e349318b1691271b4c681487386fa0e5c1e293a902de05ac2a1836d051a08e400a801b005222e496491b9218210148f54789a7f6162a04cc58b0462))))) (q (q (q (ReplayFast.packedGroup 6 0x198433b83cf8bb61802141c0e922a901a633b867d05520f3c03482570dd60d2417e82830612355c06c8d6523be0a041448d6a8507355c37594cf029a352437594cf02a635040cf80d90f9e199c330867d055219dc3758349299e053419282fd0cf203a471186010b9635cc6c38d7d09120a0a3e7c06904ae35a2141c07305051cd62ac86c88dd735bc35d806900ee198433386770cfa0aac1548b0f0ad6159c3758147063e0c840dd8559230d1bae6a083cf0cee19f41548d6f05ae28ac36a8a1680d31cd431686bd079e077c13a80190cf619f412087cf0fd204a40288d3101a645c43ed80690dd6239c9588d5703023542473c0d300de015c6b98d5711ce06840c08d510212361c6c1828b09161bfa3f4c17d0fb634c23e7cd410e6a090469887db030a355a39ac3cf006619e433b867b0482388c30085b71a62361c06987351aca172c6be842d1aee0ffc22f87e90f9d1cd606987170e6a4c126a6c053080d239e6bb84611b0118ee0248128879f18b41e7863b1abe239c6bb47fd80a204a21e7c3cf0c7709846af43cf9aae0f9c35d862d08fa34c400c86790cee090431f863b1c4610b43008d5f1b0e35f42db82531ad2524c1429145079e360231dcd5f0cf619f43ed817d030a1ed46a043cf879e118431d41358daa297a080c6790d7a19f4155862d0e0a462c01ac0772a5609d200cc0350032054ca67403582020a8c01286610cce006407882a90cfa19dc6b78b0f0642085c17e80f325da19e43fe8027002619ec3168d4d1abe00cc01a840526da353c3fc8d46806b19f46da803482034cd497640198032199c3328135020206d47b64d4d8b96192200cd4cf25da19f433c87fd0cee0aa400c8137029a03e45878d551a9a356c69d817f20a1006633e86790ffa00646af40358cee29da00cd2ed0032007c3829335004e004c6a495110dd611fc02b86790cee19ec2028d77258236143008d870b6e00d46be848d0922172c6c08d831aca06b414492b4aa231c5c976536d885a35f299ac0d91aad4bb600982ab2166349a940cc2b0daa32b2869c6770cfa0d245878d229f4719dc33e8349161e35c2711c62d0c91382e02694d691cf1aec33c867b07fe014c23c83d50809219686981b306d9216e88484552a1e19d2401c49910061472424c0fd02e520fe50b936d14b916063108648840717742c082031092216c36a883f11cd216e43282030c52177441d8e0b0f7a40a4432883b04062124008802103f645b442d4e0b8022008492b9517266921262c085e91091217e2b992ec90b31b54468483f8aea1a54a9285d08777059496942039c1620bca9488650b022164705801100f6008471182d503c6080ca8888452926217c1dd9527250220fc11086a71f45549ea8a83970f790eee19e83bb072e545298fc685263d388ea9488451c4620d2705d5291c1621929d4c3772751388e00880211c46549a432c8490b0217c443248eb91d621d2923c339248d54ce0428e42aa63125c28084beaa5b18bca9648eb91d6204aa93d52703fe517a475c8eb11c2234c46488c09c1720ec42248c9844201f403b807b00f202147238e0b088a05944644df98e3e37e2a97c6d51cb623aaa96c54507ee37528e5c07700f6472aa95c01100420802a94c6d50b0123b636a86d311d9549e92b87bd1c4720ec40688591c461602a08c44528221472141c28322a94cd61bb9334aa4b030401187f7083d548e3138e8ea15318cc854552180fa01ec7404d058cda19c42e84743849608846828742aa3f0214234471d8bba10cc38e551d80ee01ec1398077002201ec0108631040209b2a8dc3812a330cf4a33551783f619c42d74df59c2a37d26dfc07700f618c41bd8272817b02fc05e87bd075131a603d8079073e31a26dccdb90c1236fa266c4cd08095456a78837180f601e41bb8370a4af01ec03c837924ad16062c0886caa271a542be85d0aa23216c42c85e3109121f6317887ca15b1b048568618aa1f00a401382d2aa1b18bc2d6550b893611143c187cd0c1554262a39507870637c2403c54507ee201c39c53838d2a4e0a699c27504ee34cc8c55505823649faa81c07b00fa46d248ec63107fa2472096c22f06f604b4a80c27529ff038404f436b86d619d2a7ec6bf0c9153ee3698c56a9f346740ab54eb8cf219f4a7554f787de471aa7ac50d02b553ce36b8b50a9e320ec3de54ef95420cbc52c54ed8cf219dc30254eb84c207f2a74c65b05b1539e35d9188a9cb1af435c806b233a09caa71d427078953862b7912fa25e1642a6fcc8f0da63242a6ec6d513754c462b79310a9b704144ed54d98daa23a22afc55f0d91535e33c867b219d535635c8648a9a71b5c63354d189fa533e35d856aa99b2d1408289bca9970af4a64c22106b1531e31394c2a98b08bc11a81fea98715f430c54c1812209da8f9c67b071247caa5fc5db29760c3c33a54bd852e44a410a90c903aa24441d454bb852e1e12a5cc0f7005552de20590f2a96b4484a5a51ab802a46aaa5ac297061e0852052c049014952ce14b83090f0952c631881f5268d52be31885ae89a315141fb84d099b3336401554ad8be652ae3148648a953123c90952ef836a4bbaa53c6950ba517062f385c09b4b015c02c805d1b4952960d2819d1b45528e35f86c1033148660e59218a94319ec29c86c4a93f067447d549d8a6e) (ReplayFast.packedGroup 6 0x121c697546386f652624c2c383130923562c488d4801f162400753b78cc6558a8b5c54128c54446319916a9e670c54799425784ae4eda12dc25b2221242e071890aa8fb01148cc4fab870a3eaa1f8c54507e150a6a9788eca3db18ac8f653cd8afa529a8cfc2a9233d474e31191d28abf1a5c2af53a18c42484a0d8c06f28f905ee0d8817aa6ef14fc87b51fd80be50a289ac62d2269470e1c093cca22718a48e149498d1e2522866c53726ed3f2e7e591fc8fcb18849d0469b8bde4332273d0c308f1123624692652186139c6a587e50d353db602791128ff309847b6420f86061fe4054820ea09f15042b54d6b86fa0e24952418f836a03cc0c78d6a8dd70ef43624431a09e1bac21884291ba5413e837904f086e3762ab1c6690ce2497278cc56f0bc2140478c5561a5aa54dc49f51f38c5a47caaafc217257e15ec2d74f199e324382a92c3832a49557620990f2aab711dc0a055599e32255aaabc7bb0ada164291ac51324693a9634c939305920e7c75244478932443428f8103088d1fbe28287eea4cf1a3c93355558c6648faaa9c67b24e53c6678c87989a27129c68991a8aaa30414261517587fe101402690bc971f2e3c8ba8a26aa9f553c5a78b91065a2cb2aa7d54f17560cbc5ef554f86520cac639554d867251ac08e9114aa97484c30f86270f21133602884ccaa9348943da5547857a0b72aa2c31f06420a5c6ab55438c5216baaa0c29704351ad6179866d0d6954fe222944b0c1554f634688a4a74f05941aa52ff8c4a4bfa6a9c6231aa548f609e9123247a0b2c9d354e9857e1ceaa16c1e30f761d44a748592a2ff07f4100862d22fd32f6a168c8f07d632f2a9dc3ef11714c760cf81bea57b15bc343865e91730af445c4db38d2a1cd2677c5e1263901960328cee94ff05cc0bc81b50a5d1b8e37192bd14fd00ee0178039007636caa9cc3df083d54de14b91cc9207067c4815535804a00a49ea887d08094076230901ca57b4af437183e914dd54a602891ba9f4b09241228fa48dc71b8c95e5527820a0822a92c33d07853d861a089109eb71a543664f33836e0a5c1d44f279eb638741238f609c13382479982471e4d545e0cc8049032d544611093bca9cb18349688352a0c7189c831538585824a549c254d586b607d4869546981e605d204fc049013d49761ef8422899f07d435f86c3099e497417c4aad955a177c2f38a6e955b29c42f68aac9b3b18946ce54638cc24ce2a10c029032208f29b6c6950d1a180299ac5f70c914c961b4852aa61f009400981fea617189c117837b04e94c16315909ca5db0e1442382f8a5830fbc2c843f987f20372927c37f249d4ad61bf945f009e518a958c2c10672047417b5297843a0d4a928c389032d48f6027804502b9473e1c29250a3930cdc1e1519388fa11e41ea845c9c970e648eb4d8784423fb2121cd871cae38e41218e4aa3170ddc1e151878d860f0a8b8c67926490f66310882707b2185a27dc105262a130a267c3f507fa133c27d516b8a76451633e9420a1a718c42d950518a0245227f4c45123a93eae0f9812705f11d0e31b85730e853dee87482ae9edb038402580a122b21524874916a9d8f0e0c1e24d879b0e3fa41238fb09b0f09241228faa9b070dfca314d81858651a26b9c0b9042935ae29381749acb18a43264d59a57e449c2f994729aaf448410b47e9a166464c3f44d55a9fa159a6a9c5770b6535462438f7a9a9717342e786749a931b246a2c6690c2d105e2df84169a8714aca5f4d41839a094c11c4717a57608fa06dc0db0e2d106e38c877d083534ee0da86cc8ef31de40994d358a7e1352697c4dd0835349e0db81409a4b0f7c2104d238b96464c2104d1f816642ca68ec05f01c6033a68dc26b252d346605d90b297534c2c859490ba61e42ca473d23d22c921961af838921cd1f3e318933e8e130e24048819a8dd7416c2168de289df383c48543af89da13bc89043ad86f621921aec49b282104ee6228c3525d6310a080c54908e501a61d68ba880833b1c2308df6805b00a40eb91c9080d0066034802d0032347a01ec6010c91006601686770cfa0aa400c8349161e355200cc02d00320554a688d58803300b46aa94cf05fa1bac01680190cc2199c316814b1a860c8418f835d233a354c69a86bb0d7a09d40cd92b11a9634ac8a38709007900b603482ab055200b417e90d3239e0aa433e8677005a0bf458783491a7609040208d2f00d2434c35d81011a8a052c2b54101830a00dc0cf88fa80830aa401682fd00d21f3a016c0691a4e04ec1ae86bd0c5a00b4149919d04e900b609d835d299e055401680630cc2199c35e82ab054618b418f90b3002a010410b82751eda06ec08094a9073e241a1aec045079d00b6a67813b00d20a8c15482410296434c0a68147062a348c68d8d25075e06844738d2122d60f3c68c802d06b9239e33e82d7142d1bae02182ab21650f3e33c867d0396080209dc0690d7619e433186610cee0aa4375806111ce434c09d81010ace535424883ce91cf1bac0a594ce8fb7067c26d81328dd71bac03486bb04821f6c4738d1d1a324854a2e8d1a91cf1bac3ed8155299d1fa600b84208fb701a433086670cee19f415582a904820c8458790d31a5e351490a91cf1a751bae3758e228f9f467486946eb84ae01a469386eb00825392375c6790cc6)) (q (ReplayFast.packedGroup 6 0x48540a88ec4851740647b58e5102a21c4213ccf0d04fe3bda12ec4fd216a018c7c08045216602e495c805f0166072c6b9857f0b8e02ac12e82590d3a4674056929502671b2c0e580451ae642cc05c92b90d3a0f3c78f9177061e0f840ad40ad873e1b2a031c045216602e495c805f0166072c6b9857f0b8e018ca3e81330156513c1e880ac8157017c02281cb079e35cc85980b925721a7405987e1058212d440c80b70f2202ac33a8379212a0dba056d0b51dda3bd40a580ac8267017c02281cb216602e495c80b31ae615fc2e380630fc251f42d48eb5216a04aca5280ab289e0f44099828504fe3f92099c2fd233a390405681511b06408c14d829d14c502b68128279200d02ae02290b3039635cc3f08339058251f405c92b90d3a0f3c90b840f07c2209a031c05f008a42cc05c92b90166072c6b9857f0b6e0bf48ce8241015609641898063015a02be8438f971cee054490a8ece815b02bc05682fd09b604cc38c877d082a107483083cb0b52553410040638626017c02290b301724ae405981cb1ae615fc05580ad0d3a16dc17e90b5079e0a2c13f871f09b6106c214900f202645dc2d480628e3f09fc189805f008a42cc05c92b90166072c6b9857f0156097412c82410b8e1a7417e90b5233a0f3c38f830f1c9a39541f088fa9c9b011485980b30396017c05c92b91ae615fc05585c70d3a0f3ca5f830f096a097412c80bb216a46740a893570b5242e488488fb873e4a5238fc27f0516393c7b49011242a05447544313862609fc12090b51df209fc14580ad216a467478f81431c9e3da47548037030a23ea189d0b51e2a3c7c82640ab848202bc05680ab008a42cc05c92b9039635cc17e80b7216a4674a63949b07a239047768ef51e3e050c0a4814b062604dcace8ed10e1241047cc9025200e05cc38f913e9c833934142827f1eca39047f3921502a23a8a726ce5904f2401c7268f6702a248547534e59a04a39647b98151242a3aca77ad0b51dda3bd21e8c045216602e495c85c7039635cc34e85b7017602cc85a83cf00be0f447768fdf1deb3bd413c8efc9fbf011485980b92572072c6b9869d1e3e1b2a776d0b505160a1413f8eed1e3e3f7a1e8c0af015a0bf426d81330e321df420e83cb07a20b2c25a845d21020a148004f819f02406c1428fe09f0309e413f8ffe8ef3426ca5f4487835a13743bc84868357067c0d58f80a29b01c48a643e180fa19d41f094b88a5314a42479108a52b185c94a509b80f2426c25a9468a8f3319c36b8d0e883341d420c90609f2b072ca3c46418c823e52acec37b06d9566e22287b2ab3301cc03780751c8d0a7e14f8962ab2f1b4c63253ad904a1efc3f893669edf14fc26b4eaf879a1c0a66cd3ad19b1395672a8f6f242a3aba6a8c0711aa1565651a8a59065a2a82ac9c6d314c51c0e02e84890e0556462e786caa94b1a749b75479a0124c029b7c2c106720c7a9a2c49b18894a564838272896b19d4259c4b5096549462a19250896712cc015511994722acc1968a5c98e72f7c639838f1841411e02282010aea51e2787c6d514a93aae1f09294916f22dc7874711a42a3aaa2e8d119229515fe34e81cb0e2217448cc82010afe0e14aa643b1a08e136c1d890168837122420d8132a08f3c1426d9046a43b2afc508829f14c945461c083c4a233136c20d4fafa22a1b042d64fa98a6e4dba264c4c9217d3c762b9863728211ed63da87fd0b6511be237921c9e2f032c22a4edd87821b3a76aced5033a069476e4ed59e2e3b526d0d4a51b52067c6d04edf8c4e161476cc22d0c313b4e76981a5033e06ac78e4ed39da606740d38ede9da73b6476947ff86f608bc3ff4d238f22081418e47e99a46172c01487e90172085a424c1b306ce2122505ca0b140a0fb45004e379f5238dc1228faea06f44643554e0d8bc23832817c67b22a13fb61cb837706d93ede8338ff50c12416257fd0371cc23fb48178fb70ee62bfa85dd345217535ce6b990b2a973017c02194b8ab1f04340c940d7806e035c1229136836f06dc1e19138a26f03ac0c191368a7b064c0cd853d2465563616091150cea13248dd406380a6072c10081ff070a018c03d82930582445468d81152375562e35f856aab1301cc0378e449c4f03640698e26ab0f0e5c76351c9873247226f9c5410ca211e40708df2ab0b0fbc8c192c0ab0719b433885d29be711e401884728eff041424b83ef1be510f627f90e30efe10f2ac0c38912f534b62f1856f1a5955fe34c85530d9955f61d2893eaaf754e42ed44d189a219bc39c43b38c061fea0c3c16522ce1d3c3ab87650e4e45941d981869e573cac886557982ca49b2abbcb471322059459851938d861b048c955759286443c9365573a6fe459aa45c011291555c627e92ccaadf0e3ca2a556d843a531aab5c027002e04a2ab4ca5d0bde294a9a2cff3268951560b28499172b51541aa4b1d963a266c0828b949fa303a47e855678a1a1b0c9665565a1be1ff28d7c0d3235d4c5698a910caac705941c688e6aa971d9c1ac526d871e0d52906c6712a8913d625684f48a5f0cbc50d44f58a5e12b4936920d09e954be79582dc8fab12b42ae87d50d2e1b3486c81b310911c5e33686670ce61c5a07dc0fb1a4d29fe53f85348dcb126c37254998a12107c24892d50845047e088811f005534be2be954a890f) (ReplayFast.packedGroup 6 0x4382187c56f0bbe164216bc37926090a763458c9c853729dc55985e315710a2e6f3943720e50a0e3408685147509fe85a815684f3048443c86730e2509b614a871684bb4b0c40f42498c5e0fdc2a28d9e8223151c26b410b8216044412487e90c9e038c48590b3027a010c96a84e902b5092620f84910b9e1b220c1c2490306060474c42499bee05fc71442459a16343483f8d1683a72f0c1948c4482230974088880528e9063630b91c2825f14dc29f84b68223063412e830f0422042c2e685cf000e04bc17b8110825f0544a678278822309740c6919d021604443f48007062a056c18782fd0b9a074c7e3812f2016398475c8f031efa092490a412f9f8e09141368d6d1ee23ac477d9015091a4074097426d84fe09b4789427f9d3a3e6c32082d7145109b612492151d99091672b8df71c5a38e470283b5033e44c20e9d3df171607520c6c25d0fd22e2c003825d04fe107c05d90b325621244088919d218608343f485cf0b9a042c1e393df03aa06342b4814b063e0b24a4c87910486187c57f8b8f14163eda0c6d19d000e09b40e98245031a09da13fc5cf0b9a042c12e8211027a4934333827929e909f673081851ef909e60218d1f2971097612e841f04f2475c2e7810b1216097420f8297042a09f41d786c884fb1af41e442798b9e09e410a82970d9509e63f4800702224f7c085825d083e09e40ea8fa312164674149826d0b9a173c00a9121075e42cc25680b725421f9c1068aff161e52f436842798a1e1ada12ec0cd01762ea2122c6c30d8248fcab389072186484a085c10b002a1c54ac841d583aa08c437a8ab083ab2afc3798a7683a71af435c800704ee0064a3a410b821600946b987152601042e0888155029e42cc05d841f0fd2038c05b80b3233a05242e7800700be00ac0ea81d3048a13dc2ae826d0b9a4f7c950820d1a961af435d810b032619f412e8d2b29a205a46b0425d9a7234fc6fb8d3d1d1a34da122c41f0b9e13b436441ab8916121483e41118fd2001c02383d3022242cc05d814f02aa1084122841e8223011ca6b83d30fd2001c02f81ab02221e2421080c1019a086c0ea81d7276254d2088c1ab1216011c3f4800700be34641e982070b9e535c20f84a50a121adc12281210222448401591f700f601dc101952104da090c4378881111a21c41958772848b081c925933b0d7e4d1c2014207880a100431793468357011c0d590b2837f2d840dec6d316bd06ae1e9804729ae017c05980bb0596108420f82110b9a3362003c05f008a072c1e790b31ae602cc05c80bb2572001c3f485cd03560f4c1658cd9083d06ae34e80b3008a017c823813305820bc41ef954c833b10ac837413386723ebc9ab40e9aaa20414a9740d781ae30c43698c3281af1b54034c6d71971018e4748c5909fe313a02cc56b0d864452003c1cb008a35cc85980b925721a74059919d079e017c2bf85c700c6081c0348fdf00b21a742db82fd01a2001c7718f851c523e5c26d83cd085201bc24484870e06364c06b40078d3a16dc17e80d1015e02b407484db0fb61c643be81330912001c4864133a0c210a420c40e98b6e3c547018f0700de10a475781a1033a3c146a18eda815f13f42b44059808a42cc83a805f01724ae405981cb1ae615fc03484fd0b8e1a7402c8485026641a202cc05f008a42cc05c92b90166072c6b9857f00d23f7c7858f89033e4674734806f00b2018c2e3869d05fa034485a83cf121a1bfc8aa914d0e5203a47a681bf26b23afc0be83b1029e0c3c3bc40ab8c561932034c0af00d2011485980b92572017c05981cb1ae615fc2e382fd216a467480b8e6920de3e240a88ebf242a090412280ab1ff102be0348045233a072c6b990b5216602e495c869d00be02cc2bf85c7040e018c17e80d1079e06f4057815506723e447398ec903f6090490a40af808a42cc05c92b900be02cc0e58d730afe0f3c8ce90b501a20bf434e85c700c6081c03481bd015e394c7148e5f1bee0ed47e840af808a42cc05c92b900be02cc0e58d730afe0f3c8ce90b501a20bf434e85c700c6081c03481bd00de02bc74c8f9701d212248aa81a5035a035e0d58f2301ae3e4a057c06f039601146b982fd2166034485a819f015e408c7568489050502be03781cb008a35cc17e90b301a2467412e8489015e090412280ab200909760cf80590dfe455439480e91d6e0ed49ac41bd80b2053c0a8901f210e40e47c88e73297203dc24483b5033e01bc37f914d121a1ca47aa84dd037a420c0be81090fa60f92103c3cf039616a48cc820126ae48641c2958c81af52fc992852b06c24e42034d0b51fbe3be47ef8f1500be011485980b9257202cc0e58d730afe018c03480d702a24d5c2d385a902aa3f7c02e85c70d3a034405d919d079e12247718e031cf63c040378185076a44f4782830f297e12d485c8089221222da06bcfdf1e2101a685a80691dee052c80c4069808a42cc05c92b900be02cc0e58d730afe171c34e919d079e01a412087e101560b541608819096a081c0a1814b1d423b047358ffb01ae3d3a103ce01048a3bba034cf0b216a467478f81430292052c0348ec11cd641247c58185040d018e02290b301724ae402f80b3039635cc2bf85c705fa42d48ce80631f0202ac120825d04fe09e478f814b209209f480c427f851609fc73790791f1e))) (q (q (ReplayFast.packedGroup 6 0x2fe41f78f1906871fdc5f941d983b21afc1a184170afa484c8578442882f0d0c20b8c810bfe4ccc36b83471845105e5348343082e0fbc24084f3194632c424c850889e70d0c20b83ef09e6328418787c10f36123427e90e10a16324a279caad03b20d0c20b848107de0ffc2ff935f1e9613f40b280b50f321efc187854313a912061f78bf517fa2fe438c830e882f1bd41a1c1d90d761afc1a186950afa484c36583e3a15e52fa1a1c77903b2537c2fd949107fe0f8c857871107de3d2c3b98417068612021f1c5fb29220ffc38883ef1e960f8c651841797fa05942a189d887c71c7c1f78f4b0a36105c1a1c165050b1b4c2a189da83b3076421f90af050a19dc34693bf08aa0f8c33a82b908860d0c63c8c8118ea31ec63e84990ade1b5c61186f9100a152c5d793650a39110e33b868d0cea4354a5a910a86874efc22a83e30d1a19dc22184f306863092279c6d7191d110e21f84f3193e328c650801d0ade0c3c3e0878f08ce01fc2218af7010a274436b94891851110e33b862720c64514a3b86c52ace110a279c43f093213cc30983ef106220ae6588509905613f405a87990f7e1424997483187de126424684fd0f6602d40b287990f261efc87e830f0a3a1856a2d89d48c274efc22a83e30d1a19dc65586d718560d0e1a1880510b513ce24c8bf717fa2fe41f785df0ade0c3c89787c10d121e6c5c980b509fa4982142c77903b242bc14286052a250a160ec90af0ee6537c14285fb29220ffc24c84f317fa32e46588cab197a1a042b78f4b1fea0d4489744f389320a142fd949107fe1c441f78f4b20a63fd4240835109e616f63698cb289e715bc89785bd20cd12061f78bff17f2105c78c830f17e61f0434b942b09e50a1630a861329be17eca4883ff09320a1465c8cb1195632f478c856f0d0235e464d912f05724362142c5fb29220ffc38883ef1af23d2c8299067050a1e447eb85bf17f2059441b86c4850b0fbc6bc870302ca20c436241d983b20a1434684810eff320436b88a51845120674084810d1a1dfc420cca30dae20f64528c288eff3a0437a877f17e2323c6458af30ade1b5c612848d0a16321424d868706862d5415e81e310c51dfe1f7877f14e920ae658856f26be49842ee8bbb25820afc98d477f8d1a22943bdcaad0dae30b499787198f821e6c05a84fd09191bd63468cab0dae2294615463d868e3a421a1c3431d21120633b862720c6451430e86c50ada559c1c4882b0887120464f8c871946324c00e8497088512062c287e109320fbc2218bfd196227645af8c9b057a1a1c3bf44438e321bd42ef84430dae0af459f428583b21de474083ff0ee652442fd871129be181c24c83ef1fea146c7a590590882105c1a8861f20ce15b42c18285225e3fcc82985bd0c7a120220bc3ef17fe2fe478c855717e507660ec910b082d1bd636b8c2c888715bc89786d70d0e309a20bc77903b21bd43b9893f07fe52442fd871129be1e4430383ef208a416428d8fd70882110c14386cb20ce1a5c94590530b7e105c31ec77b0c790d365fe8cb919620d3434094e0906f1b4c36b89db070630ca381c6d317fd1bd63bc87030ef2189c90988310bf652441ff86f50e2120c6ac083890fb71b4c4ec46f5a9be189c1f78d790d89076610e838d0dea076433b868d2902189c831914524261b14ab387db1057320436b8c228fb71f6c3f4cca30dae30a23edc5850fb61f8664786d718491f6e24c87db0dae2ff46588b5f19361a1c2b782bd0efd1f6e5f08b3f185a251461347158d0e15bc8b0458599561b5c61541d98dea0a543bc87db046e076438a85850ee51c569c186b92425161614a82370b0a0ffca4885fb0c2e1ae4a4386c70e291f6e3bc87038c4e1c0c1c092130ee60ffca6f85fb29221c441f78f4b02ca1df65fe87198dae2f82381c6270e062e3237ac2950dea1ae431394870d2a1a3485886c70e321de664186d319011c6638c877399461c7e3698ca48e3352441ff87158a361b4438a87178da6323a38ac3ef0e21146e83290590a363d2a388ccad0da632aa37ac29503b608b437a867720c61b1443289b70dae276237ac6f50e07198c30b46f5845a434436288652b021bce36a89b68a7714ec2288fe9290a14ca368cc9126e232b226ec53709b91ade33485c08c8314dc2a986210d9e49042e0835f1b35173e00091a48a7314e428984dc8b9b536c64845c18aa61b222bfc58328c914265568a7489ef188432544dd8aa6159226dc62f2171129631590b8891b17fc9af448786120a4a089c0010246044a215c57d0c4e187c3c890d4884310b47ea441d8ae6170220dc1f50c62335a20cc34106fe0f0a1d8c62f0761105631283b18a82492218dc62b205d07161c183c883830d049d240c5918a212a030c1c5014e070202fc42d1f11006e1f6856f2ab100060008327082a21a41d88001064e106c99586a300be01840ab810326c6143420c80c500364e9411b831b065620c44278853105620f41bf84972a620afc1e187930dc20e343b2856d06a64904110885c86370ec4193831b106d106e36988608833144c9b1441580c2017c28b815e87cb14dc93443e18a72494a1e8c51908a90f3e8cd82da879b18dc51343b187620c9c00043b190821b544268868875f5314161959c86c33ecc7ce85bf1f710c7e3169144862b0fbc78c43138a02) (ReplayFast.packedGroup 6 0x120420b92d5127e0764402854b071a31fc5d785710d0a479c3db876908821774a17929915e111062b887b70ed2142c22044178902126463d8c8318fa15bc2f08681082e31fc3db87e30dc211043b4879b0fd620145d7848d0d921b2c2a5838d23ce142e3048352891b19b434b8c770a0254c43558103064e0cac9228b5289030afc15e8baf20522d4a220c7b70dc21f343dc9417104a087411081df233e2bc220bcc8318fa1a0463d856f093218844028baf057e1edc3b484170a964b9c8f389cb087e0e0c30b8663044d105e4028baf057e1b3c364838d0cd24a5c920430f8daa320a0ecc00125aa24fc0dd86950c4215f49d09493295242bc9518ddb0556193202cc7b723ce1da421f8353043a474200ec13107fe076402c8a6f003a1a5496a893f100a0e6c21593ef14da4b542a58805061e32346488bb1088a15c415f868523ce126c0638c84861f4b542a58499061e32dc222850b0a3a17743d6942f0f92105a187c49907de24fc1cd92d50a96201418785dd285e08ec53984450ae214747f887ab04422b4415f86850f6d0c3e34a830f14e510ae310857d274252a4857842b08a900765378441190e329400e8ca11e321fdc649444194de12342408c8d1922322c2f08681100a2ec415f84410ae211143db87dd0f9a1efc30892e524f6087457981df233d120624c8481196e32cc2b8850b0bba15342dc8805285e2ef457e82bf122e4b922a6c571088a50442c5854b0f9a43c45de82bf0d121eda285c57109320fbc8e3830f0f7219fc34c86e1057e2ef2240c4d90932142c9fe830f0a021a6434b8481192d142e1f78caf0ade1a0478c912f19320afc7258bb8891b29a440283ef093212346598bbd0ade0afc344829b225d12364028621091a13662f08a70891b12641f78481176e0afc342912f0ada185c3fb843f192e414428087930f6643f40b28615211512061f7856f0d023c6489782bf0fee2eca215c02926c11026310803c80b301641a1cca50daa30a202cc1d902624a0402c80ed09320d0c96a854b081230bc22286e90a3a17743d686490f9218b49728ae088134b542a584990812111436a86e90a3a17743d686490f9218b420bd2e515f90d0e24c83ef068630cc6178c2d1c1a1fdc47443438686105a1a8c571088a12641f7959b229239e43cc83512075105e24c83ef081211142b886e9238e152c3dc87bf0d9243f43b8867f27ae18441a887dc88131b5465b434d888a102202cc05901db324436a8c2480b304c494083ff07de126402c85b70d2a15f496a93a1127e524c2a59465087e42bc22181bb052a1474013934b297e1d6c1d487ab1e6635ec6a38d751a9e0bf43cb848901da06942e880b480b34a041f78059186630b478c87f7184d01660ec805906871b5414d405989320fbc36a8cb30fee15bc9978c9d0f721f0434386e10f360afc15e80b509822ef45b084fd02060ce402c42858fee32520ecc13117ee2fc45fa8bff07de12640ec8bfb088a0a145fc92d50686152c880428587de3c642f08bf30d2e0c3a0eccbf109320d0c05a879321fa1fdc5f98f1917f24b54a1d93a082f71b545f0413182621a343bf81310d1a21041a681d9026229141428571048a23d464786d7184a105c0bd89cd02ca10ac220c49b0fee3212215d0990f62442c402876f071a0d545d84417991e1114645848d1e52142c3e687d1190a1ebc24d868725d61edc2a582bf21e22ec2122c44507de126412285dd26be13f405a879321fa4f9428e428583b204c43468cb50dae2294617417b800236cc346867707062e8c31a93ed050a05ea1a6c6f5026109169f286e882631de4a6f81d907fe04c434a8711048a328c65a81d5061d091638f81d907fe04c438883ef069a09142228db308b2415a1a6c3ef069a111479d91c6869b1b4c65b430fa87e1ba2142cb1f016e06d4712417b800236cc2a190d1169a545ca51940325060f12098d4910bf6105c38883ef026232e46588f190fee326a098c71f0b7a12641f7830f0262058c0b28285069904c67a5813102f63c2220bcbfb17ee2fd45fe8bf9088a0fbc31b840883b3299c53481d9082e10ac0bd848107de11046518ca1061e1f043cd848d09fa12f48a484950dfa324a220c1d9082e10ac31e849909020fbc22081d9082e10ac415848107de076420b842b0ef5120637a84168883076420b842b09022fba215c68d0cee1be42be852b036a4a7433a441783b2105c2be86950d921b2c0dd852b24664a74013867528ca1ae430b44178ef2537c0ec85fb292205ec0b183ff0e220fbc784841707de328c6588131265d105e0bd83ef1e1216f41f78163061e1c7c098c7c10f361ee487e8499244e02d428f84c1088213640d6854d026107660ec86650cd619bc339841708861c6437c92131a5e24fc740842b0c4e439c1ef94530922252238cca6714d2076420b84950dea29d41f7848d09fa12f43cc87bf061e29c2381c025281d12065fb848117e1105e20b86050a35184e3818bfc86872fc428083428a37544c9e690af1a5d105e3bc841729bd14260b280850311105e0ec866f082e1afc279c617088719ac29486c8882f0764a4885fb082e12541ff871107de0d367a580d7088632e4658834d0d0215bc822912f07320afc5dd44438b7a3d2c18786d30f8232943cd8165098220dc4ed8103032d105e5fb8bf117fe)) (q (ReplayFast.packedGroup 6 0x1e6ca9846f381461ba6070864c8dc3484c2be865fa186176a32ec3992a49190e156864c8c2b1854611463d8aa646e230ad051184d184e33e838724d118462a985c10d6e1b3c335869924824a1c29845ffa3f214ca00ec929003917369ad864281db154c9a4401d81da54f400e8a688b7b4584936405980022074315855b1ebd0076522801d01da01642de8a6f14da11dc24c862b266a4d242a585cd185a2e6c98889b68b9b17345db956f13a9173624c856f14620afc34487b70ed249b40b2896a8b7b03b400e8549220d03b6534801d0afe03b2240c10506564c520bdc66d0ce20b1436590e7248103b600e805901da05ec2de85ff0c5615049248481193e329457b89d116b2078c08295470eae1e6ca988c930a17155c9a4448181da007402c862b0a8249242ff817b0b7a142c6568afd16c217340f184808a171264076801d00b218ac2a0924902f616f42ff8a6f0c222014309858f065615b42b79315020a142c4ea81910d2a031c6d9841f1bb5184e56885d1133d18463158541249229bc24c8993100a2c8434293490a965154973838d0ade24fc5ae45ff803a0164076881d0b0916f65fb8bf517fe2b742de89af0ba22ccc33e837f260917460f18105221a1e643ce87bf0eb20b7416f865b253516f64618585800218ac1c185490d8a198439a91b90ab643b4326454d855202aa285c9d713262e244cf417b80b21b9c076c17b01d913a611f8343852a1b2a0bdc17b00b200742c2858d09d24a04285854d0685142e2a091570a1515362a091570c5616f436a8b3f185e153457045bd96c22bf465b854d83c6088449783e72172040403f843f0f0e490c91544e98b1a4a041a184990c564d0c2a0854d02ca16e46178ae1044213a45cd869905820ce469185670ab605dc79e45b98daa29da2c6c5410c5606443fb86490ace156420f860126da162e2be8dda8b0b00742a0805902f60c7c275857f0a17142c1a1457f8a82455a285c4990a1615340b28105221a1e4c87e91250a3d153637989da8a172d8436a8b3e89d718ac85480190c9905ee0bd8bfe891b0e0c2a4918089033cacaa3405980b254f42404355929e0d52240c7e100b200743be8481091a1a342858cab15f62d7c15e81e30a82145c9af894b259a17fc2b6857109d632d2285c6d714a513ae312921309c3430c6ed448d8fd219dc8548481091a30c45af89d9020a0594aba84771775123633b90a9091a13842a084ea89c31b5c4db448189021fa424c858509c230c457d847717760e3c2858cb50c4a4d0c4ec93e528a9142e15f85710442423c3b487b70fee1a2c64d44e18932123436b8ae10a8213844db84eba7e2059424c8b950a96244a274c2bf0ae208841ac87690fee1edc3458c2689c30afc9a189550c4a309c617868b0ae208843db876927e20d4a246c6d708ee2e6a240c677070a427a02cc05929bd0a7645e86cc80b3035c00e87110c2604c46528cb909320a745b082bd00b22bf40f1848d09021b2a246c67f0d2a32cc2b78862890312644028bbd03c60e3424089db0b9a0594aa3910f06a91206000839b073a0e348dc854b0ab22e540b1911e80b30e04a8d8bbd213e00043308381120a329402c89db09021b342ad855929c5120635d838d224a515214ec67d06fe47245de909f15fa12642a086c50c4a32dc2b88221053a0e3420c429d857e0d4c3b487b70fee0a72142d0370fda163492a4059a2d6026c02c41318da629d202cc001120202dc065855b1c490076533801d02620164240848d190e2fc46448c8d100a2ec4142849b102e3212187c4e90ba90a162228285061d123600e813100b212042468a6d048a29ca246c68d193e2fdc6548499088a12341428805176912361a39200850b15cc14244818d1a19dc3108e5b0d961be41ce848080b30074098805918f231d463d8499091a31fc2b886f908ee308c5f7868d0cee2ebc2708c7d21f617dcab095830baa1244274953889c30e3c15f867709c21a24142860922e5138615f86890cbe53943b7822124da2bc40b3816513951236479868d0cee188436586f90376120620b81db0677000439a8f5e83b70a540ed84432901016602c8a68861f322c99a92d50c5a152c579851d25e24b92142c2bf0d124f948f34059803a04c402c8285061e29b41f78499048a0cec65790fb266a4b542fb893f09fa1afc360862d0a9602d43c990fd0a3e058c0b2864f13ae0a44157844181c2066219dc499067611dc5dc433b8ade0afc3448e7925fa44ba187cbf5048a2fea142c3ef0d1a07642c086cb0df217741c681bb082e087414a83a9061e0cec3dc87c1050a1d943cd91b116b20d4c942865d09fa12f219dc3ef265e29c2187cbf517f24cbc142c7c10f3602d427e932080b3327c5fb8059266a4b5449f81d90c5a4fbc6548af9040a1114110900080b300045fb8c9f093223e43468ca700b232a4222857322161be40dd854b0a3a1eb43e487350c22088457c862d1ebd01666538c9f0df2105c10e92c300b21a1c14240598df2152c34686cb03760e343108bf709320c3c19d805906a615b43b686170f5e50e219dc54b09320ae415e8b5b250a0cec27e8321025613ac64a84e10f461e840b2879513a612fc0819288882f47442bf9240861f0e345fb8bb507520afc14a80590ada490200ec131003a31e46418bef18ea31ec24c830f1846) (q (ReplayFast.packedGroup 6 0x3b5c56b82bb25be04144bc4ad795ae26a45df8085020a37da579d4ad052d29fe29b8a7e852f0a5c57946f5a846041437a8756852f031c2ee86490c561ae400e8cd90bde08446578a8d0d0a24fc96a869516b60a5c2a58a990dc61e14a5b909299b317bc66ac5030a0a3352658c5dd1c4532be1088a38995710442e9439586fe0d041ca87e89953054c1e14bf18cf2168c5f84ca7871245c2650d3c90335327e34186810daa315264cd1db0d91325636a8bea991b0fcca8647df874e1f7a57cc6d315f1321661385f118ad084664282112052321a108cc8504221c2a644c85322a12e4e025804f033508466468c8900a617745c98699191e08440fd951b190a321a644cc85172615d42ee8c890b5932366428c8d0e15323e2ba85d2991b2e4c2ee9347190a32263609519190f1b5453185f114a52fce5f98a18990b2e4c2ee94aa98ff1b54529413f896204fa5e1c62f178531f61d293008af70fdca86411f840617742d885b50cde15e42bd86bf023e135263dc54321d131e663b85f1140229cc1108a4498ef454c5074c759526140454f4c2f8be214145494bfb8af215ec08a4bf9819202dc159470b97f21a843858a7497f317c42f48ab697ef0ce4166878e8497092c3a48798825f04bc2b54bf58c262fbe08f87128aab15542b34b3380260ff45f785dd1f0619e410185ad0cde19a45994bf38bd2289209fc69f027d2fc6262867497df080c2ee85b50b5e0ff41ad4bc3840617742da83f30fc5092610185dd1f060fdc12485ad0af6047a5dcc57921752ed62b9941091a31a641d388d0976314dc3624bafa69a288a5d4c029002e07fa5d1c38327312e6ea8b80a129111a6e34d84d989b21a6c5374b93900a049a5c6d20f14412e2e33d84a70ce92e261d280ce8c971b0432541278daa55a208ac12702292d76901815896b717542e9849128492d6664a850119112d4e8ba91ec969b18ac3244b3390f2135258fc0f302f12bfe36a8b4e95f31b544e3490d921a459a08ac11500552bce35081d487230e448c54af182ca1e8a166c2cd27952bb636986d518c915462a891b895c30f7c9e24add859619d2568ca53065a28c2556cbb706562d72505c499280e459a4ebc62b0ca1274e21f91fe837306e42b349cd8c564d0a3b8c5410ee105ae0b589cc920700cc481465f8cbe484a4e7ca45140229b45358a7312d6299c4e5c2bf135f088448b423da57608f2192cea10649076e31081db0d95257634686cb0df206ec4aac62d1cb60cea4a7c39721fd252e31695528f571eac84c44e18c421a542be84e12741252630087b309ed2516110895c9227126c4894937857633ba48fc67b2865245e222849b02ca417429140598ab20162489d44b25c9076e0ed8416803b026400e490d82ca4faa483c695082219d2480c2bd282923fe9a08dd291f7397c81a8461205923e61cc80bd109d23d6919875b11a3156c36647db8eb65222388c1e311710da6a879538818b19bc339957a803b00741b480c5068e4e92062ca69003a0da4062839706e20ddc1e284cd0ab61b3a2e8c17528d24c3c6c044cda8c21eca150c6d31775031600e836912b6031453b85010da6326a0b5c9db0a02273a062c71111a200741b488a5072e0ddc47a816b078a03143ed8a770da6328c57d85d116bd03162a0916b26720a84153939f0cce03120b5c541072e0dc41bb871902d61ae433386610c0a075446a88ff289a13346c448f594ee1c4400e836903aa4e9419386d3179e1734640416bab0e0e5c963854306e20ddc4398153118e4f1c0b5825710a615643c547db8fb6276a468c01d03820da2452c5531bbd0da61b48a6881470384051488186be105a122c245144d0006000909a90fb0004a0644b5800212d2259c001096521e60008f6c823f000408f4871800248f2437c0012a99133e00084ce90d30004976486580025352208c0010821218e000938490c3000468d485d800251621adc00106b5216e0008e2485a3000416848538002509a427c0012805211e000941a90830004a354837800247da1c9c001072520c6000884685970004165482b80022c7a3f4c00128911f8e000887c8893000422447e180024a8a382c0010e091ece00090ec8f1f000485540cf8002033a015c0010055184e00090908b7308bc3d9436986d216e42ab86f88b730da428b904f06d2145c9af85dd109a0c9c3be90fb0c2616e453786f90aa61e3c24b849919251e3e53383ef0f1e13043cc879d0f7e1d64960932f0cb60b6c5ae478f820a2862309c369111225aa2dcc77906d31df400e85b9185630cc1b489b70c260b5c59f81050a16309c47495310f3a1d6449b8b9b0d323cd439a8553185201642e88ae085af19f416b461398460fbc3fb8c270c2a3c643c98c2d21fa1a5496a893f289a17042a5839f18524bac2158c2e86d32344619836918460fbc30987f7184e23a430a86831e321e3c3cd8c2d0d721fcc49f8649073e177458186aa8f67105c364478f8a860df40b39269001d184e2a1837d0cfa184c18f8227001e13f4ac5477f873e475a1b4c00106fa4c1427586670cc2198c46a88ff289a1cd43659241019e0da4875477d94a61dee36b8a748ef30d144264773a32229ca3b8c63322891da62a9891e899b00048dc8559019e446c049918f08f2113c2664719aaaa4bfc46a46fd8aa614c457685328deb) (ReplayFast.packedGroup 6 0x21471940e981d21c2c09a80e90492115c27d84d90c5215ec5338a730d0a1a942b98a010daa294c1bf955324924f4429b8a6d0ee612643ea81c114891f5615f89448d4b04d43ea44fb8bba2d3226cc4d9026b03a41248457026a0e1c45044818a8637c222bc2030bba1a6c0fa81ef295e4f6c3388579239e0144087802a826b115c2f4824901d209e409a44678d061a145e6445788ae13ec31485e9049203a49e88a0d12ee2a043528ab507d2021436a8a5f249214dc5528445016a4f6423344578c5617a412480e90a82492409a424981d21c2c240824908ae245ca848c7e89b303a426c42498902115c33d82490c5a14fc36a90d114a5092648b824913ae1b5431484570a7e120433d8a530a0e4b7429c89ce93af12042bd4917922e17842408a6e922f12043eac0e914e109262408249003912060748bf301d21c2c22b848109f654242f480e90269120622b82030bba1204316853f0faa14fc31685ef0cf61b548688a5c890303a422b84fb13ae17742408629057614fc2f4867b01d22ad4506897715021b5452f92dd0a0e293454d8221122e14e455249d78bd2084451d44818c520fdc4eb90b922b24f6a124c6290492115e074870b08ae12042ee86d5285e294a240c0e909021c2a4ecc10525bd120622b80e909020e24450c5431be213ee074869a89032fcc9e885e9042228ec15d832b0a0a17a44bb84fb0901115e35280e917e603a438588a108ae27641be8543001e37c453749d981d24f4410880e908ae22844ec85e10af629bc36a8a530c5219e4195837725ba4c144b5853714ce51bc53687730e9e126487e915e93b32edc5568c8b13aa041436a946f185a1d5c3cd895b114a54c48868cec91431a9407488a117e5247636a8b4a914303a4385845701d222842a1837d1be21a6a450c8a101d24f42450c5e908ae03a41088a3b06560aec27dc5e90d3625dc33c8629020a1b5496f8a5f07d24b742a08a8089b71b5462444578d4a03a427d870b0d36115c2a18df1070631fa22bc0e917e613ec2bd82bb06561a6c385862927a2080c2ee896b020a51bc96f875707ce1e6c9ed9331221a4894aa4866f0cd20d6c39a804b1bee136c5338457010a29fc57b44fb81d22fcc9e8870b0d3608442f48a3b0daa297c24089770a86541a240c32b149a141427d848107d22a940768a808af70844518412782423602074c127114217742ba80e903de080c48e86130c623e0c5f74127824e1a8457480d701d205bc2bd44ab89561e3a2bdc5dd01d2049c574801d0af615d457986d3196a32044ec86951b66141c45e89ef193631e45fe8ca315eb0afc48b4af3824e08441508ae9a95a228600e8127824e03a410185dd114215d431881ef123a3e0c5fa49ef8a7e2bca2f8c55315d1049e4f781270be223ba4f7c0e90cf614fc4f792dd0a26562a4f7c0e902de049c4f780e90a7e17c410888a10aea28fc55d8a8518f2293c4bc82bf0d2a36cc2838a9f122e2aa4579c5530dfa2e2c574c8490d9927be09385f10bde03a42ee857b156122f634a88088af715d42bd48a1824e17c42f78ab08fab07bc7c18b3317e91c7638e88a11bb11c5e6e5843320611a9e2228221010a391a093d4ad024d0a5e5748c6304422fa2093c297024d12c636a8b48852f080c2ee86950e6a24fc1ce82098f66193a0dec513209d03a62ee82970aea2bcc0de94b1276a03a453482970aea2bcc0de85dd29624ed407486a101ae0a5c2ba8af3037a1774a5893b501d218c433c82110d4a2bd435340e98be230bc54988ef0bba52bc0ef86310b5a0f9c1088a3f057603a44bc867915e906f657981bd0e2e06f457985f1152506f636981bd15e629d2103c6790c5e42720dec1bd15e6321a0dfc5c111e906f60de837f0bba0a5c57985f10aea19e41088203037e077c51f86951b66081c1718675212654e41ef84b10f1d081e50783c3274a0e345278c7707920afc1a9829923ca1daa0dfc297037a0d042ee93df06fe080c17982fb00a2019468241bd95e606f40df86a101ad06fe0de8af3052e084435085dd0be2553c10381bf15e606f42f88afe837f14142f88af3052e15d410885dd0daa2eac15d820903be4ba43ab879b037e150c8709189190908262a193df268e0f9c36092df0206065c0b1918918ae125c870892923721e4c45e8c5e840f2bfc350954f0a0a15d436a8bab138e0aec08292df037f0f9c1f4950d187d06f6352820915e606f436981bf07062bcc1048695052e084410185dd196a2eec57d832b040e150c0ef8b9327da4ba445a87550e9e1d243b287d517fa0e5c89182d08fab0884a65824f02c601fca4441bf95e6082414b82110d4217740df86a78d2a15d436986791776276419582bb020a51bc96f875707ce1e6c2d6910d2a621afc65187d51935082657993b513de0e0c34a8af3052e15d433c85dd0d4e081c0ef854317261b143178caf07d2082408193c725063b1c1e491770ba532be2f88a84840f1a5433c93df268e18bc10383d31a0a09aa103c207283201349e349ef95e627bc9da4ad7a31a10024f7c5dd04220a5c57985f10d4e1a542ba8ad703be32bc97487570f3633646859527016a43844f789eb1a3314dc8c44d0b87d22a1266cc6792a1a0f9ca9380b521c227bc4f585410fab52543ea4caf9352549c1f383e92a1a2efa56bc5dd27be4d1c1f3862f2aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317a30ac57309324bd225ad1cb0e0a5304067400f8daa003a22ec54302320e1c8c7845d032d0b3e09082ce88d315d425a445da7922392196c32d0a0a140c5b5432d96ae14045aa4313a33a481413b42ff99aa2d62007c00f2b250a5e34a8249899219d2007c2490d0a03a43508297013223a4007832715a2565452b8497295a297c2b98413062627fc19690e11cf21e6417f87c70b850cb634283e707d2295416b91ed17720cb2189c38503ea09ec17983e7057239e2007c09904920a5c474800f0d0a03a4355831314b21fb43ca86290d0a295c24b90e12a620f9c0818eb508d24f8c22e8615094a456432646158fda1e549f18a5488bb18a42d98d810ada19a42bc94e917c647b4494873508b911a63d48685185a15cc39d94e905722f841bc82d71b0243746f88c2302c614dc84c8c2886271fb43ca88e9070a300c26783131886309c25e83e9185d0c4e0fa87ed0f2a295c189953107ce040c23490d28b1f11148f842978d422c3c074800f0d0a026447486ab0fda1d4452b896928de285a124c29704921a8488c429784921a8414b959501d2044400e42978132295a124c0990492003c34280e90b1e314c62385010d561fb43dd87670f2a1b4c6328739052e0b5c30a47398cfa0e1498286148b1f026434280e914ae163c3f693890d55163e3dd92910039133e46c8a7084931a845878099001e09245a489c1188e133c08287570f36299a124c0e901321a1439c8b7304922d0c28086ab21422fea124c571057625642c782488e731b4c34280e90e722d145a18b4f0a0217345a0805980b24d2239cc57114ae163c52c44cf96922704a378c46895715c489744698ce2473a1f8c3f70e720fc425580dc859f133c40681f510ca473c9b483fd106108ae167822b06e60eb4a34400f8a86003c193846902320e1c0cd8197251e53e2234cb03001d0446281937a801f003c2348387040e04422f8c3f310610c46188878f0be104460748685001e05bc2348543070e23a435587ed0f2a37c40888929180122ae318914488d303a4007811102de1a1447486ab0fda22ac5ae846915c618bc9cb8bef182e1e543a8868511b21cec2b68a5b016a0f9c36985b322de2d3a60bcbef01d21a1435587ed0ece154c369892d17d608848be835295c7003c0b780e902222d7434288e90d561fb4455879518024c645f794fb0d0a29345714c0191d21a8446c86d3097a035c1f48c3e88d305bc474854324a20e2403c846903352d76074868511d21aac3f686790c5252b49c38bef16ba4d242a988d90e762f362b98a5e96bb2fbc074868511d21aac3f68a5915c71e5424b873b0ae630b49f18c3c91571a1435581030fda1d443ca88212a622d12088c16f14ad003e34280e9001e12e408888e90d561fb43dd87950c2a273400e92912b2d044600780e902221a1425c88e90d561fb43dd87950c2a49fc60046158972305c92f8614822312e434280e90206046447486ab0fda1eec3a888211692497c59f400f8a861a140748c37179a0e1c0cb8163251e22ac0888c4711d2003c3558be515c61fb415f954a82230e1c2a1851302224eac5ae4bcd81d230dc34288ab16e62f34281801c979b1a1461b88ab0d561fb43a8816f179922ae93f8c6311d246b44554c638a860e240cd809724fe48d428992cb022122ae4558c46986f046c52b4c2f840e30da615c62f267e525a234d28f00fe1e0434286a10c6249fc3848097185e30ac6138c3707d211a2615c795092e43846158e18985f453c9ce4c2b8ada0d6c39d816d17dd305e6238c5318564f8c61d48ab986a22ac6124b73968a2b945b98c52869b0fbc1a64bef85762fba609c6d30a0e315a298c04f0995125624a8530981b0b6432b86aa97d309d4825827686b331342e68c3e852f27045f48297057e0d4c1ac838d02c6059462d85310aa64c32400d12905262002601c537063d300652e8bfb907e20925fac6d50da62eaa5f9cc35088a3112571cbe504422b8a5f7c2bf16612f366238ae328122d0a5dcc43f0fa9201e1c3837913591ce639c952d17f6201a432c3851e5e219486986711f55155629b855491f315d45dc46438c56190a38cc39711f11a6e2a487188c831adc320429b8d360a6a016c1cb00591f8e1548d588be30c443f144c98cda17c2254c3d709910c462bc8c8c84db0d9413640fb862203ea1f8c4a907e1218e33e88628f9f3ad43e74bcb870244d25dbc67b1a252d2e147955e805b0054016412d8c4e04b2599c62318dd2bfe87281b0899f20342674865901a2192168d3b305a11076343841c95f71b543698c65285a24b257bc6d315fd2bce36a8b40818b19ac06245f18ce617c42984ae984d62ab6028840687f30fb41f58c00822b19cc1f882c5022a0fe44184a8187464bbc7ad4a71a68a310a537c543278e03cca444a6d8d7e19d407b909694cf314ca988c46949b1a542e044b58d2a12d215bc2bf2991098613082b68bc331942f08c6a81e3057c0788d26941b1a1451a49efa112298a2c7c501092e163a4ebc54b25d5273e0829530928b1a0c3428bca81e30584078815e922f0aec5cb47858ce619b43c2958288370e1420d48a183e604746c047738ae64b4a352c2bf25a515ee1e18735073a1fa2233c68108cd13ee42481b309b349ac17a4457982e300c60692eb18250cb61968a4284932b8c0f18c46826b) (ReplayFast.packedGroup 6 0x243eb40a98846177a004c77107fe0dfc1a083c908320a446a0947f01d2007410590c30dc63eda001c27b064e0dfc00482fb122219c4001811d092a106c2d88cd70c5e3b5c1078327122219b433e90c90ce608f4193837f07920c9c48882c506fe47748b480a8892b09ec193800906fe0bec08e8495041f42cc1bf820e892b09ec0048c6f06fe0c9c8ee801d05f6040c0ea8c3109fa136454a400983be000c637827b064e002420d849506fe0c9c1e4829903822afc5088ab90e86294224ac00304f60c9c004841b06fe0f2420c8291056602cc967871d021e07e41ad82e903e219f48149127066b1a5423485d6801309ec193837f0b6e0cd41e4841905221c74081804f092a35048ac8c6f03aa000c13d80090faf07fc15980290176101420f85df84160072004c4fd07560b543b883ff001232e46488cb3195a177c641463984a64f822dbc37f259d0cd613d832706fe0cd41e444d989b22aca19ac00318de075413d832706fe45648149127083230c4148871d1a82013c2db877107fe0cd22dbc1ff03a2529a19ac4fd03be0eac33e82d504c61dc48688537066a002610590c30012182219acc91195a3294a008c8281530eac16a83350ec21bc43af872d064e2444864837f083213ec07d89b5015246bc0198e071c5e38c48958dfe80cb107c218400384f60c9c1bf800300ca010e17d80432166083e07183c880cb09ec193837f259e000e13d8327041e0dfc8ee8c31075609ec193837f041e0bec08e8c6f0c06181448882c50cda19cc86491dd0aea19f416a8147079210641d89169052213eca7f818d05661ef405d84c908b2000c03294be8007034430185b70c72000c55f463991fe2a1a2f8cc2b0be20fcc3de8840841f083c13d83270c1f0dfc1e445c98b9211a61ef90c72a71083e637860503f2169c0f881f50b52180c2db83ab04f60c9c1bf867d05aa083c0e090290d2a492495687bd07860a441ce84fb0e3a06dc15991c105d202ec06884692a72081c2b0860f193a276c57e8bff177a320c4e58ca4836f057c0db87d6841f40a4893403b90ba0f540f88404801331e46324003800600cc0544003800638ec7738f311f4200ec10740038c7200240018ed480133b940048f9e8c1f183c62384210502000e19a87610005311e6de8da71b5a37646238de48e3b0bd407d8156884310847ec440d9b7236ea145c0d90385082e38e828a81530cd43ae876122861bc42068067235e02a470d8dfd04163872643cf07190b10b47854c63a35e38a24dacda1066a1d7438789b518c603540e14c798de21d8419a4c65a35e39d421c8e6498c7363c6ca91b71b2130de8d78c2f9cea10cc73446099bc2370c3048dec936b368c6d791b71b511cde44d8736919f2a842098ab890fb41ec83586091ff91c5e38b903c8fb340c495b8dca8c8b40fc81a86091fd517b694586f889bf2a1c2228aaa89b30fb48c1925e84f709ec24ac37f06820f248148c31216a038c17d811d216509ee637841906fe0d041e481c104f600744ed8bff040e30dc6178c8315fa081408e8221010a53fc721427b86fe10641ce834103821364814827b09fa31bc1e48495040e17b46d98645186e081438c84df161a038460889ed19860884a9944df892e15d434a8db3073a13f41c6837f0cfa4b542a585610d8a45c4a5e8c6316b6102ca9c85a705720bec08184bf0f261d943cf84df0d162e6494c8ad88c8b279c493887d01c230b47bc45ed98de0dfc1a083c9083213f413d81c120520e7426c8495040e0a642f68cdb19ee27b466185e70c6e30bc1f481030c8a1f6426145ed98de0dfc1a083c9083213f413d81c120520e7426c8495040e40a40e083410bda125c46789ab136a27d44f0868b057e4f9a467c497205207041c6834106fe30bc081810f023a12fc3cc87930f8e1d9420e895318362f6c1ad82bf06a606347e445ed99ca18dc81f4495873a12546d988cf1262304467988530bda18141028d871619233e1c6869525aa17042a58c65092e233c4f98c1917ae515467f4c6593ce33846058bc919be15c4345945725cd1256a4885fb1e8e319466d8c1119e627b40b29379092a33c2632cc650c6e410a632cce526f6342213dc4fd18de10641c6837f06820f244fd8cfd19d630bc24b8103097e1e4c3b28c64831b0d041bf827b0c6207d42f882a722e210041ea846f27aa43240c64c6599d6125c65c81c1205230845ef82bf06a61a2c63282211a1e2c6c61bc2a7186d31be1bf8341079211dc28b86b5216a30c2632c5712839318e33e85db297e449c3398910988f0a046a84c3783820d041bf827b22e218c40fa85f127aa11bc8e14c2d9e8a060472f4c01944e30b46004c31868203c420c4c2f8d260bec27d915909dd30b655e83411099305e1f693ff12ad30063bc8c708bbf177c2b7958497f70fa4209843c97df311c2808c5297730e7cabf4b738d3217025aec11b18c52d66340868318a9003e00786d5145d299e5aa87ea8be30e14533880d03ea09ec179811d0be12d562b9943087e354b409083f084e70ad4139400f8daa003c5304ae38a021732538c5432599299e0fa863305f2299c33893ce94cf07d440682f910d219c440744d9a40e1362495c541259923a62828b5e806b18b403d803491cb05946e0400f8fee003a46cc679044d219649587c28e7331346188c3f0fde)) (q (ReplayFast.packedGroup 6 0x1b4c50742a18c06474a13dc4df157908f613d823d087610d46e9428189f2226c6e8873684ff37d46c6842d1c2637dc13f81811d0901060208eba84ff3a542168e9684f708f482f84371bcd09c630185ae849711cc932820a81e3009c202400380060d0496d80f080070464001423da0b6378c21c908481e3000c08c80f0800709e4001421f8922159a107c6210cbd0836149944e83d70acc1cd83c283d30c0c0f3cf07190a369a0e4c0530805071e29f90d08363430c30f41ab9aa620dc8da4003838e000a054d493289e1802001c34100060dfc05481ab1ec2493c86482c7058a0474310932b07924a9403e41ab868218841bf80f126560f241e1804f021e01f403d81cd255a132c420839508a6209a0a2c4cb00f902a6054800306fe0eac1a0924f2192047463781ab0ff60754053841508320ffca7f86e309f605120d5c00301523d8463786050c460b14927811d058e354c41b92130c05057e8618826815307041a0815f00060dfc20a83c9255a02a42bb86231e7246d2054c15f01e2043c027837f07924ab4001841507fe06ac0d881ff005202a20d8c62700fb186430d807d0b9d06ae078804f06fe0f2495694c723324f320afc37f06820f24956800318de513c302403ba2d23a6c1e2403380a21012004c5a90861000e1bf8341001200cc1a0800306fe19f4078803b023a517c488866d058a079c338954307564cac1e483c3055a45a4424809d260a0ffc37181452b060a6a0a2cf871e96399c4588dd6807700ec078c34106fe1c741e1403b8682000c1bf932b01e2000c0198341265600ec02794fd0c92159c314928d01de177a01dc003291a0dfc1a083c32656043c019804f00761754a7e86490ace18a424881ff0052107a01dc2e9009e19f489392bf23320c5c3148eb5007637cc8f4403386820dfc004834106fe0f24019945f18620d0401989110006191c924866d00871584364403386820dfc1e4834106fe010c88a82f5058e00cc20c40438006191c087814505d20dfc00182a921ba010c081829903be31bc5398a0114d629a45228a77049654c2069c8fd11e6230c43b8815119223da021c003021e191c924902901a6010c0a2c34106fe06c41e140d39a4e0512021cc6f00061f8c154804f03d6010c32390c3249240a48ac840b02060a9445a834107560b54acc820d02be158410f805b01a636840e488ff1b62083c6e68d97035607a2107c20f0606369a107d599041e268473881ab090606047ac40d381a6397c7bc820d205a40d43228c2d08c22772069c20d01a60c0c45b8a8714f21cf453d421f841a3b5410f840d1b5e36546d588ff2329087e71f8f6305161cb437791ae841f016c6d081c91b3207a46d840d384e20cc43b086f1235e3922021c0030552013c0f582e9021e1f8c8ac864706820dfc16a84311952051c0d8804301a507ae2d480ee81a7034c3ec41b18366527492440d380ce369415482a5116a0eac86e81b129e2034c6d08d99039236c40f4847f0f6606ec2aa81eb1bd1034e03380d30606321a021c04f00060aa415288b50fc645643238c6f06820dfc1d582d505fa0e4427d81b1008618042d480670fb210c402d81471be2158429b80d31b4236640e48de91b6207a423f81eba43606aa0f4c0d52275072614082891b89034e033820f04e2034c06c8e1e80870aa42f9869d01de010c21841c786820dfc00441b792c233ec67484ff196d019e2108dbc8007000c1d582d500ce30020c6c68b2ab903bea20840480cf1b4c55d40438682360c1609473028e0c82019cd2704fd002600480428007000c1a0837f0086000c004c3410b6d000e0c6834106fe002417d811d12220b1416386710ce643248ee80030d42106442480330b62335c20d8067106e1afc29a81b68067000c004818d003a0d041bf82fb023a244407483ab014e00cc1ff94ff0dc610647c38e671bae21244588f4a814f0d04307403386820dfc17d811d12220b1416382b92192477407483ab0cfa0b548b484190ee2150407d826d10920a443de9209108202ec07083cb0f0a119c212820b0e2e0f9c97c8609186e00cc61786ed095636dc8018fdd1eae03bc0e4406786820dfc17d811d12220b1486491dd0be100ce0f5821f0066071c0f48731047a1bb40538066843f087c1818ee4843f0cc413887611c621bc48d741eb9daa3e7c019823d03d207ac10f8f271c1222c471e423d8e661cc439786ed0516318a0c6c341001224441bf82fb023a43248ee800328fe0f2433883b1031a24a40dbc27b27290026004823d03ea0d041bf80f1a05203c40db83c6847b00240fc81f103ea0d0400180e906fe19f41e4841905221c7486d82b305d2043c05980b701761e3c1ad823d062240a48938335084a0a842d583d5249221f429b90cd04f628ec518841314690a8600481f506fe0d0400183c908320a4415980bb0cfa07c40fc871d05d2043c059835b047a0c448149127066a109410581c1125209ec150423d801207e41bf834100061a8420c871d021e07d41e482910566034405d80b7028e0ba486d915903e20eac33e82d50b52169c30190b9205217249248537219a527490d827b047a23fc24ac6d3177d09ee3698c77153e2aa44bc8a4f15ea2a1211ec2a10fb2083e1988c870ebe1cb43ae870f26b2451c7914009800651fc1a0837f07921064148871d009e) (ReplayFast.packedGroup 6 0x77c221871309f61c2a389c0990e25110e494875d08861c4e00d829f853e14d213ec18d05ee491413e809912521c4c0078abd14ca2ae45508a411422294454a85730d0e0afc3ba937522c11c4e2bb884886ab0d544bd427d831a0bdc0ef924504fa1c2e0078743157d09f60c682f501321b042bb888b04fa13ec44d427d831a0bd4445843f0132491445f860323a60f9c236827d15422a5453b84ff0e2509f6301870b04fa0a7e36989ee84fb0ac475c900b04fa25e414f8968917f063417a888b0aee0264360889a90832104532418d92520632446c62123a2185c33483428cd74aac9d7823686ab2af45088a51150e29dc4678221010a39120c6c18d06aa19ac406c62b007919ae1a08355031a187620482eb801e28445558abd12f62a845208a5113962a1a0c6c35506821874335820707e20bac406904f09fa4d242a58559111a0f9c4208c4f175a31b462c818d1865223631485b31f7647b2420caab152a25ec520956f14a120366a9882707ce10fc82784fd0e272aac54a897b11ca2942335c3550c3a0d0414a809914222aac55e8ab91482294413d9457101a223230ec341064e003c233944f104e0d0c21f866b0e260a541038b4d05d617746a983e72692413c2a584fd0daa1aac26787ed0f2a1ea425e851d1515135ea6e90e1016a27a214ac827289e15dc31482950d9e520c42085b286ab0d0426b8a650682135c1aa80990c1f1b5c36844d786820d5419384d7037a14d226bc341001e0d5419385350a2614fc22184d728860be229ac9090a69110e36186c10e26183c289866f0886135c30e91ab0e651d0e55e8ab91422294490e874286ab0d541758341040e22fc3ae46138c261c4a45fc35505d6081c33e85770c46185c939889b8c063ce21aac34105f21b041d9800f113622c461583e706aa22de36b8a6491630ecc3aec00f0eb9226e389866f04e105169878144911b15cc3ea480d8cae2034343868917a121de9b48ba890934904420c7e525550c662be831926960f7425b45ff97be33f468b8ceb0bfe0afc24b868b0ae2458240ad4c725aa24fc11491cc8fbf1a5449f95370ba50ed66e3805f076a1f623d2c1bf032d12b625690d8822b1a643ef40bd858a02f408a4785a1824d2205ec78501791da632385b28e2b2fb436b8c208da3345467e8c2119d6343c5ef85ff092e1c522ffc9fb184231cc5ef93a71a0d14ce87e908a80370074a4885330dae319c6368c590036313a299cceb1a1e0fb41aa437f8bfe14cc33581b30d99018e1f386d106aa018c36b89c9175a31b45f68c6118e20afc0b2837e80c70f9c1aa95030b9219fc06b86d718da3164627806308264494879435593f633f46108c7319d62f7c683835519711b4656c8adf13162bbc57e8b09161a2c441c78355a1c605941aa44c1989e200c630434386861bb2206c40d0da110d62068769102a1e949ba84c10f321e4c3df8765086a34b4420480d901a306a376c6ed0d9517ee00e840d0bf5210660d89f51a0255e45ed45fba92217ec73388071e9606047c348159996343460c89f317ae33fc58989cb19e520364fa8cf71a02333c4d78b14900f27d44f689e7003627ca3f1c95f105223344468915119225023aec7690dae1d721a7c2fb0d82186205ed2c5017a20a4466834f117d1f5e7098e871bed1e965e48cdf19b633946708c0b0f4a515c38ac2bf0e291e965e48ce916121dd46054785aa821b2a2cbc3ef0b2d1dce33492408ed32bbc4e48bad188231645f68c61139631c23b0c6d718d91d7668b8cd317be33f458d89fb1a0e272c610460f8a7e19ac334860f09aa51ec8d588370c2d1cf6406835a8e6f081436544ab893212aa399d0e70d95183e00b86690c1e352430c82950d9d1cc630c861b0b061152397c177036634ea14ad0e7052a0ea40148f168e3b1b5c620470f825a012498546f18c4e1862376d1cd0d91191e13587a48c8b19b430b84c929061b22307d4650c2d17c6a4186ce895f155c2574351900e26f44e289b9137627041a889be895f143425745e18502007229dc49b0a75175ea3284550d9e032c1e045d5999a33d48288ce28b93173c2db8675005242fa2dbc5cf0056484430b45b18da61b546358c57197a3c6462645558daa1b4c5fa8c3f18be313463582bf09320fbca70454f8da632521acc00f06b22bb229dc1650a4514d657686d50a6a1b4c5f5453588ce1b4c5d58c5f18d6178462b82bf093615bc9a7936683b7076c36443598da62f3c36a83590bba1784526851a89f7154c35b87690a764c3227cc625213913d6312902e89b34df40ee946889a70dcc241946880bf36c402f8f8483bb032411c8482835715dc0ee81aa89570fbc77592c089230234067448386da06cc1b94461819a086a229c4d30cd65112034c06918650e568dd839507fd10ee36a8b9c872b10143348394886b10d4603443987be431ca024437832e066c05080b70eb510d66208bc116021dd4668442f8b060e56a10839483d34bbc2b4419d833a10bc0f4905e833b42140ce905a83d310a483940678fb207a40334415aa0209ba206c40d082a3382210c50d0a9e13d220cc6250c2d10561f483ed199510361f583ed197d0ec6161883128420ec21e5c59924f60fbc66643b18ce220c41cac44f23a90dfe31b877280071fdc001433587fe177a18bc6d312f10c4630285de8607))) (q (q (ReplayFast.packedGroup 6 0x53dc55141bf8ab219a43638ec704ae4a0c00b87e6812f2a245488a7925d62a2a005c01b0cfa002c0b38097003609e434a81be84f3006c171800f001627340b7827885c7025c00d800b139a076420440978036002c1c3867d0c52089a005c01b00161a5404b81bf82320e1c33e8543231e065c0df82c705f209a498740978036002c34a857502320e1c33e8543044e1e941638a6c8017025c17185fd003604641c3867d044e1fdc005801d08e246748dc928b04150b8e00d8387040e025e1718a6505ca0b8c00d8119070e19f42a1816f21f2066c0cb82e7012e09a443493f5004e19b447a42e7a92217f415883ff081a3e1c1dc901485cb0b8c00d83870cfa150c113816f194e188c13c42e3801e006c08c83870cfa150c113816f09f21fdc0cb86230c4e066c22e928f279213f40ab832706b10b86301841a80371fdc00d42a18c42193214fc60109ed0a5e1cd893e852b2ab46a682f884f32ae45208a51157a2a54555827b14221a242b984990fa9074621f91b48037006c0e8827925aa24fc0dd829500060ea214ac62d0546193213cc01b149a09e400d81d10ee20a5414f8a51052e000c15085fe852f006c0e882950ee209e414b829f000651e214bc3850d2a52c431881f511561f3c9ea84e904ea1054047846e84f3006c33e829704f10a8636b82e317590a5e25386b7052d09e614f81d10ee2006c14a82cf1b6611640ea86950e5e0a8413c82e11a0e2f7c4fd8cfd1a2e334c0b2849b057e1a2c2b890f484f30a7c0e8877100361a5439782951b66116416782a105c21b5c13c8003175909e600d81d1052a1dc413c82e3857e1c744e48c5918e23184345857102ca126c87a42e180061c52150cd0d183227cc67f8ccb02ca11143028f5282bf057c1068f24853f074400d800304950a563b883850d2a19f42be862725aa484c5d8893f0a520f8a125c815001d074600181d0845b1a0c50641d18132006c0e892d50d2a0d0ca49800f0a96154c420415f82be18120e8c01b1252074400786950e6e1cbc0dc41d18d2a15f4ab081ab02be176a0dcc2b114222af4528897b243a2aac11081651e6d06ae96a857d0c0a1f7a0c6ca8715562acc55e834d152905e65488aaf15062ad418a8a9c8037000c00d40bd8da62a4a00dc09902f2006c0c6800f017a300c73f800f157a2ae45208a5112f629945558573057e05942de418d82f205ee00782ee82f3006c1c2867d0c4e2ec4001818d02f619f400d838509f205e40d581d129222a5455980bd1cfe1b440dc81c98dae2eb20dcc2bf0e3a0fbc897856f0ec106ae0c681d10e29063600181d10372063433e801b070a13e40bc81c9035507460bd84088393119c2aa41b982f60a6a0d5c17b08122bb20c6c17b0cfa006c31383850d8a153c30094fc82f7006c2bb86f1045208b4001817b0cda1bb20bdc1f51aa619f41c284f9239e014408783b3106e0f620bcc01b0cfa189c1c292728037000c00d40bd817a2f443438bda817b1a243458cf6803706340bd867d003619b416384c90a8202f439a930505c20b9c8c98777037102f600d84c9031a05e40078a650c1e006c0c6800f02f6048433680bc831b006c162866d02f619c420c84510e6610bc22687e682f7006c26482eb003613240bc82c50ce219b4339817b0e660ac42fe9491031a07245328a1103a206ac30741d185d2029412141c9839205e400d817b09920a7a0e4c18d02f2006c0bd94910bfa0ac4162866d0e6619cc33881ab05d20294121892c835714fc26a834f10ee07220c6c179003605ec264832701320bb20bcc003003605e40c682e5040d063631786710b5e16cc1fd83f310622074301417980361324175818d246e006c17482e3058e13240bc817b05de1b4c36a89c713de13ba0c6c01b031a1324175418d8ce2188c3228d5280c72c340428cc28037000c4948063031a19f408e824b05e2132c0ff81d100364c1492082ea8037092c0c682f100c6048433e81ab003613e4007424b849606340908063020600743008b4d0b02003c21a424b831a0484031824b001e006a125c18d00c604840d5801d0bfa0a5417986c30d82047433e83950542467412542a18cfa063408e8121052a0bcc360806303560e5485c41ab963e02941ff85fb0a6a16c488c40638006063415085410c5e03b40d580630ace112c9c0864c80c706ac007818d021e0a8410382f101da18bc2a08121023a19f40318c2a83570634150820705e203b40878bc30c5e1504090811d020619f4a8185c91aa61fec33f83e7041a180c0d5888d043a159c21f854b0ad613f417b84c1152a130c40187930eca2f4a17bc2f70f421fb4355959515a21b54267911714bd0bde3ca87a90986135c5458a470a762a22150c2a112520baa150c577031a048415092410fca19aa177c8b7157d0a860c682ef03e215dc3118617021e217415042ef821e048408e8d5307664f5441b888c852b0a540c682ef1ec20c9c08181530242137417b904f0812003c21a801c85ef0484176c53500350a560c682ef1ec20634176820702a6137417b829505d50bde0c682ed040e054c26e82ef116109f68ce8160831b063417a86c105ee491413e8ba908860dfc4948409209e1e142898b5286ff063417a924505ee09f42218ba9261e1b0c360861d0aa6184492c837f14fd18760c682f5248a0bdc13e861d0887) (ReplayFast.packedGroup 6 0x3ccc365412786720b0433e936f2a8a1c0c80440bf83ae0d6c05f821680cf002c19c90290d320b0433e831d059a0c841d28127024204740a38143026617f403382f1030a07b421c85e104d63534430863304550616005869905820ce41908147023a04845d481c109ba42fa033c5fd00161a6416083390642048433e91dd0d86050c0a3856509e2019c00e41458c4609ca099c00b0672049c34c82c10642051c26e800b20520ce434c82c10642049c0a18147023a0484166867d026607c413e84390c060a043be4133801640a419c82e105621a641608127023a048418e83a5059a19f48ee86c10d861da4337857706b6521c03b81dd0b3a11f40c2412780162dcc0059263248e04cc5d4814506720b0417a86c10d320c741d292ab022a0b340b9867d096e070400d80450096014c0939491003a09fc18b88068267002c5b9867d00160b0434c8339059a0bd4360924703e207e41398145205209f4301924703f207c419c82c105ea1b0c360926302660d6c6ea818484fb168c3234273aa0616da0a2c00b24c6491c34c82c1028a2e2c5db85a307c10516005833905820bd43619247028a014c87b414584e6002c19c82c105ea491c93181450d861b049bb85132886159413e844a828b002c923827324c60ce416082f50d820512139c00b06720b0417a86c3248e498c43b8699059a19f45fb81f103f20fc405995030872180c06990b30b4a2fc410541dd840601dc0ee425ba6ce1fb43ca86d50da61ce2126c6c10c9108ce6038445182908ae03d81e980ee02cc13941dd848651420e0c67d235106c600f8023096d063696a85291d01061647687e280cb019400e415f8c02192a092c5830bae4742091c9bd138a26fc4db89c313722d6420986e480cf54a4140400b8fee002c0e08066822725ec54380851421019e494806681171a5437040698bba4f342f2406780d2002c1bc82c300ce4fd492b867d0a86022c0b38ba90226002c1bc82c300ce4fd4034867d0116059c5d4930f0a8605bc8c78b93096e096c0ff90c523721b1c1b6408b80ce01a4045867d00161a6c1bc84f9001e51e2045c00b06f219f4033854305864fd4045826902320de48c7408b80160de433e80670a8601a416193f524ae2ea40458113824a048c08990bf099643141b686c70acd022e00583790586019c9fa80690cfa089c31a8ba9261e150c92b869308ba463c5c981550806022c00e825b0b9e06c4105406980160de403384810016019c9cb8067023201a2050c5770c461a5432f40698016019c1bc82c327ea24840fa8693100219f4113845d0c46169c2d085ab231e055400780a1237202e445a836d0d8e174c92e820b00d1019e005806705ae057a0bdc10f023a00aa0afc06702f6002c1bc867d09f1049e1ed861a80cf002c161837924ae019c09381850016019c093867d05861a540af818d06f208ac269829324ae043c08e802b08220f7ca1a418d8cfa18c40fa8575059e03dc3b4415f8016019c09382c306f2495c0af8185927e4b54540827082bf002c0338127288e003c16191cf1b0207cc120818d04661a540af8d8105860de492b8db31502513406780d11cfe077c33e82d5003a075420695391f0e3af41758e67006e061489b82f6831b002c09382c3239e18120afc2c306f2495c33e8ef1052a0f5c224412780ce002c1618379031a134c0af853100160b0c1bc84d305261a5492b867d024e043c08e84110cea42fc1ef85da82bf1a5400582c306f219f4a56857502be19d409384a92736354c26c418d80ce1a540058d81031a52b449f92d5289a0b9421590da831b002c400815f05ca07340c6860527990636161837905d24df20afc00b10021a5416183790cfa15d40f88675031a057c9e6418da6fa077484a40678016019c126818d0c5a07a401e42718c5a1b1c19d41e985860de492b81f52192054c13881e90ad20be62ac870484e318b4326418d849a0484033800b05860de4269822f001e2284087818d0c6207d439e8270849b019c126862d0c92002c03382c3239e180217bc9f313e227844f3859713f10bb611787730b710936126800b0586019c8e785fd05da003c0c6d491157a063455f863715710bbe1d6817485db0b0c8e78d81114208bc4a883af075a05d41d080271de2007421182eb0ffe1c0410542eb8dbe082a126c00b00ce08ce6c081ed1142495c3094067849a048400582c306f2134c171806709b200a40e690c9275e054c0a78aad0c020074211828080cf002c1618379049a134c149811d021e0b8c92b867d0c4208d411985cf054200ac30b913926a648441ea90af28d2470468e836f0d8e15a40a982eb14ee019c52042eb8daa28bc0338a5285d307742e8424d8016360491b82c306f20934508897b150e2a8455c808501322a541748373090605d401390df084629dc1f484131cc50ba654a8a11150e2a840ef821d049e1d1c3cb93e314ed09360058693064e0b8c00784670c420264150829905d2087436a896914b229544ff8a570c92021428085dd049a4e3435542e9a89e0b92173c27f14a50b96161837906e6120c2e842e392460bba162cc4118e21114630401ba18a47d2005c92900360e1c005887f0232493c16382c5283e49fc85381fe858f0e1c43f81190682493c16383c9078614f4130c04b04c109e631684b4812f025c2238aa714fa)) (q (ReplayFast.packedGroup 6 0xb6c7158bc6829723a45b84139a7b247c2099c6970aba12b49cf82d282431a8400781210266034c1a4814b1aa6188cab3831307e615dc40795030cf21a5c76c802b01ee04e20a5c00f0ff61a846a98133024208342bb80a10c06209c856846b1be105163618276828704b4026930a826724a4090800f289e08bc00781211aa6513c00782290247048c1ea88268257184430141238bae209a090c00f024208343fb80a08243003c2bb81231b3a0482093c0b52aa22882090c00f1aa6048c09080d30cf24c141c585770a820fdc3508b0f06920f9c033924106c6209c3fb846d08ce15ac27e86ab0fda1d443ca81271c1e130c51988211439049e4b980b512dd043e0878d528247003c6a98121021f1844087404b9aa64f540254121801e1a841d9409f882a027c05c823e823b0c94983410f904e188c32693532605034e350801a80fb141405a40678bba1fec0744065a54a513a025d44f104e08dc06693028037002c40c800b0d320ce400d925706f20e7c9c990c90d263a949c8881f02e2072c08e81d72585006e00d80c7001604cc00dc00b00ce0b0419c81150d32006ca56804b24c6048408e831f25aa24fc33e8db30ee209c42b08ae9004602cc8598064809724a4033801b295a01f45d4800b18fa4aaca4982c106720454987817303be40a434c867d013212dc9c181c100220474022804b00a621bc25286c10d8609348c2856b2196007413f84fd0fb2034c4f889e713e650044f040d38daa1a8c1a8407d80160ce48ee86c30ad6019c00d94ad0cfa002c1608699067247743609029248e048463e8db32a7254a400e863f05fa0b540a3815103ce19343ec805f055e034403e83b70db21d8c199407d833e0b5436a81c30e5a1d7c198401b8016019c63e82c106721a6433e80d324c60e143168121021e047417981f5257207b41908439028e050c03e801b2222048a00dc00b0d320b0419c8c7d25720c840a181470cfa04ac254826b0035048e574812a80fb0a7c956807c81a7002c5b9812300ce034c5d4930f00160b0434c867d024e413c0ed801b013212da093c00b0d3219f41608735280a0ce463e92b906422ea4289814b0c0200749ae820a81a7002c16083390d32491c8ee81270d86034a095c6010bc1048e33e80670c5205740bd82f11762002c81482c10d3207e419c8c7d25720b340f88145213a4764052812104fa0c840a1814708724aac09181b7086205aca6c8afd19062ffc3538ca4824719f4033862902ba05ec178909d00160b0434c8121067231f495c82cd176209f41908143028e04ac0f881f9028a10e481485690a9610c40918cb317fe327465289db0d0e2bc2091c6d502462d646148c2715e22f820bdc00b05820ce417a86c30ad6002c19c82c105ea1b0c34c8735022a31f40ae92b9059a05cc33e81f903e205140bd855326921bf20bdc00b0d320b0419c806718fa057495c8321029613f404c82f50d861cd40f881f9059a04540b9867d028a10e49558629205209f46b2915927d211ec2b3854b02f60d520c2c3e921e505ee36a82e70245057600592470242019c63e815d042e049c07693ae82bb002c19c91dd0d860b04923869901a70c840a3856a80cf1fdc494867d030a034c0fa800b24c61a6416081210ee22ba403381ed02ba05ec003810f03e60074234820a82f7002c931810f03e607b41c2833920521a64160867d063a4abc9e683a5223a051c0a181b10c6607a42088ae102f506c600586990582498c087812103e607d40f6867d15d211a42f0415d830a034c0fa860481a7002c1608339022a05dc0c2806720521a6433e80d30f2205740d88121021e04748cc944f045609f431781dd042206e20eec0d7037224b444986d50da6153c1108c4d187e0fa47fa41b1830a034c00381dd001505760c280d3000e002c033821320520ac41608339022a1a6433e85c70cea05740d881dd023a0bc48cc85a71b66427406780a501c9077619c902926023ccc0ab415d867240a409093011e66144c0ae40d3801640a419c82c1022a05dc0c28699063a0e9495580d30242019c957867d059a0c6449181b881a7002c19c8699059a061403382c10cfa0bd436080d3040608ac5d484b703ba00440e041dd80ce034c9e6800b2052061419c82c105ea1b0433e8699059a080c1158ba9096e241c025938310c247f418e83a5255604540bb8db32a720772115c57504fa16b2101c00b06720b0417a86c300ce034c289845281a70614033800b0582034c1018021002206c494993568407181433e806700160b0419c8699059a06143c783df1e49077606b827f15f206e2069c00b06720b0417a86c120520ac40c280670d3219f40ee8021002202cc0608e8f26ae16a41f8953901a642cc1da88ea83bb002c19c82c105ea1b0c0c288770d322fdc30241d78966218a0c2c92900160ce48ee838503ae1e4433e82c100ce491c090810f0d82061481482b10c0a077403b8203048620ba0eec0670016491c090833923ba19f416092b1021e1b040c286051b661a642088647003a54e40ce81510415075e33e800b05820ce403392b1248e048408791dd0d820e140c290290d320c749578319074a08ec15886990c0a077465541858d3215d4494876880cf019c0058133867230e4ab391dc80cf002c0338f950016019c5b98127a48e04848148699024e) (q (ReplayFast.packedGroup 6 0x53642a5825d0fda1fac3ca87a904fe1b5413e8b59099e04ec9e99373286214742228be284ff1b54530412b813e150c8c4804b0c7a043c03383e70ace15ac2a584fd04ba1fb43ca87a9025609f636a84cf097a04ea12ecc9f0d5504ae3ca8a91016a2a9a025c7fb0c46027c08786790d42089c1be838902de04ac025425b8a5e295211cc845065e20d208ec39f2601027e04c811c8093012404f41238a7e23c208ec10f0142034c11c825b02461fdc08e827304ba1b4c4498af90daa153c5b98b4f187e31ac62f82bd0ae605942c3873f0f6e4fca12ec32706f62dcc75241378d320dec1cf825d27210476069810f04b61fdc13981230472028433c86a1275e33745c78c5104d6125c63e8217023a1b545b9827d0f2604da13ed0fd04ee290c5aa8a5e84ef2d04abb93d7168d048e08780a1047209dc091892284b7043c12d8587021e1fdca6c8679014208e49d78c7d04fa085c08e810f01a6096c3fb80670daa2dcc5ac8c4b17ca31245a184cf14ce1aaa13ec10f04b6028411c82770246161a12dc10f0fee5364069810f0fee019c12d8683092e1aac3f687950daa04da08ec69905920dec1cf93931e6a4e2c293811c84b71b5412d41239aa631f4308812284ef050c6a9425b968a07a44de424d92121b4c57c86d5189a07a45a74239849a043c050823916e61a84369892d01ae224c57c86d50e72313461f8c5f0f320fa4042844524b5090e484825a84734ebc12680a118fa08e43148699021e034c5b9873523d612bc212824304d6337435086d5099e294c52a813707d21e643c68b8f14b629544b4858f13fd09ce341868116b20cbc5bc4243821e5364126810f01a6028417e80670daa2d6426786ab0fda1fc43f587950f521f1c3cf8137188630946228c4b186a31242098bf3213215cc27185c306463fda09bc4bd097e4dcc08289b707d226e205fc6690ce219e418e8243026e02fa135ccdd0a02314212bc105079d093608780d3049a188c33c838b1762012a126c0a1073e4c0405042438cde483211fc789271e124a11dc547174508de2a18383173508ae07b87b484270e64763420382a232820f9c54314de1f6a0f8c13d0a1a23e20a5c383086d043e40280a181a6028408781c0814302840b780a10406003c33c8543264e07c40508203001e043c0698067036e1b4c51e800f165a2f3c5cb814b2ae64d9c08181f30fd9080e31181f1014219e40878c7b17e907c60f884fd021e02842a192cd02de07e63698c7483e3028433c81f1071218c411341f18da602840f8800f00ce1a1435587ed0ea2043c0698a2915763ed40f9c3830ece150c0cb8163141e532c0db8a4e83e31b4c31180a10cf231ec08788ee83bb18c41c488d883af4b3463a410f8142075ca8491f3021e003a0ebc0a103ae0e2424041d7a75e18a40508679270e12041c1800f00ca1932090c6310241070e27e92cd065906de2a18383072e561c2b58ca9278e095c0708fed056619b49f6416b8da62d9a093c6d316e1048633c8c7a814302640938a330142034c0e0812701420c9c09080d322da06dc4b38a3d142628ec14181050ae61fdc9d28a35145a125c4c09530824f028406981c101320284069832b143a286c09081b70656034c19381c301a645b45128a270ae61a143fb93a5143e285424b82bf1cf20fa450c40a18132049c51981270132028427e8e8314d2140c54440a1824202840ee81d701324ebc0b541dd83ba075c050916d0132049c5e2862912de019c35587ed14f21e043f58a8f152228142b992f503e20f9c2d986b71516126c3fb8a8883e347c422289291515077604c812701a62872093c1dd0a02141409384fd1d062eca0f4c10503e107760ee8127014245b403381e903e204144d083e9133d07c632a8e7d0d5507a60f487ed0d56195c34089d9134d07a63ca955112cd077609380d303ba141459041dd81a6049c59181d7144e02844c6812100ce034c8b68b2b0d021aac3f687cb0ae618a433c81dd15820e048cf8bb1043a4b8c59341dd80ce034c8b68b2b0d021aac3f687950f022c841f490e3016a47c459289d3164d075e05081b781324ebc0db812082d7253c5e5412782d6049c0698964824f034c0b58685014218a409080670cf2075c35587ed0f2a286c50c93e307d2287c093853723fe4b7486880c30841075e06981c389fa14142808e8316ad05ae09080a101324ebc0b581b79aa615dc314944f0542185c15492a50c820e5c2f8416b814202640b587f700ce1a1435587ed0ea251bc3ca896d12e24f8c4b5416b8d4213f428281b71d0605aa0dbc4fd22da1a84a37874f03863a0c0db41c38a02141427e8e8309ba325c30a8c928143026406980670da602845e38b2d135205760828bcf02961aac3f687510f2a05720a5cbc70a0a2eea050c0990da62a4c34280990da6034c03380a116ce052c5af86ab07d21fb43ca80b527c62e0468c8b7a8143028436989790d0a019ca3787590fea1aac2828cb502420264369897900ce1a14a3787590fea1aac3a790fd0385072e2b9931e8387141427e8c8118ea1374651895b093242640b28bfc83831b4c0bd4133820a501ca3740a18d421fec3018d530132437c9ea820d0c4615dc09080d30cf2028496a92130266520a0dcca9328de25e20d8c38122e105ee8528a2882e7504c266417196ea05944cb415d9042) (ReplayFast.packedGroup 6 0x9de46886990d924c042ac8b888493026412481250422063402586a10daa26e461a801b05e22d02139c69911a22552124c6a10036092408e81248493026436a824904e60494108818d148609dc4b482d5238e1f0c3ac942314ad0b561f78a5684ef312c4e28b7307de04145058c5c84931b541398a27024a063444b869904ee2d0c1248ac30da60b545a742499662141c1248b45168e55dc4894277944e0844a7b87b921fa2dcc13b42738daa09ca124c67b094e1adc12442738c0e04940c682730da650a4531869905ab23440a64273831a04941c582730d321b4c531867b0c4252840ed4273831a295c0928211031a012c1f78273142e20fc45c427396622b6c13989ac85471464857415fa88e205209ac62129260a4c0454125831a0494096c2c316050496092818d1e1d049609285ef031a31fa092c6d5031a1a8417282d50692003c0258a2f0d0a1b4c53186210c221fdc52c8ae314ae554c09a812d05c2057c1518255024a490209ac969107e27fc379813485cb063436a86a10016285a170c18d001e04b412542c38d42002a0c6c80503190a569aa8a22831b1a8400580970382063404b83271b664b5414a855b29e2211a0c6c097064e012c350829529e206341ce82c30fd218042ac8d54858f14045bb42c3877a057a09dc589027508b69fd82c6840b1b54609413f804e04fa0dbc779003500063398000829b18b419d414b870e4fd2059c0b31911050e12d8a86825753ac3fc40f380f60e4c102409782960e5c1ce8097009601a4095892901e605340a192d5036e36cc1cb839d0706213c03c8077294634ca0dbc6272a4652a44294143809601a4095809702960e5c494814d077e0e740a186a10bfa35c40f9826718f50536025806902560e0c04b86a1003654740a58397125203cc4278db3009601a4095816f02961a840a1804b0bfa01a4095809712520e0c00d951d072e03cc427817d038a156493c814d02aa0ffc3718fbf1e12375c4818f8681e70e0c4c280910d7e528c0cd80f32465052e02580690256025c96482ee812f012c034812b0286052c0db8635123e0e0c2a187f710e646e427e854b26ce1fb43dd87950f52025a0dfc3830d96198411341b78d42012c034812b0286052c0db8397073a07cc9e491b910e605bc302851b251a0cd20dbc3831d8e1b2c3678bf90cc206dc0f981bf044d052e02580690c7a04aa0a1c805009601a409592c90a8618f41c186a10dce050c3fb818d05c20e341ce839b072e1a546d992d5045a07cc06787e90f6621cc2a5808d0c9a13f40a988c702de1b8c35c86ab0296058c94e87ed14da555c350801b128a0b0c35587ed0ece1ea48b2845685c34b240c6839d237215643d986010c9d0b0e5648b2916c62ddc5bf8b39144e126c22282bf04421f541a985730eda2e143d789d725a9063649f82e68287050c17040698d42177410880e90b02524403486950afa0a4c365818d0c321ae4a5d412b8586546c09542c385ca04ac02585eb05860bd43698a3f149e25e454282f7038e141c29c8abb153e2aa42b8849b02ca1e0c3d542f792f22a4c0dc83ef0eaa04cc3df86590b210bd61cb837105dd0bce4fb8c1d22ba340a174c1c70fee0bcc1c682e9057a458c677874f0eae1d943cd91b12ada17520bcc6a1003605e2179c93f1bf60bba178c01d0a0a07a2177c3810d9e15642ad8853078908be11794630f150b96373812a85a71a8430042c38d42006c168412b900a0b0c169812b05ca0bc429f82ef06050bc618181e30da62a4c527953b15090bbea1687ed22ae4d9a174cc0f0a0230220bccb7111d21732095c2c305ca05e46d980c7127e1c6411682ad0c9a1afc2b5809909fa1aac095942d0fd905e604c82d305ca0bac161804b0d421fdc174941505c205e2175c2bb057a28b2174c9fd140e258c37a8a0485cb0b0c350801b14360264350801b14261a1450e85cd09fa3a0c17242e78d9e15642ad87b302be0f12172c6a100360cb2170c7f705af138420442d385861a8400d8397052a24fc16886d3141e28fc55b81e3126d0b463698a288587012c16185ea859f0ddc1cb88a527524c5c5fc8175004a004c01393a305a10b0e350804b052a006c04c8a23149625d454687f70dea2a6214fc501092e4d4214ac39727524c5c15282ad118a1b3a140c50103d1050e72d83970d9e24fc2ac855b129104b6117812d02861c3c00983e1246219c4177895084ff0cf41c841c78cf6189c0e3427d96ca0fbc5b74273820a4daa09dc3eb003904ae50185cd14090456a879210821f082c0aa903c81431eec92a932f151d027e35086d51826140c06b404b809645b408789228097012c0b7809e80970454069810f0096354c050811d02750456025812b064e027c08780a101a619e43149387275e16cc34c8c7d0472085c33882cd022a0d6c31e875b0e6a045c24881928097027c0ee804a848718c446c404b81a6043c095804b013e0284121827302771fdc49486d30daa04ec3c9873884e70c9c1be943c8487034c087804b0c5219e404f938702560284350869921be0f9c2a1863d11ea33745c78deb231209ac8f4827318a20ae424b8e790daa2f3209dc6d311261b545e7854f099e2d3c5aa8c6a8257027c0b7810f00ce04ac3fb8929048504ae025809f0cf218a49c3863d0a86043c0698067231204ac2d985670ada))))) (q (q (q (ReplayFast.packedGroup 6 0x49a0b5c1c101b9049e96393a50aa248ca006c09901ba00340bc411b82da04340cb40dd8016049c0b59505001605ac33d81270d360e0c08d83c50a9247145fc80dd123d046e005816b0cf6049c34d891f073a03762a48383023608ec0cb8471278603720b8c191253e08d40154117822e507a0b5c00b024e15240b58179013618cca4491b9036a05c4225826303e505e600592c90d4216240bc88d52372154c2ac855b0aae07cc0498719019e0a5c2fe81bf003a10948ce8471041505e631291b90ab205e4049911b278e42f4028c051089e10120bcc719037d05c62a4809b291218cc29690bc82d7002c9648585024f002c0b7800b0b12013c43984fd012e150c1c18b930402073c0e68fed024e077c2c49367275a1fb43dd875102d6458c2cc83f9003905ae513859924f6189ca61827c825b00a480641278b1203b6373804f83fa025a005c00b025a0b0c076804f00160036193800c81db0704005400d8a8220749a494130ab2211a005c6a100160032059c3e70b29003603e80ed024e0aec059804f001a003c312816b15f21b4c36a854102e219ec27a923f125a078c6778c6b29860d7c49f416b81da049c15d868501660034007804f02d61b4c36a854109f6317c0b8820509ea126c1c5824b0a2631ac2b792bd225e1d641f38821020638820b8c6d50da631340f484fd15cd05ae059800d15f1049e059800d15ed03b6059800d17e902ce027800d001e1fdc09a858905a62d3201ec03d27750036006807d8bde162400e400d8d42002c027807d0a8a19ec99c807d0166181c02780ed001900f6341868503b22b52006c6d300fa02cc027800d0a8a19ec01e8257282a283a006c07d0166181c027800d01db48b4167400d809e02cc03e85070da6284c9dd85450cf615c422f803d114e2b2c5bd8aeb11462cec9b393ad04420afc3f681e503c21cec3e5849d093e126c306800d245500f635085890c56471401e864d077a24fa03ec07d06ee013c1cb93b301da01f402780bd03ae013c03e80bd02f103b68b5939f0ab6156464440bd86ee0e5c98286610d9501f6027807d01da049c02c80bd0b120bc2093c04f00fa016418b40ed80fa013c059857101da016428581270d0a1b4c59d816b16f503b602780590da62cb203ec0ed009e1504059817100fa0aeca0a8a0522ae07a203ec04f00fa50540f182bd104a2c7449c407d8afe01f20b8c171057650544b1417192fa24044cd40ed816615c4027850b03724eec50980ed02e22b1459a8b6b16da0afc0b2849b038505c62b88171057e28520b8c29f166e2b1c5ba81710932070e8b082b683734eec4c7898d132a265c0b5c2bf053d02ce027816b0c6602cc33d854521a102ce0b581b90702013c319854122d64b743338397273e513442592ef0ab202cc46241b982d6070c0dc804f0a821b4c02c8ce713ee307437a81e92ae233e20dcc381045e013c2a6850b0da62f3c12b828118ea4d9c0f487ed178e1d440dc428193ca26cc4f58501053e0a149b342638c66150486886632461070e0e1816a845f0e5c11741c383861534027416b809e06f40b541d983c622b20b5c16b009e07640ebc1d704c6150427e92cd159d098e3698b0703d226220ebc04f0a8250b436987ed179e1aac27e81d683b305ac0e1c04f02f305e42a081c282f31624369936716e21fb47a0801c82d705ac027817904c628f40ec8987160a256c0f48501161507663428541285a1fb40ec4263809e20740ae41d9a2ae1aaa0bcc04f103a0574513416b809e15040b5856b09fa05e45138a3d0d0a1aac3f68751285a51bc58241798f7a0574027416b809e1ef42c4801d02ba289c4f1898713620fb4388415da692150415094130ab2190c15280ce80fb25f40f48ad2809f1624350801b009d01a61f6807c809f013c0349471001e057409281df08760aec36a8cef05c230f2034c06902ba013c0b58179024a077c36989df0d2a24fc2e0838d072e331c8ae8c0482d701a40ae804f02d605e6195849482d704940ef8495057633bc3698ccc82bb013c579804f02d601a609286e703f9013e36a806902ba2c0c0ae82d5024a05e400781fd02be189c0ef87f71dbe0634100804f00a634d40ec82bb19de31241408c5483b32e7c1408ba082f3285c0aec15d024a07f437381c082bb0b540bc812503be1b4c0ae867b0a7e07f40e381d90a0e434413193170a72095c677895905b2344467c8d03183a0bcc3a78695093605941c6829c84af0af448b415d824a077c36981fd0dce2f3c12b82e502ba0aec97489590eaa1d643df87f50b321aac1f78ce7288e0ba20aec15d178d0b966718bd910ca0f2a12bc6d319de49ec15d87c10f862f1c3cd875907de095a0bcc12503be1b4c0fe8179038e289c17382e527590b9e1c0894a82f31b4c3738bcf02f10b962838aea85ab0b542f7801c85c3057c0fe42d592ca026409281df05aa0cac4d183ef0fee16644d282490f810b5609281df05aa0b844ce42d585aa0b8697487550f7e04ec2cc42d593460fbc45c859913361f044ad879b20a22692124c79b20a1076633d853f245207f20c6c66f09e5049636a818d0096049452e404980922fa2092c0d3031a049412d8248824b026436a8249024a0634350801b0d5208443508cdd124624a43fb82d5099e297c9fe893f171e0e7c0ec42d587de15bc78c94cd2b09) (ReplayFast.packedGroup 6 0x3c6a10fc499020a4bea10cc0cb0ab23b720e6c6790399074610e81d10a4508166118b3f184a08144db42178bf2006a105c9ab020a2f22094c011003e20a448a88a9124e04a4102c1050081080e550832b143d07de296946483e707f4a478d6283070e0c0c141f1864e21320f2cef322cd0786a41856283b3094ca2741d780862c0a0e7c043161d07060e0944f039e1b2c34686cf0542006c12991230aa651920e7c1c10aee1b3c24786290b66154c98141c59f9e40c46e7903e838742d432641c18d9e154c9f741ab8d1e17d43584195a1ae4884911418580fa003a0bcd0c30f1211ca0b8c369083d056e05c80b7075104fe1b3929c827b1c0c8624123843e54e2078c2190c99004e00980f081bb08f421886ad24b902fe148910a80bb015c02e8dc881434a2c3644043836e010c4028477047221b204dc04b10d9010e02184770035010e23b809b008602fc1c480a10486037205fc0a108ee026c06e80bf295a11dc04d82e2817f010c0508477013603743188327017e143409e81f1024604fc3da815a817f02fc04d84770086028406e86310d3203be468833a817f026c23b809902e203bc0e281790826028406e8043064e058430185e7017e0f9c21e40dd975e2aca05fc1ef0c6203742da85ad201207dc05f41838cf206520bccc51154105c666e8a9481bb18c42d6857901b903be0778ab882c3248c55f414383063c8c0c18e171d1504e627f93f8826f1f5c6fc84291be9037631885ad0b6a19a40fb80dc823f1a6433c859d026d029657694d281370c9c0b8804381420c9c0528805008614345d788711256012a021c805014a1a840508baf18a21a0c08f813904b6010c0b794ad2372337413581c501de152c20981848087028440280a5175e04e402592252246047c33c83270d3252b463e80992572552404d838b125237c425b91bd0086058209cc11f014220140528baf027205bc8dc89290d32234463e873501fe04040674139823e028440280a5175e070c33c83270d32081c63e809907162ee40bc809a823f02944028922816b296c1978a20814b24a423b8805014a05bc54a80b50286150c8c48aa1039e07149f183e90f321e34231843f104e047a05ac805014a150c8c48477154205bc54a81cf0cf218bc1039397125203fc0e28aab171e243c27f8139016a31f48dc81011ef6193205aca11016a2afa09cc8d12afa36cc0e080ce816b180c05a83e72a1a525c912835a816b02d43cc86d70e2a1f24a888c6c814b1fdc34c8805039e19e419380a524de52b463e8a1112f62a8404c8a95125205e404d838b040e050c087811f038a4f8c1f48138823f137c5c740a58d322014158847712f6487455f80a512522c6439786d70e2a31840b28f3e814b20140e7847703ae25ec5088143010a2afc90e82b1038a180c72990211dae029491b93b9023e179c0d58eac83af081c08e838a805b18a45a58107005a085a0e7c0a108ee2aca07fc929272e18bc34c867904ee15dc2178093121e446c16586470cea03fcac741cd8c4631ea0e2cdb514ed070e34e8eb50be645b4647805328d907060499192837f15f43c88618832b15240ca4179842e1c0c6ab413787fa13141fa8adc814311dc00d8477014221b423b80a1145607044688699064e05e439a8c7d026e18f44154179838219742a1918908ee53bc2c4801d0142220c0df816f0c7a2a5455583ed09fe24bc0bc8c168383028423b8a2b0b12007423b80a1100a25ec0e081c3013209cc54a8b8f19621fdc08d94ee8387028423b8abf0dae028423b880514c907060508477100a162400e8883142206fc04c8a95020a0fb48df93290fee4cdc0bcc179171d06e615881b8837f16240fe8883056248740dcc1d50c0a3ec20bcc5dd05361a74a498179274104de58c81368357339408289f48323041454a4179a1864c220b8c38128cd05b60b28b8282d705948b241578d820f220a5c5e3023504661f68118824f13fc9fb411b892e13fc9bc411988261a1ca1f90f281371a6404d411185920e7c917410f8d3202b40ed40a1900a0282080c62b0126112a050c6a100361624050810f0a1a23740fe8100821f1a8400d858901323374491801d021e0fb4088411788263f0a088cc5119ba3c64077410f8b12007405082110d42314466e8111127e2e3c1cf84e0821b4674859804708f90286a8d80a08203413c09240a1924618b4050864881df297c1978a2481bb0b3401540a18142162406382d281431a8400d86a10b120c9c050838107920aa430240a184221a84628809919ba248c6da811104e62e3a04dc39f103d00f604d803d09d6002a04dc03d00fa003c005809b0b121a8403e800f0b1a00f204dc81d0c4a15241be93870236045c331817080a31014019941e807b15fc005803d01360e2403e800f0b122d74028403da09e08c42c486a10c0a007403e800f0a2621ec286800b0c4a037401e8387022e0ec4077814a807b002c03e800f0c4a162400e86a10c0a08c428680dd07ce144c1a4803d0d561fb4050810106fa06aa080c11700a2433c8ce871680a318942a490bd08fa01448c740dd8202430c087407d801600341168589001600341c1811906822f7408b927f23f5003603e80dd064e003499581c0801b003406e832700160e0c2a192c9258e0714439850d040605ac1568237251e06cc0ab87e9021a)) (q (ReplayFast.packedGroup 6 0x3a056c0050be601dc4bb80050be6017c061804b03be17e400d8077013625bc04e80ad00ae104c03b87f712e102b64e889d51326267c24c81ca813b00248f7405f800a17e42f980570fee0a0202ec009015d015e004800500ae35942b491b90186026c2f992650bf20094314850d084610943c48029004e005c06680bb0196017402f94ff055e05d40fa81cf2ad6027447d84ef13721b544f0409d800a17cc02b80091aca15a428684230c520094061842500ba02ec014801700be033415781f50bf20d2479a821880af0024061802500ae11fc22c80c080af026c00285f30012030c01286290ace193409580ad013a3f6402b80e520e1015e06c80571f11036614492f720da18e48f5405781b2015c83491eb08b6116431c8261004e032c7349589293a1b740c08f4c815b009406180050bf202b413d40e58c5219e40d181a9035e06b47908f7f1dc203e491993871d4102b6314864d000a030c02585f3004a18e495f80ad25ee3f62056cf89001241c40d18f89013a015c05680c30096098401286392b3200240608e270dfe1ca436a828a8183468483840ad8186012c00480250c52193422d84590052005c06680bb0196017c15781f5060e0f040e0409d8046376204dc009247501ee15680e480f30aec093400580120014314867929fa1b1203bc009237100b693a85ae8047002406186290cf2008c01685af27b619c43348047247647a2016c0230c5242d432840238c52070c2fc80c3009646740048567013215a48dc86c302a2055417d80232406481486f80b7079252740e784ef12f5008e00485670d8615a40a8815505f6030c04c91b90bf2012c012862923d646742d981290cd205fc2bd81ce80131d2c00494ad1572155c01680c3004a152c0118cc319e233ec5da80991cfd008e061854b005a0024a568ab9004615cc543835d1555008e01280091579008600d81ce8013002431480ad0c9900262ab8079001220149d494f080131d2c00d80110042030c00481fb013500263a5801b039e52b42a580c3004a002404d951d1b7e077c04e4009803652b42a580c300120dec07340098cf203040b3801b004652b42138077002201ec061802527de18a4004402d8e9600b403d8079004a03c413e8c69072e003c43640f1805a35940788fcd25ad03c601680c10aae006c6b294ad0046107c03b801100f6030c01293ef0a9618a433c883b02ce073c07380098d8a554c20a856129fa1004094800910b1039e12f804b01cd02761c083890036073c073800f26020e3436a809c81cf008c060841f00ee01e44a98941126224144549581119a126c2098e151219017e0019312805b155c02f8d65015a03fc3a586290c9217cc55c80c32516006c0e780e70ad605042df8fcf020e03c4147811f005905060e7903081cf18a432485f325162ae4061853f02563f3c2df903080bf1d2c00d855701fe3594056874b06920bf431486490be6030c33c928b028206ec148830b061a15640a6839f1a3a45e453b8559019e034404c814702fa21cc0a981930eb6039c86f805f03ce067c8a587412639051e04c838b0d8a15840ac95650861050607f874b26020d22095c28f005903fe07f8d64801342d400440ad815a156c17c40ad8186012c85a8261004a1a849f7867901fe003c34c94ad295616a400d922522463fcc3fb86cb015a48cc09585611be20e2c0c98879098e12da095c56b086221cc29f9549040903fe2ac855b0f65030e07f8699018503fea5694ab0c5203c40129349125217e400d85590a8219e43629189032a504c40e80c30d8e193426681cf0692003c0e240c3a6920094314892908961504a09855900b2207432686cb0f6603848f1409d9182204c470915d112d01961198c1e80bb47ac249823f276e16ca012c2a10aee01943f286790a82468c314802504ca04ac0708f7b0b660fec04e402580ca15dc3f285412a0618a411680252826033a012c0650c52150423c84512692413c25291b307ee0a842bb92050fca19e48d195030c0e18fc05b80d105560ab43fb94ad289e1924961874b0b52006c0e7814702fa4e1c6b580ff1fde00949538349028201747e78ed3034e40fc14480c2828f006c0e792c30c0e18fc1c5811d06c60d7c1a48fcf028e069c81f85bf15721b544e141a7a04e3ecc6e48f77034e11d20a3c05d09de38440a381a7050e40fc0618fb31b923bfc18291de81872bfc24485bf0e0d0196150882700ca0aa4061944f002a4a941cb81c08187209c10b82a9018615dc314867903b2444c29f86eb0381019641382170aee18a403281d90b660f5404c840083b3513c0ec917a80cb019410b88270c220a14176935280cb005410b88270aee18a4146867900ca513c12a83e504320a1210bc2170ff607d441386291d96000c9a9892908a90a162bb862908aa4c0c06181d90b65081636a820485032ae4550841314ed09f69ee837484d7523c6ad42638a8224ea12bc679052e4b5434a825684b70e04103417b808605ea12bc623289e162ca548791290e13b406242539bba28a20dcc923243a07f4a4781b88497213c365423d85d60b6a0f5c327274a073a0abc6c103d6055a11dc2bd077505fe47d8a8681d703ac0bf870d234d08e629f83fe846f1a3437c91cd0d950036021800d052908c627f932c845f1f84365422d889a11e20d3c1a1034e) (q (ReplayFast.packedGroup 6 0x4b542fb8b5a809742dc04186b30d1a01d42c480af0096032436582ed074e1bb2057c0830162396c17682a1024e1c14021855f277e215405740b1a16e020c35980750b12012e02593c110aa143c057c0750b120ffc04186b30bda1f648ce88fb198232ec8158cc4813b1b5c554408395521b5ca9e8a5a80eb01d40418a74812f1b545a340758e3e1b5c346883c80e700345204071815a18dc55e406f832228aa036c1b703e201b419381cf258e24a402191d7274a461c0338a510ace152c5558a4112f6126c3458165172a0c048ab87a280db01b40db86d302f501b619381b703e2073c0219515078e461c0b9404b864e42dc27e93330bba1a340db88550a1e012a033c203008628d2025c04b00ce289c50f8a1d0236288a033c329015d012e19381b7039e4ccc2ee8043146a28cc51c811b147900ae5b48999010a2b32000c0b10daa0002011c5010d55000600080b11086008c03e8856804720144214001800a000401180b10056019c421809701a6067c494893d114e060c9b3882309fa069c02589248057008c33c819f1252210c038807303be001449e81b70056229c1bb8983119500ae45385112aa6089c49281a71045008e058804301a602c441c832b1065000642187ed0f761d143b3819f00da000449487ed036e008c0ef8751100a02c403e88b3243e227a011c7a90ece02c4011809d0e9a227a011c0b100460ddc058807100ea24cc913891b0636065409240018162251c01188cb0a4a28a4058894700fa517c0ef806f00e600040f6802a800302c44a3807d28be4ad400081fe80db0014056402b849e2212000c0b10422010c036807100ea01bc33e92b5066e0b04a2f8d8303da077c93d859306ae15b434e867500563d0c72e818b000100ae34e867d01ee3aac015419f8da602c6058819f108502c60d180b11059068e435806f00e6068c3928749126a02b400288570f0e093c41981df0351068e0d1807100de02644289239036e20ca0d4c517068a1ad436191068347068c40541a780e201d403787a681630264435807100ea02c439187210ea643f40d393e50a41069e43581b71252068c0cf881b11be227448c8105128611dc45740b1836e24a40d1807100de069c058881b113a48e448c41a78346067c038806f1022225491c88d68163068c405886b0a2e01c403a81a7016214820d3c86b08ee21443d8876f036e1444494886b0cee01c403780732472223c847889106f6427444c86d7114e069c1768244834f229c002889e8347222443541a192524f020cfd53d10d50656288891e830b06dc2c4800c8303084402186ab181a194c6f7416d82da2cf20bfc57d215e185a0a6d06f210e16fc7ed4147884610940148460815302a43024141813253640a084fd05fe061419e8399230e15aa0a0c00503f104fe06786cb05221932099c6d712d104c689686f88257157c69241298d5e3a0a093d10b052208da057c0af14b1012e268804a823f1b4c056411989fe0462057c09b14ae297408c8a5e815b020453180af036e02b2062c6650189041e02181d2814b18fc05240ff8a9e1c5207cc0431f95003600681d681e306cc09f40e78d8229b2000c665000103962ad8270819b053c96740c1871209e2056c0e50102094c51480cd12f224a45548a3f01822a7c283826315262a1424c80ac8183145c4948aa9018249f454940c181ca28fc0408253145203344bc946f020a1d5c3cd80c1221903960408a630daa11dc55f40d9820a12640b2890d25b2239a066c08114c602bc4268081019a222400d40cd867e02040b040af8daa2afa040d53d157e06dc514817b01020264549408181022afc0578817153d02be0408abf092e02bc4bc810508ee28fca3787570f36030e25f80c189fe026a057c08111122afa040c0af09722a7c63a808112f2273c0f4879d04221d64a378a3e810312e463a8bcf0a86020407486ab0fda1e543d48543070624a4554945b088d02be2868fa9155202bc46e8978815f04144ad91d72ac6293a040c081157e027455886790c46073496e8979149e1bd48c48a9e8103181c0578a85226612349058979149e508c3a7879f102e145c9338a9f0aca2adc040809a815f11dc51f88170a2e2a7c439849712f202b609983e901350276402807c8137026c426809b068e294c041877a813729dc0988083800a0072040c54b046101ee34a880904ad01de222816521de239c8b381a10eaa1d3c3ab87c921fa1d9439390990a4225340c486590942128c111822501060204305848b2281018e3e9836a80bf018c4f6405d8a2655aa00dc01b0691015e1e68b90804b255c7748d2c804709fc03e40098d16087a002c92900ee030c02f804b00ae102c00285f900460024012801b00ba448c91b845b01361b3c03d84930e31026e012809b00bd0176012805f00ba026e04e800e80bb030c02f804b0136009400285f90036289c00481df0bba43c49958a3d064e1a14974805d26fd026e02e80050bf2006c02f809b0be6177400480af0d0202b4141804321e224740f484da815f0094004800500be02bc2fc801b00ee030c02581df0136177436a80ad0182010c87886ab0fda1d443d480cd16822d1c5a1957727ad03368b181e917c903060128009000a017c05785f90036015c20580c30c52003c37d94f10d9e0e743268493077e211a057cf351bbe) (ReplayFast.packedGroup 6 0x1f4330800909f21894016818112521a643468669036e1d9c3d4804d15ee490430b843f00ae073c01e4057843a06dc5a48b2916fe423c8f08b390a960d7c367404d836e01d4016c68d005a01f40268033800a00ca026c02d0d32013402b86d500fa297202bc18500790136026802d0012060434c86950d2e198402e8b17024a077c02b405d809a00b403e81810d321a5434b81b70daa20fc02bc6d500fa015c02e8b9d17420c545d3405d8daa0cac15d921f19de1d5c61e82491535015e03e89291876316c5d2921f0eae1e6c3f7801c809b00b4002807d0d1a00ce3698160805b1a3401680090066188c00286950cd2180c959402d8066081c0048623000a1a543468669036e0ecc301802d253e09648bd40338d1a1a54019804d015e2d32026c68d12521a5c34a800900661884334861707b61a64920908d00ca39fc55c8181003a10341ff84131fa6438c82a85bb0f264bd403c8025178100ce032868d0d2a2ae40c086990d2e00748589491082600cc20683ff21c6414c3cc81470f7e419c7eb932f0b7601e2019c0650d1a1a5455c801d082652448588009030206dc34b86610a8218940bc803300ae06e400985410d2a1a5c004862502f2117c33081b7075631ec96e87fd085e3e3476184050112013473640579252414c1f68d0f19fe029463d92dd13e6306408281651d862c7c7a840338d1a1a5c0c0869515720074858949100ca1504004862502f2015c33084f9082606dc8b590a92b020414761815300ba00cc819905307da03e2032c68d0d2e2a8202bc4ff20ed0026004806522d6150434a8699001e015c346811b292242c400e8ab90d2e06dc2b3928b291e07f408b8aa082371a6400780570d2a1a3440680658d32003c02b801d00ca1a3434a8ab902e624a434b8e7f030219fc206811b00f32f5c03c8cf280cb1a3434c800f0d2a2ae402b869700ca0602004c68d0d2e1a5434c81811252003c73f805702962ae40b9867f003a00241f6811b8bc644bc15d8a3d02362f42004cbd719e633fc63382bb001213fc4f9945b0e35052e0078ab900cb06dc5be8b87144e052c5b0400f80fa003a02bc0570d1a001455f40578d1a06dc02b806502da061c566916b29e5061e103868d0d2e24a473f869515721a640db818b17aa2b640ee916b2b020dec1058bad039e061c5cc418b8ae619fc15d92f50e761d3c3e2818b161a107457e418ba2d656041bd81cf00de08f20b6c68d157901963468abd0d1a24a434b8e7f0d2a2ae40db86990cfe28ac2b9892900ca0aec3ee87c909be3ca2032c92917aa062c5e0405792521a3434b8e7f0d2a2ae400281b70d3219fc3368065165e2e0c02b8a270ae605b45b484452a7e1f540b18b3d109653ca0b6c573125206dc10386d716a2060c1bb899902da1a9459e406592521a3434b8e7f0d2a2ae434c867f00ca28f45ea863703162f0410381c90d1a1a5455c85730d32060c1bb89ab04762e620c5c6370ae6217c22287cd0fa21edc3d786d7057a2eb48af8b9880cb24a434686971cfe1a5455c867f0cda0aec0c58abd0ae61f7436b87c9277a3ca4a88821d058a3fb4032418b857624a434686971cfe1a5455c867f040e062c67d85730fba1b5c3e48c592a220ddc608418b85761a3434a8ab912521a5c73f867f157a15cc39d87c5083a026a0c0c68d02f72a5403e811882e715bc2b98d0c825706dc0f540ed836e2b5a040d19d216a526a03ec07d000a1b4c04040bd8a7e144c0f09270809f0034027407d900a01f42f586e7036e04ac08f80ed017a013a076c11f100a03b43de81730ab2156c1044173825606dc9a4804e81db0b4c34a880528fe24fc1cb94f101da36cc0b940ed836e003407641738d96190c427412b836e0032045c20d0116180a093c49b0105046636a8a56818f2bec57b409f823a031a011c023100a047436a82110086001404f81b7018e1aac12e8683127e4b5446d8c53168a039408c8ae4818f0014350814104e60b5a04fc69f0e6a031c2574023900a047401186d50da6084402181b70d324d9c4948a2909fa317c04f850714e2161c06c8af88233078c0c0409f813e2422011c6d50422010c40281190fee2f9c3418022823302645f241078cf208aa03bc2a710a6156c42d4001800201da07bc0010db903262be820e8153513c05440b1a9261fec14d40af8c02001430140838eca43f40b281d1129901d600282d0809706dc041804b019202bc5c68074815f1a3433b92d5127e17dc87d86b3052202bca5983090a2a13943818214815f43ec2fb92d5061e02ba03acaa500962824a9e8a5b00ea02c4083856f01ee49ec51b87c300861d648b1811d1491041e0db8a20819306dc51080c9020e04a47ba410782f606dc0258b8d02e601d42f1812b24f61f0c3ac8107064e502451b410780ea049c2f681b700962e342c481fd02e654f43468a9710aa104c7d98119020d05ee99080c90d5e2132095c04b141103260db804b171a4ccc193807502e6178c09380830b0203243e187590b1207f416c82b902563f0c2098691152d04ae3468677025617b20b9caa5024f020c2fb864f010503de0f18def24ed03264128aa68097020c02c804a8163178c552404b8162012c06481290d21034e346855b0ad21abc66440c981062574658851700ea2a5c553856b023614fc54540b181060d1c99540af8d1a)))) (q (q (ReplayFast.packedGroup 6 0x15a42ab90b70d1a03ec01dc09b0076029206ec7e1221503160d583ff005b026c6d9935f12521a34218856902fe17142e5855722160314136802c81af295452f8f1d14c1032635f8144818f413c11c856a81831be42ac87f7036e17b409885cb24420314938956a816b24a4005400d801a03b2059c00d162d02c6006811480c7003403140af801a048a052c00d01b9027e006813c813b00340b84097801a043a04ac00d09f102260068ae880ff00340ed407d801a497203cc00d234501d6006822680df00340734069801a31ea032c00d02cd0176006953880af00349824055801a5202028c00d2379013e0069486809700349c3403b801a47a201ac00d25b900ce006826880630034868402d801a19d2014c00d0d89009600690c3225a0f7486583651d01003e00690a88017003c444800a8047179c04d400f80162aac0b7800e8017002c04e802280170014551800b00962aaa011c02514b5002e00781b7004a02d4014800b004608443f681bd024a077c04b87510f76176416c81030cb602cc9bb40298daa009462d80052551009603e953d1555006604c800e802b041c6fb400d801a19e433b86b90c9a53b40284013801e01ba006c0130136539c33c86770cfa0064300829b1a52362c0719205216635e400a801700aa108c6b38d7f0b7e10a455c8d89001a05546b84019804a004c33c86630cc219dc33d867d0c0a00640fe80290bb600b433c867d03fa539c33b80e3216600cc00b841f1abe4d4c027948e805319e401286770c0a006433e828f0052038c019890b055e010c027833d006900a633c867d03fa004c33b867b0059009600994e70cf2198c33086770d7219f42e9933d2186185c0128d2903aa03a400c81fd291e3482012c0e32166005c0854013a9ce00ec86186bb0d72004c01884e6802700a401280130cf219dc6c281d50032280a014c0250cf219dc014801900a307546c240298cee19e422f867d03fa00a403f8d5f291e003409280511add009633c86770cf619f401240518d761af4a2e918e807735f404d86790cee19ec33e84331b0a0096302801903fa00946af40138cf219f412081fd002500c670584728027004c018919d1a6100c61208013005219e433b867b0cfa00b60128d20805300b469886790cee1804a7386bb0cf61ae433e8d5f291e00346b780292186382c23986e31aed00a6070809b0cf2198c33086bd0cf635f42ed842d051e35dc8bc83ff00620efca928051005200ea016cd850cf219dc33e81d500ba02c4074948f1abd004ea67802d0cf219dc30286010482015c03f867b00260194007803480cb539c35d86630cc21af433b867d0086073c149856707860ab4064919701e5004e33b867b0d7619e435e867d02a6159c0cd801307fe0494a47840d1ab9004e33c86770c02539c35d86630cc2199c35e867b0d72139c23e84790bb6004c084840f037e121c1b7402d8482015c02e867b001e00b202ec6790cc6198433b85dd03aa0a6c2c0840f0ba5015e6b482471abd0136007840c806b19e433b867d03fa09aa019c6bb0d720432016c6790cee19f40f94025a91e003e007811e803b19e43119386801f0074494807d0012001400780230fe21f2401286d5005a207463494291182238c43a88d325ca2382016c07d001200740078023004a1b5452b87f30f361fac87e8c7d11a21cd42a189290d4223748dc80cf013e133c2a584bd097e0084081802d088e147c36081630dd2064a016c07d27a5009663e88d100121cd40028543036e0e240608167006a00640678b93012245fa007c7350a8624a403e86a1001e1b2c310803d0d921cc42ad9287045e056c326837d088100864948101023a160427080ae803b01f408c804d000a00cc01187ed042200b4010807d036e007436a89c112fe50b44c8401d804a142c36a804d0066001401187ed0f2a0844016892900fa06dc04f81e916922d1c034801c809b00cc108802d00fa06dc126803300461fb4108802d004a06dc03e80210efe0e2c10380c6807b1fdc5a68135015d00ce019800b005a06dc03e89290daa295c5d28b491382316c3fb810517de4b82019c02d036e01f449486a1000a035c36986d515ee2fd457c858718be041428292e0805b01f435081b70086002c0198bae804b049401081b7023e00140fe4021836e008402180230fda00b4088804d004a01f457b812503be1d4401e404d92520084012807d005a013443d8277012a008c3f687950c4e42e41f389090daa295c26784bc809b155c9a4807d036e00840168111004a008c3f68751008604940ef8af7007b458c2a7402d804a008401187ed0ea20844021807d0d4206dc2c38af715f207a4a1181410efe03fa012c1b7000a009440e952b024900963168021001203ba010c009001e00843658e5b01ca1b22010c00b0bd6001408f4009804201f401681b70012001457b4009804201f40168695036e24740168021007a01f40db800903021a5c33f801d065a12c4579802518a2173201ec5e900390086004802d03021a340db8b69007a1a340db869515721a5c5be8021170d00f600481b70d1a00b45b4869716fa1a5455c8181000a28a45b093b917f500860128b60801300b40db868d145600b40db807500121fb403e802d03021a6434b868d0cfe06dc57b8b4d0bba008401e82c70d55008603e80208013) (ReplayFast.packedGroup 6 0x7bc12d8025020e55ac3388577002e155c2b0818f1932002c42585a30091005e00886310702554c00486c88023007c00b8010804f06dc022401f8032524400880dd0ade000c03080b5003e12ac0bd401f836e011405a81c70a0e00c4038805b06ba542c2a590f1007d00460db8003003203742b7949101b649ec3e1875901b60064028804500220b7415d801e80430024365401183c637bc008401380121564125400d819602dc2ad80648007026400680032a7a004c050400da372001c08193c700e6024c070808d01be02ec05c800510e6150c1c18197036a009404c80690a1a029c10980b500124c5c010800d013a14ac027802701fa01bc0fb804d039a02a42ef407380e601f203fc48f007901ce012807e809b01cc026407f8ab21c6203ec099000a00941c183c500fa0aca026c6350062166c43e8609009a3eda03ec00927d900a61e4802901c2099c0ab4073804607542ba80dc8047008c0564065909e0166366923b0011015e6d9921300ab02c41e8404d885a026a01ec51908b100be28c8176804314643ad401f808601ca00dc6950b15002e0ce809a800b24a4002800b209e015c40e862b0a82144c00487352826464c09f80e10155002e003801b00c1001600f8059000e001400c801f0dce09cc0af80dd0ade02cc0db87f7003624a400580bf017a0bb4052809f018a126c03282bb0f0605941c788ba803f1884494802f2aa6008400f87350d9601fc1af873080430084003803c8043396c0ae8621005e554c00381b7004100be72d8007036e00bc04a815d007a008608e8021071500be31080090c92177436489290fee001c069801b000a00640db80bf017a025c060807f018a078ca26868b057610ac8ad80dc803724a4003845f0132002439a802f0c42006c0c686cb0e621b9c1cb8054805f02640048007000a24a4005845f006211143fb80d30d92152c28e87ad0f1a0134a05401b88be006c0178669001242b44a5401b8fee117c4948005036e025c07180090d921b2c03f841707420d9411a842b043601f406e81cf03fa036c00d836081c7188422f89292aa6038c36486cb110201fa071c62108be007e494818d003d00be49482ed04e61bb439a802e80330064559402b803200aa038c01900e1017e00c805e81bb006455c40db8032523a06bc0190225035600c888281a7006473f40d180324872066c01928ad032600c8886818f00645be40c580322f02060c019160102fe00c8b68817b006466140a580323102050c01912f5027e00c89e0811f00644c5408780322d42040c019165d01e600c886c80eb0064433406b80322bba032c019180d018e00c8a5080c30064543405d80322c3202dc0191541014e00c8acc80a30064508404780322662022c0191455010600c8a64807f0064520403b803227b201cc01913cd00de00c88d5272e2aca019c543125201d497980930c6900c600c8abc805f189c1148730805b0e0c2a480788043207401040258132048400786e30242026400783ff1112150c120838302fa0eac03281d50c0a3e1c03080310e5a1cac37786f7004a4f1c73380d5010e00e40178fbf019a375a012d19d0066099c6eb8fbf01b64052010c699237223744688c7d0e6a0084067401f817a351200bc6330a8200c2003c517000d00460f182de800f005c01390b70022034c494888902ea001c0db8099209e1ff476b80c7000a050c99181330159005e00b8011216e3a0c44480d30132413c20080470149005e00883d3007e1be2008c01126be42dc0698569111200b42ab803f004e0304047401180224d7c85b800712521a340db801f233a053c7b784770fee028488586f91b6606ac098809d00ba005c01280f104da21cc827814302d23a7c0358169008a3eb471a8f2d1eba3e9401b949e803f004400f80510081007e2b4803b003e1564ac590b701a61a3409f80e30c9901460db80072646014441f86d701590146827856b0a7e15a42a585571252004400281ab1aa64c8c00580ad0dae133c06b40459c6e1b6a020c041013500ee2b5853f0ad2155c82790b701a652742a180072792026c0a78137007501067e28fbd08523f0201dc96f12e204e44b64011a6be001c34681b7244a448c0fe85a9007615a40168557025e0142003c0070a2e06dc008803b025a15a401fc557225900ee0d585690aae17b2003c0070022145c9af81b7005a014c2d4812d209e15ac29f8406805b10c404d40078022145c85b935f12521a340db8007008a413c2b585692b16150c29f85570dbe027c10081ab0b3e16a4050809b216a453c040810708ee0524068804106961ffc03181a1028600b401d805b007e05344bb405b80b63d2483090571f0a3c1c0d28289090a03da01fc429007e12ec7a680eb1f1100ee01d8fda808302e4991823680773f542148fd8805b01044b640118a2e00ec00880e101c602ec05b856910e615acac585570d8609d4ac5904f014a17b4910802c814b026c2b5853f209e06dc21890df2aca023eaad8158802300ec05f868d0a2e4c8c85b935f056a034c00290fb0e6a04a402c87052916028404d8011216610c201dc03b0192441a01dc517216e441c35f86c304de034c01d80dd0ab215a201dc517220e1afc2a0853f0d8609bc2a186df018a023c01d910b014a056201dc5690aae42dc36f868d036e18ec07a803a814b)) (q (ReplayFast.packedGroup 5 0x37200ec003016a005400281b700a60304064801b22ce11143aa874f00021f2487e808f0c161964a2d851c803300140088017002a0d2c34a8737006202d46d9803d003200540db8061008a014406a81fd1f4d005e00a8005036e00a400b81b9008a014400e8060802f005c31380b5008600541a58005036e00aa014c0b5002e010c00a834b000a06dc311802900a200ae0e781c70016002402b4029802e06dc00a834b0086188c05a80990012015c02281cf00c21fdc01b805a802f013400b8015000a06dc02280290015005e0268017002a001400191670e9e1d5c3938029002207343b280b5002a00ac1c691d70082028401f808309360172020c09f024e02f201fc003016a1424050402b816a00540b580a08053000c05a834b036e1a546d9893f0afa20141c681e5043a015430f4017802a0d2c0db8005016a005c0088695127e1fdc96a8805071a031c2a5808100ae126c5ca86bf0d82058c0b28047033200a4463856a802f000c05a81b7017e014c00a81cd008e00ac0b281890e4a1e34a8f8465027610fc2228019104e00c200ac04f00c6018400280ad009200140db86d7007e021c0638377262e0e5c00180b5093601642a588bd01ba004478e8031002e188c2bb80a30056554c0048014807f014436b80650256012400281b700be036c020805b016a09fc1cb8003093600fc02c88210a961d3c87e915f25d610fc0188b330c46022a032c00505324c5c068405f8dae04ac024804100b602d41cb800300b20b7c2a587550e9e1d2487e825125d6035c00b8030809f018c0268005117a002a026c00505c50126002804912b60582024c95b004500de05a849b000a000c00881cd0142059404280830e42062200ec45f057a201400180b5000a06dc1a580190022078c34a893f1b660b741c687550e9e1f243b292e506a600c410e80551d01006e05a87f7057a06dc00d8003003a037496a893f00f6152c1c68031088a00dc03380512116440c94c4037857a079416d82210e9e14cc02e401b816a117c1a5801b0062111431b80dd0d2a4b5439b807f0562034436b8fe3044201aa00dc45f016a0d2c41386230546006c06e86d70082007631b8031289e0874413843f0fee02d40e680a108be05944a6876b0eda1e343d784650a46126c02f4017803a005a011c6d70081005e0db8017000a06e400288bd0021008600b8625006d007e3fb80cc802f003c00f91b90d8e0e8c1d0801706fa150c2ab855902de43e406780910e1206641b3808910e6150c3848005015e0544188401f802e2d74010401786fa090a005c0dd0c06008c00580031d99002e00886310702554c00481b1036e) (q (ReplayFast.packedGroup 3 0x56010804a8027142c000401181b200ea002c00f000a060c0168383259200cc009400b800215040028035117a18bc0084001800a02b400281b7002e00c400c8023070201140008631016a0094aa9800b001236cc2ba803d020e0184004817b016a11140128003002a0d2c00d816501b23a2403681b3005d006e01280a0800306dc00c8023008a005c0188381002a001405a8003004a004403080a100f201d434a8db3000201dc74940198046005c0db8019003a011405a8031002a001415e806100a201b400d8221071a428c9689298803b006400b8031003a00c401380150442000c8b381e50eaa0e343e49511127e) (ReplayFast.packedGroup 2 0xe02640db8045009a002c031800100060af400280b5003e4d242a5806d071a44140b280a08007000c002804d0012004c05a80170021000e002804d0072000400180b5003e4d242a5890c800b01340008015001e19743de91b9001a001200bc00322ce1d5c3cd84970185)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32790 : (runProg 6 (evenMask 217) (s32790,get4 s32790 0) p32790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s32790 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3903 u20 20) u84 84),(R (R Z7673 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1760 u100 100),Z5532,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6910,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z262,Z4240,(R (R (R Z7836 u40 40) u104 104) u119 119),Z262⟩,⟨(R u7 Z1141 7),(R (R Z5143 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5660 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7058,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4503 u100 100),Z436,Z436⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z3384,(R (R Z7252 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u126 Z1541 126),Z5394,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R (R Z6654 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R (R Z7456 u40 40) u80 80) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4108,(R (R Z7725 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5080 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1814 u100 100),Z5584,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),(R Z6936 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨Z1210,(R (R Z5163 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u57 Z2100 57),(R Z5682 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,(R (R Z7102 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z482 76),Z4575,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1391,(R Z5315 u100 100),Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),Z5974,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,(R Z7300 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4955,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1594 127),Z5434,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2593,Z6748,Z2593,Z2593⟩,⟨Z3718,(R Z7500 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4138 u20 20) u84 84),(R Z7765 u119 119),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5100 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1873,Z5606,Z1873,Z1873⟩,⟨Z2885,Z6971,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z326 71),Z4372,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),Z5193,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5717,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z7154,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z545,Z4644,Z545,Z545⟩,⟨(R u76 Z1432 76),Z5341,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R (R Z6150 u40 40) u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3524,Z7353,Z3524,Z3524⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4985,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1643,Z5462,Z1643,Z1643⟩,⟨Z2634,(R (R Z6824 u40 40) u104 104),Z2634,Z2634⟩,⟨Z3782,(R (R Z7547 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4178 u20 20) u84 84),(R (R (R Z7811 u40 40) u104 104) u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5123 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1931,Z5630,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6999,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4440,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1315,(R Z5235 u100 100),Z1315,Z1315⟩,⟨Z2212,Z5777,Z2212,Z2212⟩,⟨Z3321,(R Z7195 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4722,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1476,(R Z5361 u100 100),Z1476,Z1476⟩,⟨(R u112 Z2481 112),Z6386,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3585,(R Z7411 u80 80),Z3585,Z3585⟩⟩,⟨⟨Z871,Z5010,Z871,Z871⟩,⟨(R u65 Z1703 65),(R Z5509 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6872,Z2668,Z2668⟩,⟨Z3837,Z7636,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4050 u20 20) u84 84),Z7693,(R u1 Z15 1)⟩,⟨Z935,(R (R Z5065 u20 20) u84 84),Z935,Z935⟩,⟨(R Z1764 u100 100),Z5548,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z6919,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4246,Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R Z5148 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5666 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4523,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,Z5275,Z1372,Z1372⟩,⟨(R u76 Z2272 76),Z5855,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3412,Z7270,Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4934,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5409,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6694,Z2560,Z2560⟩,⟨Z3672,(R (R (R Z7469 u40 40) u80 80) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,Z7737,(R u65 Z33 65)⟩,⟨Z1053,(R (R Z5085 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1820,(R Z5590 u100 100),Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4308,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R (R Z5169 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z5694 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3090 64),Z7119,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z491,Z4603,Z491,Z491⟩,⟨Z1395,Z5321,Z1395,Z1395⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨Z3469,Z7308,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4963,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z5439,Z1600,Z1600⟩,⟨Z2602,(R Z6764 u80 80),Z2602,Z2602⟩,⟨Z3735,(R (R Z7507 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7778,(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5107 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1894,Z5612,Z1894,Z1894⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R Z6977 u40 40) u104 104),(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4408,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5202,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z5730,Z2171,Z2171⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z7163 u40 40) u104 104),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4687,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1442 u84 84),Z5346,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 Z2394 126),(R (R Z6214 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R (R Z7372 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5471,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2647,Z6841,Z2647,Z2647⟩,⟨Z3801,Z7572,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4182 u20 20) u84 84),(R (R Z7818 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z1119,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1119,Z1119⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5643,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R (R Z7017 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4454,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨Z2220,Z5784,Z2220,Z2220⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R Z4908 u20 20) u84 84),Z621,Z621⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R Z6474 u40 40) u104 104),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3593,(R Z7435 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z888 u20 20),Z5021,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨Z2674,(R (R (R Z6877 u40 40) u104 104) u119 119),Z2674,Z2674⟩,⟨Z3854,Z7641,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4071,Z7701,(R u65 Z20 65)⟩,⟨Z958,(R (R Z5071 u20 20) u84 84),Z958,Z958⟩,⟨Z1771,Z5557,Z1771,Z1771⟩,⟨(R (R Z2744 u54 54) u61 61),Z6923,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4259,Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5153 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5670 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),(R Z7072 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4544,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,Z5290,Z1379,Z1379⟩,⟨(R u112 Z2280 112),Z5863,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3424,(R (R Z7283 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z686,Z4939,Z686,Z686⟩,⟨Z1580,Z5415,Z1580,Z1580⟩,⟨(R (R Z2581 u54 54) u58 58),Z6715,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3679,(R (R (R Z7479 u40 40) u80 80) u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4126 u20 20) u84 84),(R (R Z7749 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1060,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1060,Z1060⟩,⟨Z1827,(R Z5595 u100 100),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6947,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4340,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1230 u84 84),(R (R Z5180 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5699 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3118 u128 128),Z7126,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4616,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5327,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R Z2344 u125 125),(R (R Z6082 u40 40) u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R Z7319 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),Z4975,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5444 u100 100),Z1614,Z1614⟩,⟨Z2610,(R (R (R Z6788 u40 40) u80 80) u104 104),Z2610,Z2610⟩,⟨Z3741,Z7520,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4151 u20 20) u84 84),Z7799,(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5113 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,Z5617,Z1905,Z1905⟩,⟨(R (R Z2930 u104 104) u128 128),Z6985,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z334,(R Z4424 u100 100),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5210 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z5748,Z2183,Z2183⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7169 u119 119),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4703,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z5350,Z1464,Z1464⟩,⟨(R u112 Z2429 112),(R (R Z6274 u40 40) u104 104),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,Z7381,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R Z4994 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u119 119),Z6856,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3808,Z7598,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R (R Z7824 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1125,Z1125⟩,⟨Z1969,Z5648,Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R (R Z7022 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4471 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5247 u100 100),Z1331,Z1331⟩,⟨Z2233,Z5794,Z2233,Z2233⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨Z644,(R (R Z4912 u20 20) u84 84),Z644,Z644⟩,⟨(R Z1497 u125 125),Z5379,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2512 57),Z6562,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7442 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z899,Z5034,Z899,Z899⟩,⟨Z1743,(R Z5522 u100 100),Z1743,Z1743⟩,⟨Z2683,Z6891,Z2683,Z2683⟩,⟨Z3862,Z7661,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,Z7714,(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5076 u20 20) u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R (R Z2767 u119 119) u125 125),Z6928,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z291,Z4271,Z291,Z291⟩,⟨Z1182,(R (R Z5159 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5676 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4559,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1386,Z5308,Z1386,Z1386⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3430,(R Z7295 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u80 80),Z4950,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u127 Z1586 127),Z5429,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6726 u40 40) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3712,(R (R Z7485 u80 80) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4131 u20 20) u84 84),(R (R Z7759 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z5096 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1834,Z5600,Z1834,Z1834⟩,⟨Z2829,Z6957,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z321 71),Z4358,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5185 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2136,(R Z5705 u100 100),Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z7135,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4636,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1423 76),Z5334,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2380 126),Z6122,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z7333,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),Z4980,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u64 Z1626 64),(R Z5450 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2618,Z6806,Z2618,Z2618⟩,⟨Z3775,(R Z7530 u119 119),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4168 u20 20) u84 84),Z7806,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R Z5118 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1921,Z5623,Z1921,Z1921⟩,⟨(R u57 Z2945 57),(R Z6991 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4434,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5220,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z5758,Z2196,Z2196⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),Z7179,(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4712,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5355 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z6334 u80 80),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3570,(R Z7396 u119 119),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R Z4999 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u119 119),(R (R Z6864 u40 40) u104 104),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3828,(R (R Z7613 u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R Z7829 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u104 104),(R Z5655 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7037,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4492 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5252 u100 100),Z1339,Z1339⟩,⟨Z2239,Z5811,Z2239,Z2239⟩,⟨Z3375,(R (R Z7243 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z650,(R (R Z4918 u20 20) u84 84),Z650,Z650⟩,⟨(R u126 Z1533 126),Z5385,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2541 121),Z6622,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R (R (R Z7448 u40 40) u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z910,Z5052,Z910,Z910⟩,⟨Z1756,(R Z5527 u100 100),Z1756,Z1756⟩,⟨Z2703,Z6897,Z2703,Z2703⟩,⟨Z3868,(R (R Z7668 u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R (R Z7680 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z915,(R (R Z5062 u20 20) u84 84),Z915,Z915⟩,⟨(R Z1761 u100 100),Z5536,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6912 u40 40) u104 104),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z265,Z4242,(R (R Z7843 u40 40) u104 104),Z265⟩,⟨(R u7 Z1143 7),(R (R Z5144 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5661 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7059,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4507 u100 100),Z440,Z440⟩,⟨Z1349,Z5268,Z1349,Z1349⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨Z3385,Z7255,Z3385,Z3385⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨(R u126 Z1542 126),Z5395,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),(R (R Z6678 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,(R Z7457 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4111,(R (R (R Z7726 u40 40) u104 104) u119 119),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5082 u20 20) u84 84),Z1038,Z1038⟩,⟨(R Z1815 u100 100),(R Z5587 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2803 126),(R Z6937 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z297,Z4301,Z297,Z297⟩,⟨Z1212,(R (R Z5166 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2102 57),(R Z5684 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3078 64),Z7107,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z483,Z4578,Z483,Z483⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z5990,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,(R (R (R Z7302 u40 40) u80 80) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1595 127),Z5435,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2596,(R Z6749 u80 80),Z2596,Z2596⟩,⟨Z3719,Z7502,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4139 u20 20) u84 84),(R Z7768 u119 119),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z5102 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1876,Z5608,Z1876,Z1876⟩,⟨(R u64 Z2887 64),Z6972,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4376 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),Z5195,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5723,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7156,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4675,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1433,Z5342,Z1433,Z1433⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6174 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4986,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5465,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2637,Z6827,Z2637,Z2637⟩,⟨Z3783,Z7550,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4179 u20 20) u84 84),Z7813,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5124 u20 20) u84 84),Z1115,Z1115⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5639,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7009,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4448,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1316,Z5237,Z1316,Z1316⟩,⟨Z2213,Z5780,Z2213,Z2213⟩,⟨Z3324,(R (R (R Z7197 u40 40) u80 80) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z599,(R (R Z4904 u20 20) u84 84),Z599,Z599⟩,⟨Z1481,Z5367,Z1481,Z1481⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6394,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3587,(R (R (R Z7418 u40 40) u80 80) u104 104),Z3587,Z3587⟩⟩,⟨⟨Z882,Z5017,Z882,Z882⟩,⟨(R u65 Z1704 65),Z5510,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R (R Z6874 u40 40) u104 104),Z2669,Z2669⟩,⟨Z3839,Z7637,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4051 u20 20) u84 84),Z7695,(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z5067 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6920,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4247,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5667 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R (R Z7063 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4524,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1373,Z5281,Z1373,Z1373⟩,⟨(R u112 Z2274 112),Z5857,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3413,(R (R Z7273 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z683,Z4935,Z683,Z683⟩,⟨Z1547,Z5410,Z1547,Z1547⟩,⟨Z2563,(R Z6710 u119 119),Z2563,Z2563⟩,⟨Z3674,(R Z7470 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u20 20) u84 84),Z7741,(R u65 Z34 65)⟩,⟨Z1054,(R (R Z5086 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1821,(R Z5592 u100 100),Z1821,Z1821⟩,⟨(R u126 Z2812 126),(R Z6942 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4318,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1224,(R (R Z5170 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z5695 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3095 u58 58),Z7121,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z493,Z4607,Z493,Z493⟩,⟨Z1398,Z5322,Z1398,Z1398⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨Z3470,Z7309,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),Z4964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨Z2605,Z6766,Z2605,Z2605⟩,⟨Z3737,Z7510,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u20 20) u84 84),(R (R Z7789 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5109 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1898,Z5613,Z1898,Z1898⟩,⟨(R (R Z2926 u119 119) u128 128),Z6980,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4411,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5205,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z5741,Z2173,Z2173⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z7164 u40 40) u104 104),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4688,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z5347,Z1447,Z1447⟩,⟨Z2401,(R Z6234 u80 80),Z2401,Z2401⟩,⟨Z3533,Z7375,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),(R Z4991 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨Z2649,(R (R Z6843 u40 40) u104 104),Z2649,Z2649⟩,⟨Z3803,(R (R Z7583 u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4183 u20 20) u84 84),Z7821,(R (R Z190 u84 84) u100 100)⟩,⟨Z1121,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1121,Z1121⟩,⟨Z1955,Z5644,Z1955,Z1955⟩,⟨(R u121 Z2956 121),Z7018,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4456,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,Z5243,Z1325,Z1325⟩,⟨Z2222,Z5786,Z2222,Z2222⟩,⟨Z3351,(R (R Z7222 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z628,(R (R (R Z4909 u20 20) u84 84) u100 100),Z628,Z628⟩,⟨Z1490,Z5373,Z1490,Z1490⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z6490 u119 119),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3594,(R Z7437 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z890 u20 20),Z5026,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1724,Z5518,Z1724,Z1724⟩,⟨Z2677,Z6879,Z2677,Z2677⟩,⟨Z3858,(R (R Z7647 u40 40) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R (R Z7707 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5073 u20 20) u84 84),Z961,Z961⟩,⟨Z1773,Z5560,Z1773,Z1773⟩,⟨Z2755,Z6924,Z2755,Z2755⟩⟩,⟨⟨Z288,Z4262,Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5154 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5672 u100 100),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u121 Z3048 121),(R Z7073 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,Z4547,Z472,Z472⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R u112 (R u76 Z2281 76) 112),Z5864,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3425,(R (R Z7285 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z699 u80 80),(R Z4940 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1581,(R Z5419 u100 100),Z1581,Z1581⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6716 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,(R (R (R Z7480 u40 40) u80 80) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4127 u20 20) u84 84),Z7752,(R u1 Z38 1)⟩,⟨Z1064,(R (R Z5092 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1828,(R Z5596 u100 100),Z1828,Z1828⟩,⟨(R u126 Z2818 126),Z6949,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1231 u84 84),(R (R Z5181 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2126 121),(R Z5700 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u128 128),(R Z7127 u119 119),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4627,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1417 u12 12),(R Z5328 u100 100),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2345 u125 125),Z6106,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3493,Z7320,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z745 71),Z4976,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1616 64),(R Z5445 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2611,Z6798,Z2611,Z2611⟩,⟨Z3756,Z7524,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4154 u20 20) u84 84),Z7801,(R u65 Z71 65)⟩,⟨Z1103,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1103,Z1103⟩,⟨Z1909,Z5619,Z1909,Z1909⟩,⟨(R u57 Z2939 57),(R (R Z6987 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4428,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,Z5212,Z1282,Z1282⟩,⟨Z2185,Z5750,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7173 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4704,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5352 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6294 u80 80),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3566,Z7386,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z4996 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5485,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u119 119),(R (R Z6858 u40 40) u104 104),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3809,Z7605,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4202,(R (R Z7825 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1126,Z1126⟩,⟨(R Z1971 u104 104),Z5650,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7027 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4472 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z5248 u100 100),Z1336,Z1336⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨Z3357,(R (R Z7233 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z646,(R (R Z4913 u20 20) u84 84),Z646,Z646⟩,⟨(R Z1498 u125 125),Z5380,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z6582 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R (R Z7443 u80 80) u119 119),Z3620,Z3620⟩⟩,⟨⟨Z907,Z5045,Z907,Z907⟩,⟨Z1744,(R Z5523 u100 100),Z1744,Z1744⟩,⟨Z2693,Z6892,Z2693,Z2693⟩,⟨Z3863,(R (R Z7662 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R Z7717 u119 119),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5077 u20 20) u84 84),Z969,Z969⟩,⟨Z1790,Z5579,Z1790,Z1790⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z6932 u80 80),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z293,Z4278,Z293,Z293⟩,⟨Z1184,(R (R Z5160 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R Z5677 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R Z7078 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4567,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,Z5310,Z1388,Z1388⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨Z3441,(R Z7297 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u80 80),Z4952,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u127 Z1588 127),(R Z5431 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2587,Z6732,Z2587,Z2587⟩,⟨Z3713,(R (R Z7488 u80 80) u119 119),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4132 u20 20) u84 84),(R (R Z7760 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1073,(R (R Z5097 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨Z2848,(R Z6958 u119 119),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4360,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R Z5187 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5709,Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R (R Z7147 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4638,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1424,Z5337,Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z6130,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),Z4981,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1633,(R Z5451 u100 100),Z1633,Z1633⟩,⟨Z2626,Z6812,Z2626,Z2626⟩,⟨Z3776,(R (R Z7534 u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4172 u20 20) u84 84),(R (R Z7808 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5119 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1922,Z5626,Z1922,Z1922⟩,⟨(R u57 Z2946 57),Z6992,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4436,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5222,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨Z3317,(R (R Z7183 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4714,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1473 u61 61),(R Z5357 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6362,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3579,(R Z7398 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R Z5000 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5501,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u119 119),Z6865,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3830,(R (R Z7623 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4223,(R Z7832 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5139 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,(R Z5657 u100 100),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7048 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4499 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z5255 u100 100),Z1340,Z1340⟩,⟨Z2240,Z5812,Z2240,Z2240⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩,⟨⟨Z651,(R (R Z4919 u20 20) u84 84),Z651,Z651⟩,⟨(R u126 Z1535 126),Z5387,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),(R Z6626 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7449 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z911 u84 84),Z5054,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1757,(R Z5528 u100 100),Z1757,Z1757⟩,⟨(R Z2713 u100 100),Z6901,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3875,Z7669,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3963,(R (R (R Z7681 u40 40) u104 104) u119 119),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),(R (R Z5063 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1762 u100 100),Z5539,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6915,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z267,Z4243,(R (R Z7844 u40 40) u104 104),Z267⟩,⟨(R u7 Z1145 7),(R (R Z5145 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5663 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7060,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R Z4508 u100 100),Z459,Z459⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨Z2256,Z5833,Z2256,Z2256⟩,⟨Z3386,(R (R Z7260 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u126 Z1544 126),Z5403,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),(R (R Z6682 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,(R (R (R Z7463 u40 40) u80 80) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4112,(R Z7729 u119 119),(R u65 Z31 65)⟩,⟨Z1041,(R (R Z5083 u20 20) u84 84),Z1041,Z1041⟩,⟨(R Z1816 u100 100),(R Z5588 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2806 126),(R Z6938 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,Z4302,Z298,Z298⟩,⟨Z1217,(R (R Z5167 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u121 Z2112 121),(R Z5685 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3088 64),(R (R Z7113 u40 40) u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z485,Z4579,Z485,Z485⟩,⟨Z1393,Z5318,Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z5994,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3455,(R Z7303 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),Z4957,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z5437,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2598,Z6757,Z2598,Z2598⟩,⟨Z3722,Z7504,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4140 u20 20) u84 84),Z7774,(R u65 Z64 65)⟩,⟨Z1079,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1079,Z1079⟩,⟨Z1879,Z5609,Z1879,Z1879⟩,⟨(R (R Z2901 u40 40) u54 54),Z6975,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u71 Z328 71),Z4399,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5198,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z5727,Z2164,Z2164⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7157 u119 119),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4679,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1436 76),Z5343,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2391 126),Z6194,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R (R Z7357 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4987,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5468,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2642,(R Z6828 u119 119),Z2642,Z2642⟩,⟨Z3786,(R (R Z7557 u40 40) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4180 u20 20) u84 84),Z7815,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R (R Z5125 u20 20) u84 84),Z1116,Z1116⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5640,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R (R Z7011 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4451,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1319,Z5238,Z1319,Z1319⟩,⟨Z2216,Z5781,Z2216,Z2216⟩,⟨Z3333,(R (R Z7210 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z609,(R (R Z4905 u20 20) u84 84),Z609,Z609⟩,⟨Z1484,Z5368,Z1484,Z1484⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z6430 u40 40) u104 104),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3589,(R Z7423 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z883,Z5018,Z883,Z883⟩,⟨Z1706,Z5511,Z1706,Z1706⟩,⟨Z2671,(R (R Z6875 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3840,(R (R Z7638 u40 40) u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4052 u20 20) u84 84),Z7698,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5068 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1767,Z5553,Z1767,Z1767⟩,⟨(R (R Z2741 u54 54) u61 61),Z6921,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4248,Z284,Z284⟩,⟨(R u71 Z1158 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5668 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7064,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4539,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5858,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3415,(R Z7277 u119 119),Z3415,Z3415⟩⟩,⟨⟨Z684,Z4937,Z684,Z684⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨Z2570,Z6713,Z2570,Z2570⟩,⟨Z3675,(R Z7472 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4123 u20 20) u84 84),(R (R Z7743 u40 40) u104 104),Z35⟩,⟨Z1056,(R (R Z5088 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1822,(R Z5593 u100 100),Z1822,Z1822⟩,⟨(R u126 Z2813 126),(R Z6944 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4328,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1228,(R (R Z5178 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u121 Z2121 121),(R Z5696 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3106,(R (R Z7123 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z512,Z4610,Z512,Z512⟩,⟨Z1401,Z5324,Z1401,Z1401⟩,⟨Z2336,(R Z6042 u80 80),Z2336,Z2336⟩,⟨Z3471,Z7312,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4966,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1611,Z5441,Z1611,Z1611⟩,⟨Z2607,(R (R Z6774 u40 40) u104 104),Z2607,Z2607⟩,⟨Z3738,Z7514,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4148 u20 20) u84 84),(R (R (R Z7790 u40 40) u104 104) u119 119),(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5110 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1900,Z5614,Z1900,Z1900⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),(R Z6981 u119 119),(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4416,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5206,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5744,Z2177,Z2177⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7165 u40 40) u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4695,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1459,Z5348,Z1459,Z1459⟩,⟨(R (R Z2426 u48 48) u63 63),Z6254,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3534,(R (R Z7378 u40 40) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z4992 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R Z6847 u119 119),Z2655,Z2655⟩,⟨Z3805,Z7590,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4184 u20 20) u84 84),(R Z7822 u119 119),Z194⟩,⟨Z1123,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1123,Z1123⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z7020,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4460,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5244,Z1326,Z1326⟩,⟨Z2226,Z5791,Z2226,Z2226⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨Z631,(R (R Z4910 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1495 u125 125),Z5374,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2507,Z6526,Z2507,Z2507⟩,⟨Z3595,(R (R (R Z7439 u40 40) u80 80) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z895,Z5027,Z895,Z895⟩,⟨Z1726,Z5519,Z1726,Z1726⟩,⟨Z2678,(R Z6883 u119 119),Z2678,Z2678⟩,⟨Z3859,Z7650,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4076 u100 100),Z7710,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5074 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨Z2764,Z6925,Z2764,Z2764⟩⟩,⟨⟨Z289,Z4263,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5674 u100 100),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7074 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z476,Z4548,Z476,Z476⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z5866,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,(R (R (R Z7286 u40 40) u104 104) u119 119),Z3427,Z3427⟩⟩,⟨⟨(R Z700 u80 80),Z4942,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1582,Z5421,Z1582,Z1582⟩,⟨(R Z2584 u58 58),Z6718,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R (R (R Z7481 u40 40) u80 80) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u20 20) u84 84),(R (R Z7754 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1067,(R (R Z5093 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1832,Z5598,Z1832,Z1832⟩,⟨Z2821,Z6951,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z319 71),Z4351,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1233 u84 84),(R (R Z5183 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2128 121),(R Z5702 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z7129,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4631,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5330,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2346 u125 125),(R Z6110 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,(R (R Z7327 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1623,(R Z5448 u100 100),Z1623,Z1623⟩,⟨Z2612,(R (R Z6801 u40 40) u104 104),Z2612,Z2612⟩,⟨Z3757,(R (R Z7526 u40 40) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4160 u20 20) u84 84),(R Z7802 u119 119),Z88⟩,⟨Z1104,(R (R Z5116 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1919,Z5620,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6988,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4430,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5213,Z1288,Z1288⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7175,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4710,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5353 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2431 112),(R Z6310 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3568,(R (R Z7388 u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z4997 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u119 119),Z6859,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3823,(R (R Z7607 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4204,(R (R (R Z7826 u40 40) u104 104) u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1127,Z1127⟩,⟨(R Z1972 u104 104),(R Z5653 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7029 u40 40) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4476 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R Z5249 u100 100),Z1337,Z1337⟩,⟨Z2237,Z5808,Z2237,Z2237⟩,⟨Z3372,(R Z7237 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4915 u20 20) u84 84),Z647,Z647⟩,⟨(R Z1499 u125 125),Z5382,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7444 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z908,Z5049,Z908,Z908⟩,⟨Z1746,(R Z5524 u100 100),Z1746,Z1746⟩,⟨Z2694,Z6894,Z2694,Z2694⟩,⟨Z3864,Z7665,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R (R Z7718 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5078 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1791,Z5581,Z1791,Z1791⟩,⟨(R Z2770 u125 125),(R Z6933 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z294,Z4283,Z294,Z294⟩,⟨Z1186,(R (R Z5161 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u57 Z2097 57),(R Z5678 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),(R Z7080 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4570,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z5962,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z7298 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),Z5432,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2589,(R Z6733 u80 80),Z2589,Z2589⟩,⟨Z3715,Z7491,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4134 u20 20) u84 84),(R (R Z7761 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1074,(R (R Z5098 u20 20) u84 84),Z1074,Z1074⟩,⟨(R Z1839 u40 40),Z5603,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2851 u63 63),Z6959,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5714,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7150,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4639,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1426 76),Z5338,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),Z6138,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,(R (R Z7338 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z779 u12 12),Z4982,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1634,(R Z5452 u100 100),Z1634,Z1634⟩,⟨Z2630,(R (R Z6813 u40 40) u104 104),Z2630,Z2630⟩,⟨Z3778,(R (R Z7541 u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4174 u20 20) u84 84),(R (R Z7809 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R (R Z5121 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z6995,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4438,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5223 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z5765,Z2207,Z2207⟩,⟨Z3318,(R Z7189 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z596 76),Z4715,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1474,(R Z5358 u100 100),Z1474,Z1474⟩,⟨(R u127 Z2439 127),Z6370,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3581,(R Z7403 u80 80),Z3581,Z3581⟩⟩,⟨⟨Z859,Z5008,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5504,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6867,Z2666,Z2666⟩,⟨Z3833,(R (R Z7625 u40 40) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4235,(R (R Z7834 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5140 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u104 104),(R Z5658 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7055,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4500 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨Z2242,Z5814,Z2242,Z2242⟩,⟨Z3378,(R Z7247 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u126 Z1536 126),Z5388,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2544 121),(R (R Z6634 u40 40) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z7451 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5059 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1758,(R Z5529 u100 100),Z1758,Z1758⟩,⟨(R Z2714 u84 84),(R Z6902 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3881,Z7671,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3967,(R Z7684 u119 119),(R u1 Z14 1)⟩,⟨Z928,(R (R Z5064 u20 20) u84 84),Z928,Z928⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨Z2719,Z6918,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4245,(R (R (R Z7845 u40 40) u104 104) u119 119),Z268⟩,⟨(R u7 Z1146 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5664 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7061,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4515,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1364,Z5274,Z1364,Z1364⟩,⟨(R u112 Z2269 112),Z5835,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3388,(R (R Z7267 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4933,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5406,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2556,(R (R (R Z6686 u40 40) u104 104) u119 119),Z2556,Z2556⟩,⟨Z3671,(R Z7466 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,Z7734,(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5084 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1817,(R Z5589 u100 100),Z1817,Z1817⟩,⟨(R u126 Z2807 126),(R Z6939 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4303,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R Z5168 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z5693 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3089 64),(R Z7117 u119 119),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z486,Z4584,Z486,Z486⟩,⟨Z1394,Z5319,Z1394,Z1394⟩,⟨Z2325,(R (R Z6010 u40 40) u104 104),Z2325,Z2325⟩,⟨Z3456,Z7307,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),Z5438,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2599,(R (R Z6759 u40 40) u104 104),Z2599,Z2599⟩,⟨Z3733,Z7506,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z7777 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5105 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1893,Z5611,Z1893,Z1893⟩,⟨Z2917,Z6976,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z329 71),Z4403,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5199,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z5729,Z2166,Z2166⟩,⟨(R u127 Z3256 127),(R (R Z7158 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4683,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),Z5344,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),Z6202,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z7360,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),Z4988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5470,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2643,(R (R Z6834 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3789,(R (R Z7559 u40 40) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4181 u20 20) u84 84),(R Z7817 u119 119),(R (R Z162 u12 12) u20 20)⟩,⟨Z1118,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1118,Z1118⟩,⟨(R (R Z1949 u46 46) u54 54),Z5641,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7014,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4452,Z387,Z387⟩,⟨Z1320,Z5239,Z1320,Z1320⟩,⟨Z2217,Z5783,Z2217,Z2217⟩,⟨Z3339,(R Z7214 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R Z4906 u20 20) u84 84),Z620,Z620⟩,⟨Z1485,Z5370,Z1485,Z1485⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6442,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3591,(R (R Z7433 u80 80) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),Z5019,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨Z2672,(R (R Z6876 u40 40) u104 104),Z2672,Z2672⟩,⟨Z3841,Z7639,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R (R Z7700 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5070 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1770,Z5556,Z1770,Z1770⟩,⟨(R (R Z2743 u54 54) u61 61),Z6922,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4255,Z285,Z285⟩,⟨(R u71 Z1161 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5669 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z7070 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4543,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1378,Z5289,Z1378,Z1378⟩,⟨(R u76 Z2278 76),Z5860,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3422,(R (R Z7278 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z685,Z4938,Z685,Z685⟩,⟨Z1554,Z5413,Z1554,Z1554⟩,⟨Z2576,Z6714,Z2576,Z2576⟩,⟨Z3677,(R (R Z7473 u80 80) u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4124 u20 20) u84 84),Z7746,(R u1 Z36 1)⟩,⟨Z1058,(R (R Z5089 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1826,(R Z5594 u100 100),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6946,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R (R Z5179 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5698 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3117,Z7124,Z3117,Z3117⟩⟩,⟨⟨(R Z514 u12 12),Z4614,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1407,Z5325,Z1407,Z1407⟩,⟨(R Z2342 u125 125),Z6062,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,Z7318,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z4967 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1612,(R Z5443 u100 100),Z1612,Z1612⟩,⟨Z2608,(R Z6780 u80 80),Z2608,Z2608⟩,⟨Z3739,(R (R Z7517 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4150 u20 20) u84 84),(R (R Z7798 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5112 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,Z5615,Z1903,Z1903⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z6983,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4422 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5209,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R (R Z7166 u40 40) u104 104) u119 119),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4699,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,Z5349,Z1461,Z1461⟩,⟨(R u112 Z2428 112),Z6262,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3563,Z7379,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z4993 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5478,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R (R Z6851 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3806,(R (R Z7592 u40 40) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4192,(R (R Z7823 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1124,Z1124⟩,⟨Z1968,Z5647,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z7021 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4462,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1328,Z5245,Z1328,Z1328⟩,⟨Z2232,Z5793,Z2232,Z2232⟩,⟨Z3353,Z7231,Z3353,Z3353⟩⟩,⟨⟨Z635,(R (R Z4911 u20 20) u84 84),Z635,Z635⟩,⟨(R Z1496 u125 125),Z5377,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z6550 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7440 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z897,Z5033,Z897,Z897⟩,⟨Z1729,(R Z5521 u100 100),Z1729,Z1729⟩,⟨Z2680,Z6889,Z2680,Z2680⟩,⟨Z3861,Z7654,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R (R Z7713 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5075 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R (R Z2766 u119 119) u125 125),(R (R Z6927 u40 40) u104 104),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z290,Z4264,Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5157 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5675 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7075 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4554,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,Z5307,Z1385,Z1385⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5869,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3428,(R Z7294 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u80 80),Z4943,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u127 Z1583 127),Z5428,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6721,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R (R (R (R Z7482 u40 40) u80 80) u104 104) u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4130 u20 20) u84 84),Z7757,(R u1 Z40 1)⟩,⟨Z1070,(R (R Z5094 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨Z2826,(R (R Z6954 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),Z4356,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1234 u84 84),(R (R Z5184 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2131,(R Z5703 u100 100),Z2131,Z2131⟩,⟨Z3121,(R (R Z7132 u40 40) u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z522 76),Z4635,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1421,Z5331,Z1421,Z1421⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6114,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3501,Z7332,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z4979 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u64 Z1625 64),(R Z5449 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2613,Z6804,Z2613,Z2613⟩,⟨Z3763,Z7529,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4167 u20 20) u84 84),(R (R Z7803 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5117 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1920,Z5622,Z1920,Z1920⟩,⟨(R u57 Z2941 57),Z6990,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4431,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1302,Z5219,Z1302,Z1302⟩,⟨Z2188,Z5757,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7176,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4711,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5354 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3569,(R (R Z7390 u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R Z4998 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5497,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z6861,Z2663,Z2663⟩,⟨Z3824,Z7610,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4208 u100 100),Z7828,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1128,Z1128⟩,⟨(R Z1973 u104 104),(R Z5654 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7030 u40 40) u104 104) u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4484 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5250 u100 100),Z1338,Z1338⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨Z649,(R (R Z4916 u20 20) u84 84),Z649,Z649⟩,⟨(R u126 Z1530 126),Z5384,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2538 121),(R (R Z6610 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7446 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z909,Z5051,Z909,Z909⟩,⟨Z1755,(R Z5526 u100 100),Z1755,Z1755⟩,⟨Z2697,(R (R Z6896 u40 40) u104 104),Z2697,Z2697⟩,⟨Z3866,Z7667,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4102,(R (R Z7723 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5079 u20 20) u84 84),Z1030,Z1030⟩,⟨(R Z1813 u100 100),Z5582,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6934 u80 80),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z295,Z4291,Z295,Z295⟩,⟨Z1197,(R (R Z5162 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R Z5681 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R (R Z7090 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4571,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,Z5314,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5970 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R Z7299 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1592 127),Z5433,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2590,(R (R Z6743 u40 40) u104 104),Z2590,Z2590⟩,⟨Z3716,(R (R Z7496 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4136 u20 20) u84 84),(R (R (R Z7762 u40 40) u104 104) u119 119),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z5099 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1871,Z5605,Z1871,Z1871⟩,⟨Z2878,(R (R Z6966 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5190 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5715,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z7153 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z535,Z4640,Z535,Z535⟩,⟨(R u76 Z1430 76),(R Z5340 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6146,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3521,(R (R Z7348 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4983,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1637,Z5461,Z1637,Z1637⟩,⟨Z2632,(R Z6817 u119 119),Z2632,Z2632⟩,⟨Z3780,Z7544,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4176 u20 20) u84 84),(R (R Z7810 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R (R Z5122 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1924,Z5629,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6996 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5233,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,Z5766,Z2210,Z2210⟩,⟨Z3319,(R Z7193 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4716,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1475,(R Z5360 u100 100),Z1475,Z1475⟩,⟨(R u127 Z2444 127),(R (R Z6382 u40 40) u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3583,(R (R (R Z7406 u40 40) u80 80) u104 104),Z3583,Z3583⟩⟩,⟨⟨Z864,Z5009,Z864,Z864⟩,⟨(R u65 Z1701 65),Z5506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,(R (R Z6869 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3835,Z7634,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z247,Z4239,(R (R Z7835 u40 40) u104 104),Z247⟩,⟨(R u7 Z1139 7),(R (R Z5142 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5659 u100 100),Z1977,Z1977⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4502 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1343,Z5264,Z1343,Z1343⟩,⟨Z2244,Z5826,Z2244,Z2244⟩,⟨Z3382,Z7250,Z3382,Z3382⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨(R u126 Z1539 126),Z5391,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),Z6646,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,(R Z7454 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5060 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1759 u100 100),(R Z5530 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6903,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3892,(R Z7672 u119 119),Z3892,Z3892⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32790 ok32790)
