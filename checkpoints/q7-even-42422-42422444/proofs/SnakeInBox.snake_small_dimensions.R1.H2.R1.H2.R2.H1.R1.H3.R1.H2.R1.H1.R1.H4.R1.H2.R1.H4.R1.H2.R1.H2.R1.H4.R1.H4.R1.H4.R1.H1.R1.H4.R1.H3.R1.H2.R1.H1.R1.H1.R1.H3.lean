import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 909820588183601188) (lf 57349)) (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8634103146174271488052) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 8559955859918876213260) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552966797) (lf 3244383) (lf 7453340390867895566392) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 1008926169741606936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 9150539925943575281722) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 8560226075896518934540) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801155093) (lf 136348770959384) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 7896125283639350624284) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 981896874993221704) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 6789095455934860443670) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 9329049664) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 16644751572) (lf 9150593986731289870426) (lf 16644751572) (lf 16644751572)) (node (lf 3195157) (lf 7674674281662374150170) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3350935) (lf 6789167522324991524902) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1116991671687872536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1008906378532094006) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 7231817308207136849932) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3309929) (lf 7453367415764194721854) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 128650377510936) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301387) (lf 126450682888256) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856929895) (lf 6272613642368306118676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957683957892) (lf 954857684640038923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995733) (lf 8634085118581622439964) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 1117015860944044104) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 6789167513528898502678) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 1053954470104891403) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 819754092523339828) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 1117021358502314090) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 909815090625413152) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 909818390502785062) (lf 10000375941)) (node (lf 1035927981531652258) (lf 119852807749656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98530627489893313900199942) (lf 963870383332311094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 828739301008506892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 7822230220953321111580) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 1053958868151468096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 7453232284685629177876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117659959222418) (lf 100059853537291) (lf 117659959222418) (lf 117659959222418)) (node (lf 93696104730989123407757334) (lf 819749694476828716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 186922681647124) (lf 8265123241897275113548) (lf 186922681647124) (lf 186922681647124)) (node (lf 2015422) (lf 8560172038198548529174) (lf 2015422) (lf 2015422))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 1053941275965259828) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 134701583253540) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 6789194540624220913696) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1663115) (lf 3424597) (lf 909820589526040618) (lf 1663115)) (node (lf 58827831877675) (lf 1035940071326973976) (lf 58827831877675) (lf 58827831877675)) (node (lf 1477237857751474246) (lf 981886979388473402) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 136904835916005) (lf 7305703363693911605260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 85766739329052) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448519) (lf 1026943867054456896) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 8560117993903508357140) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 9328721984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 1035922479140831276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 9150611997831264501844) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 7674566195271317061658) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 774704900767711256) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592289) (lf 8486457135990288580660) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 1103509466014089296) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7305793446681575456800) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 909823886718533668) (lf 155659)) (node (lf 6644097059) (lf 1116987273641295896) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715075) (lf 9150620987438333214772) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099008067021611204) (lf 6493929530858903093260) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 7527046286980976582794) (lf 3514795) (lf 7674728341350577111096) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 1117012562409111576) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 9150566947541339553850) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690218) (lf 8559964871516177481748) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 83418980840616371454885892) (lf 954848888546885643) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824083) (lf 8265096193911231774748) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 981901273039798344) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 7453205264187376533526) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635348) (lf 112155286896651) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576115739) (lf 963864885774172204) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1053962167089184858) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7674728324857902694426) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3195205) (lf 7010591501604692099110) (lf 1597603)) (node (lf 56628540203047) (lf 1035927976698888216) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 100063074844726) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 8559982881516640485388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3441003) (lf 8560226103384309628990) (lf 1695889)) (node (lf 1062952877763674252) (lf 774704902110019612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 954875276826345536) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143398363182) (lf 7231844334202947633172) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 47830433718291) (lf 1053936877918584843) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098979476296319124) (lf 1026906484464451612) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698586323) (lf 1117018059967332424) (lf 14698586323) (lf 14698586323)) (node (lf 16712016057) (lf 8560081966206000955414) (lf 16712016057) (lf 16712016057))) (node (node (lf 6936696433977169445004) (lf 1117004865827602443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844155546) (lf 837768491032854580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101304989) (lf 1103478675124649996) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 7231871362397781671968) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3375437) (lf 6789194546121779052586) (lf 319495)) (node (lf 1515687) (lf 128649974513688) (lf 1515687) (lf 1515687)) (node (lf 127008023044291) (lf 9150566945342316298294) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 6272640659568023879692) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8486313007608072929308) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1008923970718318656) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 6789167512429386874900) (lf 7584161873) (lf 7584161873))) (node (node (lf 31337759301653) (lf 100063074762763) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 9150611993433217990732) (lf 14295916741) (lf 14295916741)) (node (lf 991329) (lf 7674755344256643710998) (lf 991329) (lf 991329))) (node (node (lf 6375858207) (lf 123154631360608) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 1035926877187407924) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305041) (lf 1103478677137915946) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 7674638256163890004000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 7453313364872084783152) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1008922871206674456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 102262098100282) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 7305739392490930634764) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161191059) (lf 94567328481304) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 981870486714056732) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 1117015860944044096) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 117653516058635) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 918828887084433452) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 9150639019429028773972) (lf 16577650887) (lf 16577650887)) (node (lf 3195149) (lf 909811792090529818) (lf 3195149) (lf 3195149))) (node (node (lf 87045020344130017658339344) (lf 85766739034136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11806208975238511067168) (lf 8412679166894570913844) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 7674737335355692335136) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 909828284765110308) (lf 548883)) (node (lf 15235113123) (lf 98960878764056) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8264979114614571089974) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7674521151578461880332) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 3457381) (lf 7674737348549831868472) (lf 385041)) (node (lf 1351106279510458380) (lf 123152819290136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 9150620990736868098106) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 6789095454835348815892) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339626117) (lf 85769423388683) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 9150539909450900865052) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322190992) (lf 981902372551442504) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130775) (lf 792716001010810902) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397525) (lf 125351037042699) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629402) (lf 8412724198492798189612) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 1053965465624068192) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7674755346455666966554) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7674674288259443916838) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1008908577555300376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276495052932) (lf 8265060179407863906358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 6493974566855176880140) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 3162479) (lf 936856480941473860) (lf 1433759)) (node (lf 3288719399) (lf 8264916049926136627228) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 1035940071326974016) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411994799) (lf 8560009907512451268628) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84022336846697872777953286) (lf 98960341893131) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 1053928082228723740) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 1117021358502264904) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 7674674279463350894614) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 1008922871206674443) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107373) (lf 98960878862388) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1103483073708097556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 747685505382268960) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3490125) (lf 7453313361573549899818) (lf 1138699)) (node (lf 15637881009) (lf 116553870278680) (lf 15637881009) (lf 15637881009)) (node (lf 126458200121538) (lf 1026920778115612726) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642341) (lf 6789167508031340363788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 7822239228152575868956) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 117655261069376) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488242360368) (lf 7305703368091958116372) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 837764096207568940) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 963886876006727764) (lf 14832803989) (lf 14832803989)) (node (lf 794689) (lf 6125039693076896153626) (lf 794689) (lf 794689))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 8265060178308352278580) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 1103490772705525816) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7305739403486046912544) (lf 3162411) (lf 3162411)))) (node (node (node (lf 81000834017453136398098442) (lf 3490135) (lf 7305766433879904206896) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 116555749425176) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 981886979388538938) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 8781478918390379118604) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 4295163915) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1053928081825726492) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1117018059967332416) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 123154631229504) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 8634085150467459645526) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326221) (lf 6494019610548032061466) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954589) (lf 1026906483658555416) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 8486484157588052852788) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 909815091967901728) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 936859778536783908) (lf 1204357)) (node (lf 29140078338053) (lf 1026919677798285336) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 918834384642506806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214755541699262988326) (lf 6272586616372495335436) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647179) (lf 3408231) (lf 8560199078488010473528) (lf 647179)) (node (lf 130304007577771) (lf 1117018059967332376) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495239061920104460) (lf 117653516124224) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 7453178241490100633620) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733704834072708) (lf 94562295316491) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 8265123215508996046876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159329734800) (lf 1035947767908483144) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023607) (lf 6789149499130388987926) (lf 2023607) (lf 2023607))) (node (node (lf 86322065875085) (lf 136347495497739) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648923) (lf 8634112148975479734316) (lf 103916399648923) (lf 103916399648923)) (node (lf 990912328639266970) (lf 1053967664647323748) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 8560226083593100328986) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 7453340380972290916390) (lf 4630814725)) (node (lf 12282355879) (lf 4832362520) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 8265096208204882935862) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 7305631306099873546252) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3309935) (lf 8560226109981379395658) (lf 1187857)) (node (lf 4228243499) (lf 6715425576528734748700) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 981901273039798336) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 909808493555646484) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 981883680853491723) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 8264952087519248678956) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 9150539935839179931724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 134156258083004) (lf 8560145016600784257046) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2214846487) (lf 1008923970718318603) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 981883680853590068) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 1103492969447112726) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 7231889376796291186720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 614411) (lf 3244369) (lf 7453367404769078444074) (lf 614411)) (node (lf 1400875) (lf 136347495497752) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1116992771199991862) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044900) (lf 7674611223571009454092) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 837755296893321244) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989319) (lf 1035947767908483136) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7231952420594004721684) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 102263910432826) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 954857684640202796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9150566961834990714964) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7010483408616565243930) (lf 3260675) (lf 3260675))) (node (node (lf 18144022470681) (lf 1117021359777448042) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356228145) (lf 9150503893848021368884) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913024067) (lf 1103492972131467326) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 8560118000500578123808) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 7674755358550294872112) (lf 112711552868493)) (node (lf 129205167022243) (lf 1026938369496236056) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1116994970222919738) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245323) (lf 7674755338759085572108) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 29138736029715) (lf 123151744958475) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 1026906483658915868) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 128650377510976) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 8560226080294565445652) (lf 2007269) (lf 2007269))) (node (node (lf 8043618171440365453450) (lf 128649974513675) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11511056563710617616408) (lf 9150503889449974857772) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16711950551) (lf 8412724223781565628506) (lf 16711950551) (lf 16711950551)) (node (lf 3260687) (lf 7231916395095520575514) (lf 3260687) (lf 3260687))) (node (node (lf 123156108132508) (lf 1116978477548142616) (lf 123156108132508) (lf 123156108132508)) (node (lf 15235326147) (lf 8634085131775761973300) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 7305577262904345001996) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506485) (lf 828753594659684388) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 1044928579017981988) (lf 90117)) (node (lf 2617548835) (lf 1008900880973791256) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1026919678603984948) (lf 15235375299) (lf 15235375299)) (node (lf 1099008067021611234) (lf 8781316788803793485836) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 6346382602072256233604) (lf 3277151) (lf 8560145035292481929272) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 1026940568519524376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 963872582355566650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 5682272796012252938260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 810733698323546123) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 8265060165114212745244) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1008918473160097864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 7453178242589612261398) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 136347495432199) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8043744281021662281772) (lf 16711622837) (lf 16711622837)) (node (lf 16644833494) (lf 1026940569324912730) (lf 16644833494) (lf 16644833494)) (node (lf 3227925) (lf 828747000140202010) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7453250308979743342630) (lf 1597579)) (node (lf 10773348927598900822020) (lf 837769590141796376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 1026920777310011446) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 7305604284502109274124) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3342697) (lf 8560172060188781084734) (lf 1187979)) (node (lf 1062952877965025450) (lf 1117021358502264856) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 130306155323595) (lf 128649974579264) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076833871) (lf 6493974571253223391252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954862087519248516) (lf 963864887586111532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447573) (lf 1008892085954936860) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 1035953265466703944) (lf 5839151171) (lf 5839151171)) (node (lf 8121032761) (lf 7453250300183650320406) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506840682637) (lf 112157702848519) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 7822239241346715402292) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 936836688792289312) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 8560199068592405823526) (lf 13221601413)) (node (lf 12416589991) (lf 123151745286168) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 9150548930943806783542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 891789696731217932) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 7896017197248293535772) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 116555749425216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211025) (lf 7674593213570546450452) (lf 7584211025) (lf 7584211025))) (node (node (lf 117659959279767) (lf 954863182198259723) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015777091763) (lf 7527091331768779194412) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531270608053633044) (lf 9150566957436944203852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1949886) (lf 7453376400973216923670) (lf 1949886) (lf 1949886))) (node (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 98963563216948) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 134701985955876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 7231916398394055458848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3473749) (lf 8560199070791429079082) (lf 1155085)) (node (lf 58827831894059) (lf 112157702848536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1477237857751474244) (lf 1008908577555349562) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15638257893) (lf 7453277316283856453644) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 918820090991345692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 1035951066443415616) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 7453340371076686266388) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 112155286831115) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 1053936877918748716) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 1035944470044786772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 8560009910810986151962) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777233) (lf 810733698323546136) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737953509409) (lf 954862084565925940) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 134705744511070) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7674728328156437577760) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 1044931877552914468) (lf 286731)) (node (lf 11476983971) (lf 819754091852234776) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 1053941276368257076) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 6789077436038792790028) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3375461) (lf 8560172056890246201400) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 1026943867054456856) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1008908578629353530) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 5903651739295679725588) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626131) (lf 981870486713761803) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 8412670146501176623132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573325) (lf 1008922871206674504) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 720658410059857942) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635340) (lf 116553870278667) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 8265123224305089069100) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1117012562409291866) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 8560172040397571784730) (lf 3211543) (lf 3211543)))) (node (node (node (lf 873787397950750852) (lf 3227973) (lf 7231952430489609371686) (lf 873787397950750852)) (node (lf 10846928735012479320070) (lf 100063074762776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839618) (lf 1116992771199598646) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3457387) (lf 7674755369545411149892) (lf 1302667)) (node (lf 1062952877965025420) (lf 7527046286976412385308) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 981896874993221696) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 7305631310497920057364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650343447) (lf 94565516541963) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098981675319574676) (lf 9150611967044938924060) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14295916739) (lf 126451354222664) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 7231952421693516349462) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 1117004867103031372) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 846779546229620890) (lf 7822257255745224917044) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832804045) (lf 1103483073171226636) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 7305658338692754096160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3391821) (lf 7305703380186586021930) (lf 581639)) (node (lf 15637880999) (lf 7516717080) (lf 15637880999) (lf 15637880999)) (node (lf 127008023109831) (lf 8412724203990356328502) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 6789149493632830849036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 810733702350274588) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 1026938369496236096) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 7453250299084138692628) (lf 7584161841) (lf 7584161841))) (node (node (lf 31338296188951) (lf 1116992772475125814) (lf 31338296188951) (lf 31338296188951)) (node (lf 105015642841239) (lf 819749697698054188) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916693) (lf 9150639015030982262860) (lf 14295916693) (lf 14295916693)) (node (lf 991297) (lf 8560199059796312801302) (lf 991297) (lf 991297))) (node (node (lf 10805829787) (lf 1117015860944044043) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 98963563282484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890896033) (lf 1103492970789290026) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 8560081971703559094304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 7674674293757002055728) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 1026937269984591896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979623499) (lf 1116994970222854202) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 7453313345080875483148) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 98965375057944) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1008892084880932892) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1035953265466703936) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 882786897133862932) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 119852807749643) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558553) (lf 981879282807144492) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430036119) (lf 1117009263874408532) (lf 14430036119) (lf 14430036119)) (node (lf 3244301) (lf 6789149501329412243482) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 963856087935844376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 963869283820683316) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 666609713080860684) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 8560181050895361425440) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 936849882931986468) (lf 548899)) (node (lf 1017911383730471075) (lf 918833285130780696) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 55531042086981) (lf 837769593765707830) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 8559964867118130970636) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 3506533) (lf 8560181064089500958776) (lf 647185)) (node (lf 1351104630041640972) (lf 1117015860944044056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1116994970223247418) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 7010456383720266088468) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 1116978478823964700) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 8265105201110486532124) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 114912791199888) (lf 117655261069384) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130743) (lf 828744798566645782) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 128649974579211) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 8634085127377715462188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120960977617098) (lf 1117015860944175200) (lf 120960977617098) (lf 120960977617098)) (node (lf 3326231) (lf 909811793433018394) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 828753597209968678) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1035930175722176536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839556) (lf 8412634131997808754742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 6789122472035066576908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3244399) (lf 8560226106682844512324) (lf 1695903)) (node (lf 4228259887) (lf 8412490002516081475612) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 112157702848576) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943823) (lf 765693303332306964) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517438318590189256710) (lf 98965375156276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 1116978477548830748) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 136347495825480) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 828744801116946454) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615890572) (lf 1026937269984591883) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 918833285130879028) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034719) (lf 1103489670777962516) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3539277) (lf 7674674290458467172394) (lf 106507)) (node (lf 1908913) (lf 123151745351704) (lf 1908913) (lf 1908913)) (node (lf 126458200178887) (lf 9150611981338590085174) (lf 126458200178887) (lf 126458200178887)) (node (lf 62129454227529) (lf 7231889365801174908940) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1712273) (lf 3408249) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 1117010363385823296) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7453277320681902964756) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 981886979388424203) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 9150422824656682041388) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295802005) (lf 9150548947436481200212) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 6272613645666841002010) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 126451354222603) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 8412634130898297126964) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 1103492971728814136) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7453313356075991760928) (lf 3195179) (lf 3195179)))) (node (node (node (lf 81000834017453136196747268) (lf 3359067) (lf 7453340386469849055280) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 1117009263874179096) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 1026922976333332538) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 7453340366678639755276) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 9328656408) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 85769423683612) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1053968763756265536) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 8560181044298291658772) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 125351036977163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524816023605) (lf 7896125292435443646508) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 1008923971792142422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 1035913683047514136) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 981883682330198068) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 6789068428839538032652) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391797) (lf 8560199065293870940192) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 111056983244836) (lf 1335429)) (node (lf 55528894341157) (lf 1035926877187244056) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 954863182198341686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777123) (lf 6493947545257412608012) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385031) (lf 3424615) (lf 936849883871707192) (lf 385031)) (node (lf 130303739125901) (lf 1053968763756265496) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 119852807815232) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 7674539170375017906196) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848892909928580) (lf 94567328645164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112755220) (lf 9150566931048665137180) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1728595) (lf 119854284357704) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7453232285785140805654) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186381) (lf 954875276826345483) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 1053936878321745964) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410617757850) (lf 9150639028225121796196) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 828750296124784672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3408201) (lf 8560145025396877279270) (lf 1155205)) (node (lf 15503581351) (lf 112155286831128) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 954863184077553718) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 7453205258689818394636) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 810733699129049116) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1008922871206674496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1076488969238724782) (lf 936830091722522644) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782210711) (lf 1026919680415924276) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 8412526040109193527340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 8486466156383682871372) (lf 1744981) (lf 1744981)) (node (lf 16577847487) (lf 7305793441184017317910) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228128799) (lf 1008926169741606923) (lf 4228128799) (lf 4228128799)) (node (lf 851282596235411612) (lf 1008905279020466228) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12913153249393756454942) (lf 1103492969715548186) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 7305676353091263610912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155211) (lf 3342673) (lf 8560172049193664806954) (lf 1155211)) (node (lf 32438747504683) (lf 954875276826345496) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 102259413745722) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 8560054939110678544396) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8264979100320919928860) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 1053962166686400576) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7305739396888977145876) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 1116994971498381370) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 981879282807078956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 8634085149367948017748) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7231844337501482516506) (lf 3293443) (lf 3293443))) (node (node (lf 35736342749213) (lf 136347495825415) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356228129) (lf 7896161325630509187124) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181459523) (lf 1103490773510832196) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 7231979448788838760480) (lf 3375405) (lf 3375405)))) (node (node (node (lf 95118293049477) (lf 3539291) (lf 8560226095687728234544) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 1035945568885194776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 9150503897146556252218) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245291) (lf 909804096851623948) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 29139004497941) (lf 125353654517784) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1035913683047874588) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 1117021358502264896) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007253) (lf 8781587009179482718228) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539877081226) (lf 128652189450304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511308769138242404376) (lf 7896161321232462676012) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16711950549) (lf 8486511200076538052698) (lf 16711950549) (lf 16711950549)) (node (lf 3293455) (lf 7453277323980437848090) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 810742494416699416) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 1008905280094470196) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 909818389160312868) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3227961) (lf 828759092217905188) (lf 155653)) (node (lf 2885984291) (lf 1026915279751708696) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 9150611980239078457396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004484) (lf 675616912335618060) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 7305793459875714990136) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1035947767908483096) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8265123232001670463546) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 7231799298206673846292) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 83417800140907063963435012) (lf 85766202163211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 918820093407363100) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 112157702848584) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 6125039690877872898070) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 136347495432203) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858475188) (lf 8412679162496524402732) (lf 136351858475188) (lf 136351858475188)) (node (lf 16644833492) (lf 9150612001129799385178) (lf 16644833492) (lf 16644833492)) (node (lf 3277077) (lf 7453340374375221149722) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3547567) (lf 6789194543922755797030) (lf 1335443)) (node (lf 1368103) (lf 100059853537304) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1035927976698970166) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 7453178237092054122508) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302673) (lf 3359083) (lf 7453376422963449479230) (lf 1302673)) (node (lf 1062946280693907596) (lf 136347495825432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 7516782656) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 6789122476433113088020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 9150593952646429409308) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107586627) (lf 1053967664244621384) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264484920) (lf 8560054944608236683286) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103914386137229) (lf 112157702848523) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 819754095744565300) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305045) (lf 134699569938444) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 1044923081459793952) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 8560226090190170095654) (lf 13221666949)) (node (lf 1450151) (lf 125351036977176) (lf 1450151) (lf 1450151)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 909804095509135372) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 8264952078723155656732) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 1117009263874179136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 8560036929110215540756) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870386419851410) (lf 981884780365135883) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091751) (lf 8043600165833586163756) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681532436) (lf 8634085144969901506636) (lf 186922681532436) (lf 186922681532436)) (node (lf 16510730430) (lf 7674737329858134196246) (lf 16510730430) (lf 16510730430))) (node (node (lf 4228112407) (lf 1053965465221333003) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 1116991671687970868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338081) (lf 134702522892324) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 7305703374689027883040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3490133) (lf 7231952435987167510576) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1117004865827602456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1026922976333267002) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 8560081960708442816524) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403094675) (lf 85763786211339) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 954848888547180572) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 1053965465221333056) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305793440084505690132) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 112159514787904) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 94565516705836) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134471) (lf 9150621005030519259220) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 765696601867190298) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 819740897712504856) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 9150539922645040398388) (lf 4362543153) (lf 4362543153)) (node (lf 15772475619) (lf 5534689831825006821388) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 8560172043696106668064) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 882806686598234148) (lf 548875)) (node (lf 15235080355) (lf 837768490630152216) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 9150639001836842729524) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7231799293808627335180) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 3391845) (lf 8781532985775163473976) (lf 139275)) (node (lf 26941055082509) (lf 1035951066443415576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 6125012668180596998164) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108525670547) (lf 1008892084880637963) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8486457122796149047324) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 116555749425224) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 8560009908611962896406) (lf 2040055) (lf 2040055))) (node (node (lf 1279038238836817932) (lf 117653516124167) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 981879284283686956) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 1026943867859796064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7453376403172240179226) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3342661) (lf 7305739406784581795878) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1116992771199516696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 1026920777310076982) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 6125039685380314759180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3506539) (lf 8560199085085080240196) (lf 1433739)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1008918473160097856) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943847) (lf 7453205263087864905748) (lf 16040943847) (lf 16040943847))) (node (node (lf 47830836387863) (lf 1116987273641295883) (lf 47830836387863) (lf 47830836387863)) (node (lf 1098981675520925844) (lf 1035913683719208988) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295916691) (lf 1117019159478976584) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 7305739397988488773654) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939732) (lf 963886874261880843) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855786745484361882) (lf 8264979113515059462196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832803997) (lf 134700106809364) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 7453232291282698944544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3440973) (lf 7453277332776530870314) (lf 1187973)) (node (lf 1908903) (lf 136347495432216) (lf 1908903) (lf 1908903)) (node (lf 117661570228418) (lf 8634085132875273601078) (lf 117661570228418) (lf 117661570228418)) (node (lf 62129454243913) (lf 7453232280287582666764) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9150395794262824747036) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 1035945568885194816) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 6789194534027151147028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31338296188949) (lf 102258876825611) (lf 31338296188949) (lf 31338296188949)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1117004865827897420) (lf 117112149942421) (lf 117112149942421)) (node (lf 925793) (lf 936831192174034966) (lf 925793) (lf 925793))) (node (node (lf 10805829783) (lf 1053967664244621323) (lf 10805829783) (lf 10805829783)) (node (lf 12819325111) (lf 1116991671688036404) (lf 12819325111) (lf 12819325111)) (node (lf 15101206689) (lf 1103483075587145776) (lf 15101206689) (lf 15101206689)) (node (lf 3309863) (lf 8781442900588476366880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 8781478938181588418608) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 1035944469373550616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 918836583665827898) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 7674674273965792755724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 102258473893899) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1026906483658850332) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523156041) (lf 1053967664244621376) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 8781532965983954173972) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 119856096297024) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 94565516771372) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650839) (lf 981902374027870294) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 7453232287984164061210) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919820304) (lf 981870486713761816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 9150548929844295155764) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8781541979780278698016) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 909831583300042788) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 954862082686615576) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 9150422830154240180278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 693631310845132812) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 3539301) (lf 8781541992974418231352) (lf 253963)) (node (lf 103915728511147) (lf 1035953265466703896) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 112155286896704) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 7231817312605183361044) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 819749699509993516) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 963856089681149980) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1008921229322190992) (lf 1008926169741606984) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 909809593067274262) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638235) (lf 7516782603) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559979) (lf 1008900882047959084) (lf 105016045559979) (lf 105016045559979)) (node (lf 120960977617050) (lf 1035953266137808996) (lf 120960977617050) (lf 120960977617050)) (node (lf 3408153) (lf 8560199061995336056858) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560118003799113007142) (lf 2483200005)) (node (lf 12282290339) (lf 102262098051096) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7010483400919983849484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 3260783) (lf 1044942872669569092) (lf 1695919)) (node (lf 7449485359) (lf 774704905331245084) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 1117004865827602496) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 792714901499183124) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181766) (lf 954862082686615563) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 8265096220299510841420) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 8560117995003019984918) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 1053958868151468043) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 954862082686713908) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 1103509461987557396) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 6494019613846566944800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3178833) (lf 8781478934883053535274) (lf 221195)) (node (lf 1908921) (lf 125351037042712) (lf 1908921) (lf 1908921)) (node (lf 1035945575865442498) (lf 1053942375879884854) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500738633) (lf 7305676342096147333132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 819740901605031964) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1008926169741606976) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 7674638249566820237332) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 1053944576715079738) (lf 32437539397651) (lf 32437539397651)) (node (lf 135801968320663) (lf 94562832351276) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 8265123246295321624660) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 6493974574551758274586) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 128650377510923) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 8486421107193269551156) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 1103496270263746616) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 7674674284960909033504) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95118293082253) (lf 3440987) (lf 7453367408067613327408) (lf 95118293082253)) (node (lf 129205167038635) (lf 981902372551442456) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1035930175722291258) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 7453367388276404027404) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 116553869885451) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 1116978477548437532) (lf 3557187619) (lf 3557187619)) (node (lf 62127843434569) (lf 126451354222656) (lf 62127843434569) (lf 62127843434569)) (node (lf 1108019663920054450) (lf 7674755343157132083220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043492070650799079562) (lf 125353654517824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279119897) (lf 8265060173910305767468) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101255893) (lf 1035945569556414550) (lf 15101255893) (lf 15101255893)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535))) (node (node (lf 88521290514576) (lf 1053928081825431576) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624713411) (lf 9150566944242804670516) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 7010429357724455305228) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 936836689732173856) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1044946171204288548) (lf 1597573)) (node (lf 55528894275589) (lf 1053941275965161496) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 963870381587300406) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 6789095450437302304780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3457383) (lf 8560226100085774745656) (lf 385055)) (node (lf 103915728511117) (lf 126451354222616) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920055308) (lf 123151745351744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1067481769849749676) (lf 8559982885914686996500) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087519248530) (lf 94562832187403) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447603) (lf 8412724189696705167388) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 1117012562409111624) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8560036930209727168534) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 1008918473160097803) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276715) (lf 9150638997438796218412) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1117018059967430756) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 882793492458536992) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3457353) (lf 7453367402570055188518) (lf 1220741)) (node (lf 15503646887) (lf 116553870213144) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 9150539923744552026166) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 7674566187574735667212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 810733699665920028) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 1026937269984591936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211049) (lf 1044916484390027284) (lf 7584211049) (lf 7584211049))) (node (node (lf 100066162565266) (lf 98963563118603) (lf 100066162565266) (lf 100066162565266)) (node (lf 93696104730989123407855638) (lf 810742498443296812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 963882477960216652) (lf 46734814781461) (lf 46734814781461)) (node (lf 2015470) (lf 7453367393773962166294) (lf 2015470) (lf 2015470))) (node (node (lf 6375612447) (lf 1008926172627337306) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1026919677798383668) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 1103509462390210586) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195173) (lf 7453250305681208459296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1269899) (lf 3375445) (lf 7453376411968333201450) (lf 1269899)) (node (lf 32438613270563) (lf 1008918473160097816) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874309) (lf 954865381221597242) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 8781415867995595816972) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 837755300114546716) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 119854284357696) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7453313349478921994260) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 4832362503) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 1008900880973955116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 1008922872280514644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 18143888220177) (lf 136347495825419) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356162593) (lf 8265096207105371308084) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1103509465208782916) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7305766425083811184672) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112710479093893) (lf 3162463) (lf 7231979461982978293816) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 117655261069336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 8265096210403906191418) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900137643) (lf 8560199054298754662412) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46731190542357) (lf 128649974185995) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 85769423749148) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 136347495825472) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 1044916484390502420) (lf 2007221) (lf 2007221))) (node (node (lf 1286173) (lf 7516717063) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 8265096202707324796972) (lf 12416639157) (lf 12416639157)) (node (lf 15034138836) (lf 8634085152666482901082) (lf 15034138836) (lf 15034138836)) (node (lf 3326223) (lf 7305739400187512029210) (lf 3326223) (lf 3326223))) (node (node (lf 123156108132496) (lf 94562295316504) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 7674512144379207122956) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359031) (lf 828755793682972708) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 891809487940616228) (lf 548869)) (node (lf 2886000675) (lf 94565516541976) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1035926877858742324) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 6272568601973985820684) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7527046280383705464964) (lf 3342687) (lf 7453367412465659838520) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 119854284357656) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 981886980865081402) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690250) (lf 7453160227091591118868) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 83418980732527781374738436) (lf 85771235622940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 9150503880653881835548) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 1117004865827602504) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 6789122477532624715798) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 136348770959424) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1531963) (lf 8634040091381441675308) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 7453367395972985421850) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3178821) (lf 7453277330577507614758) (lf 1597587)) (node (lf 56628540137507) (lf 954863182198259736) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311429) (lf 1053942375476887606) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 7674539165976971395084) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3391851) (lf 7674755366246876266558) (lf 1433745)) (node (lf 8707709976289488486540) (lf 6641602571436743295004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 136347495497792) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143666798638) (lf 7010483405318030360596) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 30238247673875) (lf 1026915279751708683) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 8486529180390187106332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 125351842578504) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 7453277321781414592534) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572181645) (lf 112159515082828) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221082) (lf 9150404814656219037748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305037) (lf 1103475376589717516) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 6789149504627947126816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3342667) (lf 1044926379995152422) (lf 188423)) (node (lf 15637815463) (lf 126450682822680) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768159698950) (lf 981884781841825846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1044912086343516172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 3424627) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 8412526031313100505116) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898083468) (lf 981902372551442496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 1008906378532012043) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 8264961094718503436332) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804051) (lf 1008918474234003532) (lf 14832804051) (lf 14832804051)) (node (lf 991345) (lf 8560181045397803286550) (lf 991345) (lf 991345))) (node (node (lf 6375596055) (lf 123152819290123) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935570974) (lf 918833285130944564) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510223393) (lf 1103483074916057126) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 7453277327278972731424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217674757) (lf 3539285) (lf 7305739412282139934768) (lf 42334217674757)) (node (lf 90068884478223274941366282) (lf 981901273039798296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081294923) (lf 1035930175722225722) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 7231952416195958210572) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 94560952975371) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333661712) (lf 963856087936139292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 123152819290176) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 7453367392674450538516) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 116553870213131) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 1116987273641459756) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134423) (lf 1053958868554301524) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 792718200034066458) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 85766202163224) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477601) (lf 8265105214304626065460) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7453376406470775062560) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 891813885987192868) (lf 286739)) (node (lf 12013887651) (lf 98960341893144) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1116991671688364084) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 7453160222693544607756) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 3424613) (lf 7453376419664914595896) (lf 253969)) (node (lf 1351106279510458404) (lf 1053965465221333016) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 9150611983537613340730) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 6272586620770541846548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136283283) (lf 1053928081825431563) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 954848890426392604) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329751244) (lf 1117009263874179144) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 765694402843934742) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305586188) (lf 123151745351691) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 9150566939844758159404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1035951067114553440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 8560181047596826542106) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 7453313359374526644262) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 102258876825624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 100063074910262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 6272613637970259607564) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3539307) (lf 8781560013969997512772) (lf 1695883)) (node (lf 3288719403) (lf 7895981168451274506268) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 1026932871938015296) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 7674566191972782178324) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 9150620974244193681436) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 128650377510984) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 7453313350578433622038) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939724) (lf 981901273039798283) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 9150422829054728552500) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1103478675661520916) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 7674593220167616217120) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1179780) (lf 3457357) (lf 8560081977201117233194) (lf 1179780)) (node (lf 1515697) (lf 112155286896664) (lf 1515697) (lf 1515697)) (node (lf 126457663250626) (lf 1008906379606097974) (lf 126457663250626) (lf 126457663250626)) (node (lf 66527500755017) (lf 6494019602851450667020) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 819740898383806492) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1053959967663112256) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 7231916391796985692180) (lf 7583965233) (lf 7583965233))) (node (node (lf 10330428900450345598996) (lf 102263910039610) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105015642742935) (lf 8412553061706957799468) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 8634040113371674230868) (lf 14832804037) (lf 14832804037)) (node (lf 925761) (lf 8560226081394077073430) (lf 925761) (lf 925761))) (node (node (lf 12819112095) (lf 125351842578443) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 7822338320538517733428) (lf 12819325103) (lf 12819325103)) (node (lf 123709823778976) (lf 1103489673193881656) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326247) (lf 7231952427191074488352) (lf 3326247) (lf 3326247)))) (node (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 7231979457584931782704) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1053958868151468056) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 954865381221662778) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 8560117989505461846028) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 4295163911) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1035913683047809052) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 125351842578496) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 7453376399873705295892) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 123151745286155) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136281) (lf 1116987273641525292) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 8560036932408750424090) (lf 3293453) (lf 3293453))) (node (node (lf 87046201075363972919787536) (lf 1008892084880637976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 8265123228703135580212) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326257) (lf 7674755349754201849888) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 1044943972181000228) (lf 1138821)) (node (lf 55528894275619) (lf 1008905279020367896) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 100060390490166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 3359079) (lf 7674755362948341383224) (lf 385035)) (node (lf 97318390292621) (lf 125351842578456) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 116553870278720) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 7305604288900155785236) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283269) (lf 94562295316487) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 9150548916650155622428) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123159329751184) (lf 1026940568519524424) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023639) (lf 1044917583901655062) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682651) (lf 9329049672) (lf 121506840682651) (lf 121506840682651)) (node (lf 105016045559963) (lf 9150611975841031946284) (lf 105016045559963) (lf 105016045559963)) (node (lf 120960977551514) (lf 9150621013826612281444) (lf 120960977551514) (lf 120960977551514)) (node (lf 3522841) (lf 8781559990880253329434) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8781478932684030279718) (lf 4630683653)) (node (lf 15503515811) (lf 1116994970222805016) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 9150503894947532996662) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837191354318986) (lf 3285391) (lf 8560226107782356140102) (lf 927837191354318986)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 963886874261880896) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 828743699055018004) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 963869282075574283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508519) (lf 7822230229749414133804) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569875) (lf 954875278705459276) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 7453340372176197894166) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 116555749425163) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 963869282075672628) (lf 12685058205) (lf 12685058205)) (node (lf 52232909938767) (lf 1103483073842315286) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293473) (lf 6789167519026456641568) (lf 3293473) (lf 3293473)))) (node (node (node (lf 352267) (lf 3211601) (lf 7453340383171314171946) (lf 352267)) (node (lf 127555698294950) (lf 7516782616) (lf 127555698294950) (lf 127555698294950)) (node (lf 44535120453701) (lf 9150639002936354357302) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 7453250294686092181516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1026940568519524416) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 8560081965106489327636) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 102262098051083) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 918828887084367916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 981901274516242516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 6789122479731647971354) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1117021358502264843) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 918833287546896436) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 1103509464403476536) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 828750298675085344) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112710479126669) (lf 3473755) (lf 8560181059691454447664) (lf 112710479126669)) (node (lf 102816082649251) (lf 1008923970718318616) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 102262098165818) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245347) (lf 8560181039900245147660) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1220629) (lf 117653515730955) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1008892084880998428) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 1117019159478976576) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 8781559987581718446100) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539944263818) (lf 126450682822667) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023577) (lf 918828889500385324) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711868629) (lf 1117010363386036310) (lf 16711868629) (lf 16711868629)) (node (lf 3244303) (lf 765696605356900378) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821505680) (lf 85769423388696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161584323) (lf 8486511179185817124916) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 7231790286609372577804) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 8560226086891635212320) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3309887) (lf 1044949469739221028) (lf 1204363)) (node (lf 10773132750418740527108) (lf 98963563118616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 981884780365217846) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 7010456379322219577356) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647215) (lf 3228009) (lf 8781587028970692018232) (lf 647215)) (node (lf 130304007577741) (lf 1117019159478976536) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 125351037042752) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 6125039689778361270292) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 918828887084204043) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 8486511165991677591580) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 123152819290184) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 6494019608349008805910) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 1026932871938015243) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 1116987273641852972) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1117019159479058534) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 891800691847495712) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1613957) (lf 3490121) (lf 7674755353052736733222) (lf 1613957)) (node (lf 127005875298467) (lf 117653516058648) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 8560009903114404757516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 7527082315773431414812) (lf 7449468967) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 1035944469373550656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 6789149498030877360148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117658348609682) (lf 1116991672963498036) (lf 117658348609682) (lf 117658348609682)) (node (lf 93696104703966975552176150) (lf 9150395803058917769260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 186922681647172) (lf 9150548943038434689100) (lf 186922681647172) (lf 186922681647172)) (node (lf 16510730430) (lf 7674728322658879438870) (lf 16510730430) (lf 16510730430))) (node (node (lf 2080595991) (lf 119854284357643) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1035926877187342388) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 1103483074513403936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227941) (lf 7674611234566125731872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1400971) (lf 3391829) (lf 7674755355251759988778) (lf 1400971)) (node (lf 58826892337187) (lf 1026932871938015256) (lf 58826892337187) (lf 58826892337187)) (node (lf 12101532530700077023300) (lf 963872580610555962) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13282196226605860044872) (lf 6789194529629104635916) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 9150422815860589019164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 1117012562409111616) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 7674674278363839266836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 4832362507) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 1026915279751872556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1026937270790029396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 136348770959472) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592305) (lf 8412670159695316156468) (lf 4362592305) (lf 4362592305)) (node (lf 15772459235) (lf 1103509465611436106) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7453340377673756033056) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835717) (lf 3211615) (lf 7305766438277950718008) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 1117010363385823256) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 954865383100809274) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 936825694615896076) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29138736029701) (lf 7516389387) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 1116978477548503068) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 954875276826345544) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 6272586621870053474326) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 7516717067) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 954857686519414828) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354475983060) (lf 1008926170815397978) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178773) (lf 7453313352777456877594) (lf 3178773) (lf 3178773))) (node (node (lf 123156108116112) (lf 918828887084204056) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235342531) (lf 8486529193584326639668) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 666609716973174796) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 891806189405683748) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p38844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc3c887e501420054037813705c60fac21d84f10ab2417486a905ea2970acc02b8207232a3c0c707838b04da1f543e988cf11be1efc3e487e72306452a8dac06b000a05728c1c289017a081c0248f150062460c17182210c8a09547a551958672081c02b8049056646d47128289232946d619c820700ae0124159838b2369486e15990231eda3c6c726805703820e2c070828904d21f6444287a102ba06040c18fad2433466c76052178d3612f28c4c057018e1ecc3ea81e904ce05f41429188a2970124159920b2295485601d804ea39b070402483392399484e01d80c7009d20662e681f887971f4c46f8819079546d613691b50fa9484606b8516a41f1e3440d51c584da1e7e8e2879ea3f3035c289481f910a207a8edc2bd009207048fc91daa39f473c3e6520d8dd61d02905d20b1e360ccc817520b86720cc479748479042211a3ccc8dd0f3144368a58261221946f615880bd22960a248de520980a602f4146803100d508b646788df0f7e1f243f38221045a481e32282e2a40b03740a38130a407073405b51a7a34e09b2866c05f2199480601f90d8a3ff0a3405e9148a3fb012411647798ef202828fdc0d909c202da8c6d18d00dd47e68da881a8f0b22dc3c251f78d8e14128fad161106147ce0be81f4a3e3185c4628898a38f471c0f751dd87e247723f6c7ed014147be15b914aa3d703648f551ed9062210e46f8842a3d7017c16180b6890f018424351e98ad604fa8b6c0a122da04ca245c0610915479e16280b6a3cb0f7c16f51e384da003c0ae51e18b8216f28efc8550a091df63be80a0a3bb19b423850e78b86439a3b9c7730141453e8a7822c918b238446286dea37b01ac8de87cca3b70e2c1e251d987ba0b928ebc5c30a111fb63f68230903b22dc40e515d802a02848ae8754a3ab22143ec51d3816a145a415c8cf1055474607191aa9073208441c51cf910a1e828c6d18d01411dd63ba80a0a1cf028428490e70ee54736070813084cb0e2c13251cb8a4216c42c651c980ae0992406c8e11019471e3c687b2a38b22dc3eb51c390b620843b851c184ce01ac8dfc7d9237b22143b7475f8ebe216a3b1c76310c946ee3bd80a0a3732384179880d0721217e470885ea36f0bcc18a510b85e60e423e8c7d122160b7a8cad195229546d646787c9229546ce1798312917f032445f51b189c602da8d7c311043d46b60639188a35707541a3813ca353033c0fa519f85e6467a8d3c0a122ba1f4a8d2c8dd0fa1468e46787c8a343011c050916d026d467e18988d90721202e471880aa33b1f4c8ba82e2a33700f4877476991be1da28a0d14105c546662fc91558dbe4554445519780ae01241039183232b099c3e3919391be1f4a3f6c7ed0f9146460249182a1e31734878518f814201b48c6c77311ba1d9a8c5c0bd051a0b8a8c4c05b0076020a8c3c03b007a06c23afc0a10ebe1df23bbc777014120ce4678832a30b1f344428836a307081c1165181833e07d28bfc3f10ab6111a8bec0d722f717340fe517980d60b7c8bbc76922eb237c3f3517380c245c626f80b68f1b233c3c6516f81820f8c8a4516d8f1a1fb646787768ebb1d743f648bf80b6067c45f478991ba1e228b5c8b70f3d443688682dea2d306fc098516785a20d728b2c3e305bd458e46e87c4a2c3237c3cd482f91ba20ba8afc0a10f36457646f8774a2a702848a9877a82ef01740bb515b81c604f23c7c78f116e1f2a8acc7b10f03237c3c05157807643ea8aac8e31185453602f914ca2a708ac8a8c75d0f99229e47088a6a29f1f34050875d0ef54536166827e82f701740bd514b840e08aa0bdc0eb02f5452616f914181421f9446e8772917f010404147618ec222fa401c05d02f51d963b2880291b3450440547638ec623628a3c077098d45160ab81888fe723843f951438dfa450a2aec707087215728a1c2f9064d1ff647187fca283238c3f8513f8a3e150289ec12f0679231e46386dea2771e9c430c8d510c121ce43988e30f4944e6386873ea26f04bc0a7513590f22224409513390ba44c64718872a25f055c1c9512d90ba21a64718868a2570e9c1d4830704f944a618a87f90ec621942a05127a2421bd2892c31522471e9c3fac8d50fe9448601280270bdd447e2d7807703e606ba88ec211059e09f288dc70b025e157a88cc2cd04f5445e165827c8a331a4c2d0847b0979143e28780a90a31445628e853ea2270064013842ca1c70fec871511180c213941fd848aa21f0b8c886c7c5221723743f2510987620eaa40bc8dd102d441e05480b303ed441641a9103916e1e3a30ec44f0c3a189437a5101875e0bec19250ff815e00aa87ec4e5089943ee06b804ea1f3033c0e681f4a1ef03a429c50f58b4e130a879c4cb0a0d43c606781cd03ed43be067804e90fb237443e50ed81c6046a0ffc5a7098d07e60ff80a503f143ae5b383b118d543a606a82eca1cf237442a50e58e1a1c5433450e380c2139424150e18dfa182286bc06107ea435a86fc3f3089d43762708516a1b7138422750d981a6013a86bc49f09be120a86ac4e10899434e2d783b90e7143462d78738a19f19ec866c2cf04fd432e105827a911b238444650c98b4e1ce2863c46b0b1d431631990bca18703cc0ba50c18a5614b401550bf85ee0efc1c750bd84160b2c120458b8a42162a85dc43908bd) (ReplayFast.packedGroup 6 0x48ee34a82a6a47300c410291bf80d646fc1335237850a48d60be91aca467015c14382050fa11f9e9098e4d0fce3fea918c2e30e9e0b7a3f3c0bd05120abc02b820504ce1f448c987e70e9e0b8a917c1a103461ce2916c3f907ee1bd2915c1c30ee548a68d5814301da0eac913c3d705aa489638b873ca40b1ff43f85073855e0a1c01a835f840a0c44133821f04d31efc3ea40a181420cbc134835f20e545e60c19178a3ff060480091e58562238605e8031051a23821afc0a104d20d7c9098e5720ae47fc80080bd22c61f94158828d23c947fe158832f2309477628f840d0a7d476680080bd056200c4101828d04561f1c3b4806b23af05f487c435f84d2081c158921301420cbc1af8e25051246f613391978faa46368d191ee86bf081c158835f04da099c1c582891ce54616912822aa2ff15ac22947c98f9208aa8bcc0df119541ce8398f7b209a0ae41c5820722eb09b41afc7d5234608aa1abc3570dda0d7a8a7c231221b461422143cb903a0f22134c0a1065e3db481c9023204e0e2c15c81c12426393414483cb04d1238e024910c8fa30abc3e848e180a645e246fc0532379237602991fe91ab014c8c648cf8092453a3f6c0490fd9233601e804e91970ae48ba426580ae0992463c4cf23ad230615991d8917701648ee48b989aa45fa45bc1b9240922c615b919682bb01540ae422b809208aa037c05300dd01ce029807284d7015c135426780ae099a0afc05502bd058602a81608887012c221406b80a601aa237c05908dd11060258440888f012c223444580961112117c049045d08ce0248232846301241184137808e04da099c047026504d602381348263011c098446d80b211b2036c05300d901c6029807084db015c136447180b211c2134c05704d1227e46a88c69137235444d486d91aa21b2400c8d51001223e46a888e909723844254757919e1d5a444c8cf113d201646788048f7f233c3df4783919e1e0a3b9c8dd0ee51d4e46e875290832374458482591ba210240ac82510291fee41287fa8fc720943f147ad904a1eb23cbc8250f2d21e6444887890e32224438486591122192428c88910a120fe444883e8f5722243d548ab918222aa44ec8c11139213e460884e907b230441e4891918222423adc8e30eb5229647188a4912f238c44b4821904222ea451c8211145221e410888690b7208442d482d904220b2442c8851171228644288a09013221440447c3910a1f0a441c8b71105201e45b88068f6b22dc3da475591be1d52414c8df10511ef646f87bc8dbf233436f48c991961b7a461c8c90dbd1d6e46186de802b1d6c00a47598eb200523abc75700291d563aa80148ea71d4c00a52218716070415c83c4a3df01248f7516981c2011c8b451c1836e48828d4c1cf2351447602f911ca22f017c88b511980be446286ec0d321b9120e03084828117016c045408780b6021a301c6f90c050ca637e832886571bf4195448580c21212244c06109110a0e02f828284f7017c13d427d80be09f213fc05f04fd432e02f90ca8503017c14050cf80be433a042c05b0109020e02d80828113016c04446018df21802304c6f90c11181637c86048c0f1be430345578df6155a193c6fd064d0cb637e832c864b1bf4192472b8dee1caa861c05d218505d602e817482e701740b9417980ba05e2880c6fd220143f61fd90fc8f8b00fc87747a1833e1e820d5c2d52361028605081ab207241cc7c290570562015410391c10f891f463e88266a383415c1038f8500aa41cc15892231dc610ec73980bd051200bc0c191c0a44b080c8005223839a456a910c05501be05fc0ae51e38bd600aa8e2c6930e711f7e3fb87d991821f7a3cdc79b03d11f362ef868c8f4303240fa41ab814206ac7bd9027209a01540e0838b057a081c13687d9110a1e849098e630f9a452c7e380bb0302478c1459008a297073409e47cd80aa036c071815d03063b4a0d5c0a10566452c8e28f7300aa1f347de80c107ba484c72b81812442488a0d4c1ab0e6e06a2910c02d2441488e91180e3027a029402752239cae3b2c0178fbd1ee606040608055244345e414690008fa71a6c15147c98f92233c40d83c8845b01243ea822d0fa547161598057040e1f3490991c51c4a3d7c14482670fa6237c3f39194a43f0cc4735521d81b6038c8ba921ba43606040bf8dfaa43738ec0c18eaca38b081c8c182b300ae0e2c13687d311be1f9c3ea88cf0f7e465471d80bd23c6060c8e2803d1d59478e02b838b04da1f64442876f22ea00140355195856646528e2c17d1c76060c75680e302320c347d08031043d46d67e9817f1db9465606083dd05bd460e14482871c8945d602b81c1071647140ae514b8566408c7b6805703820e2c3e68fad0182484c7268289030209a43ec88850ede1e848da479b80ae1ed43d888b711be1f5c3cd91e29e4f45d43e947cd839a04f43bdc01921dd0286050903920e63e1482b82b100aa081c3bd87c59fbe03049098e730512060413387d9110a1dbc035803120291dee21d8e73202a0ac402a82070512099c3ec88850ede02f4018806b0306466c771443b807643ba050c0a11ef6409c8268f2700aa07041c582bd040e0ce41e5826c81430acc909921b22963dcc7918e5700aa07040708339200202f40248203051a00c411587cd0f8a221446e877b0eb6)) (q (ReplayFast.packedGroup 6 0x48e480a82b72472093c7d0879b2021482e03182b7040e05f40c0921b1fbe00f41c5826d0faa1e343df91cd1e12487408c8fa1061a00c4145821e9cf33cdc15b9239202a0adc103838b119609b406d87d52346482c73c914a9e6f05f4911824f2102491487c8f36a4470adc103838b04da1f548d190f92417093c905521f81be093c84087830142405290cc2b7040e0e2c465826d01be1f5476e91a3066247ba84cc07104d60adc10392151ce60e2c13687d52346093c90f91ee84d3081c15b82670faa468c127825323de0cc48089099210e17d401c8268a417482c8f751db816207d28ecc33123b546962e985faa2ff161c0b05079839e07d23cdc2b907160f6c3cd426b80e2408c731902f04d645fc7d68e4d01763db40c080d11ff648e483c88cd1d8145fe8348070a0f3081406f8035062202843bf87870f321f0c8e0825b043d41a601d904d81a2013a134c20504ce09a41105041a4d640f608d812301ce0c9278dc5e50d191e6e0db879a94470fb4220426b9cc640bc03890231eda288c826826b1c991f9e01787e684d7073c16380d103ea07f47fd817d0b820814018828b04d6024405f8267207e1f5490087bf207a094c11085f5208509ae1458031040a48e4035809d013e1dac3b3878d0f7e469443e821f04d60c441c38ec107ae0cbc8b490411e3616f40718559027d41360e782c7209a3db282ed02706bd413606881f51ff605f40cf82051d82037c188803501421e1c3e1821f204f0a141764a23a0463db481c8a231c9a3fec10291792431288e8118f6d20720e2c731902f00e23fec8138ec1117e067c14e90f907520d5c9058a22a04f081415c80df006a232c91b835e9cc7093c038443b89c245fa0d5c1d5035501c6038843b1f8e413481380b9017648547315027a04e3dec7e382b72426398c0c09268a01315ac769c13f004e113273cc32f23dd13be0f5806d0ed21ec221dc071209a409c15b8e7920d213bc21d8e63017e41e490090750066466c76990090fcf0a2c1af44ef80e241348138f7b019e0adc21d8e63009e00f47699009030648e2050c03506220412038ce7901421f9c038905d09dd41869168430a0bb41447b98055056201248ec8fbd018206dc0a6814b1d963c8c07181d5027e04f42b5832f20c2417426c91bb230b45448c251d98876395c82892231e464764067832f2507452c925c019009d488e0a491ffa3363b2a277c7e71cf201c4277905124463dcc7de83e323fd488e9098e56a3af0cd48b444ef80e213bc05c80bd242a395a8ead1fd0026110a278c35306961bd2205c40b044513be73c807120a23dcc21d8e5721de00b401e8ecb2002037c0c1828d062201ac08282a58f061daa038c7e7056239e402b820724960a2405e82670faa468c27780711efe1f441b591ee80e31f9c10382b124960a2413391d50ede02f402b80491cf20a940db8181250a46ec038803309e20f8c3e844f1a10e480484b84f1233913be3f382070562492c14482670faa468c05e80571cf213bc7bf87d123de0f8c19783351ebe3c0c9118e99005e475c8df44ef8fce081c158924b0512099c8ea876f0fae1ed405e8057009239e415281b7030207ac8dd81e900e2170426483e3091a13bc84b80d30a213e4e0de8f92a4971f9c73c82a5242639ac10380c107c6492a903d245202139e605092131cf2409c82692071cc6409c15b8f7b1f8e060405d9269a01248e61459238a40f073c82682b71cc6033c8d481fd201205f41459239017e173483c4e79a4261f9c9418e7901823dcc10382b11c4a0a241338f69006208b412a8f94a03b0bcc1c74e79818239e472b8181203a00c48005183892a01b280ec2b104aa418c8008203051a01ac3b5876f0f7e468c3ae8221240e47f273ec75103d139e6943802d21b2081c06082b12306467412a8e79030248e493486cd203939e673c8e45050e46743668e7ca50f081c06082b1250a391410382b1050e099c1168e7ca50b03040c091bf851246fa941c7e7242602841528e571f7a02f415891a9200205f4101828d006201ac3b5876f0f7e468c3ae822123fa0b8c322825520c51f9e3f39022a50304cc8818758896b03340d384b5010949fe1f9842ca4fb00a4217527b8dee1ce2887c2b10c1e1b0488791fca4f3156c09b51df8ee6477a93bc8150dbd49ce8dd915123aa49ca931d26307ad49d61039163234a49ce115826d24e30cbc91f526f8e1a1cf2936d23f04d91e7e0ae879f04d949ae2d587389fe3070c7f8524d89d2437a839c6fd0dee0e1273ac75b0fe10a963f3820700ae484c73a8e3b051202f41524e75a49a031405e8e79240239d49358e6b1c8a41cc8cd8dfaa4d7081c15791831c8a099c01c87d50f7e08842fa8e7d84aa39f2934ce7924724062933c4cd1fcd49960e7917aa4c70b5439e508fa13218448475229868e48a2930c3ed0885374e25b80869b73374c9228db89ba7374c39c525fa12e49147a4525d89c6489292dc03b24b302e4027525783aa456a92ac373143d494e73592451c1d494616a924f89d202da926c20723064674103874f2497015c91987d105123912152c7d10e9e4672150c2a50e6a0a82924cfd3248a3c228cec2af233a099a923c1a101053d0e86d8f429b7336e439c5245866a490e8f7878f22d1490643888c8a47f0e1c1eb47658eca1b7a91ec3f30861) (q (ReplayFast.packedGroup 6 0x1ac3b5824f0f7e46bc81740a181420d4c046808f012209ac038815d1f7a0a7c061905f0176395c4588dcb017200ec0fd429f9f7a3dcc0248ecb01be05fc8008203006a093c82892690efe1e648b187532382057c2928203045647f42ec82f706620cdc10fd277071d05768cd826b06a6028410f8e571ee6023c04880711d96060c14f82c7039e093c828900101be080c934877f0f32458c0ae927104550a7e0508f73043e395c1a980bf20be024405c826b053e09a61348f22853f415c19c91cd230a1e4210fc0a11b960d4c05c80710076093c10f88b1117e067c14f90410109087e038826b06a6028412790511ee6024476587c3058e400410180350622087c0be81a124d21dfc3c4916323ae08ac791832f1cf1087e10190f9235a3c8c142821f23ad1f0e127905120ae0cc476587c302fa400410192690456458c3bf47c3849e414487c91ad1e46400414291cd040600d4188821f843e1f0c3c84dbb8b9a143a6dcc8830b791e1e916842c84d307348bd40a186a602441358071014209a471280bf01763e447af824f1efe1e1c74c84b5807a43ea134c2691f0a36ec05c803b1c8a22c46dc8f5f01863e440fdc4b503f539161348f851ed23a6401a809101720b1c127905d1efd09a692d8e25017e3e449008f69051609a20fdc1fb0e711e1e3f38f6881430d4c13580710f0e232c0504dd3823e16b40d74db9839e4602458c29d034a46b20fdc29f1ba5028605082c70122093c0fd921b1bb222c40ea8a1d017639ac7718e44943b38ec7e987e71f4122c692980bb249107ee12782c70172073c0fd90f90faf07f42d4879f83620ee487441fb839e024405c925323e61e7c7978e870fce3c52050c0b9012207ec127805b058e081c6dc81d50142030c50e8ef7035647ec8cb828504ce22c43ea87d7234645ac8f7832f07ae0e1c8e08eee9def36e40ea82c70122425c77a90191dc73b8c9344a1d83aa016c16380b9246a05fc50e8285035647ec4588eef9dee185477740a1858e3ab47e980df1f4200d41af8285246a0284771d2750efd36e6103808d012202e402492490186497c9038db904a63b8c7978e871e9649a406f80350efe458c3a9919107d6182c3088f429dc70b1c10380e1248a3b7401a8ee30faa409a771c2070092468c3ab919107d6182c86d908e9b734924831817f1fe128760bf80c31de907ee0fd817d0f3e06840e782c7049e081c93a877f143a482c73c4a1da40e3a1c9348f2e83f7073c127803b21f207ec8d680850b4e0a7c14e8db88f0f0d4c3c388cb807a49623c3c26b040e0d4c0468091017201c43c38a1d1e6e093c4658ee31fbe420406f80c3214e405401d8207009200d41af80a1050a1dfc04391630ea612cc8c883eb2142182c86d83ed2149232e103838b119609b406f87d71d5a3b7440e83db0662488279bcdd901be232c73980bb1fbd376675680bb1bf52876135807106a602e404887871cc628743cdc79b1dc639cc84087e720291e6e103838b22ea1e6a50ec207007648646ec8ee32102487c3ea8267050a46b404381a3034240541968311238a28723c3c24f1e6e081c3c3838b04da1f548d191ef066246d28bac33122e9418e784817f1d0d1e1e771817f1fbd1e1616390e886a70d4c13580711ee6093c8348e5720a20344129900120c649cc018820300aa012406f8311030649a43bf87870f0a1d4c3e1876d07d6088c03685f10bea123482c9289807e10ba943c4e9089d4a1617c8324a4e72334765526981be028291bc4cf0ee5488e2b590d4a37b032c1765197858e0bb28c4c1431f271c5c3a0479b8f3639aa73dc2c905d91eee349868c8f3745e476e435384d601c43cd8e7b23123c0c3dd80d1049e0b1c15b83531f263d7a1a9cf691efe075487c817d2472389402d819f034202dc74c832d1cf20c4450e83530f831acc39e47bb81a2093c7bf81d5058e0adc10387c124ea13243dd80b7002e007c02d8e251ed21f9c145803124723a6410f817d061a04628c4c0d1056e081c8c482c7237946268f783352037093c7bf4e7b81a20adc73d901b232e488c91c91891f41488e0ea8063058e0adc103817d0302486c01e80e302323e841868031051649d43dd821ea32f406c15b824f232e48e4903521d8bbe1802903d2071e29465e0c09248a0370adc0e7919721f205f491c82c7213202dc26487c10386406a8cbc1cf056e47cc91c879f1e293fc69228edc9cf7465c73d8ff11c7646260db81d5058e462400f81d5058e0adc103813d24170cbc8f791bd8f8e464c8134ff1a37a06dc7f851bd83aa0b1c02d9188a32f48541279252a04f409c1335189816e13243e04e7b858e073c90a9099016e13243e081c31cf5426600b804e9cf3073c1eb914b01da0eaa3e0c2b7040e015c02492728f3f073c16382b7040e06fc070879f070e0f5c19792428f3701c4068826b056e01c43cd8f851cf23d7c8c48e25232e3c0c84c820702fa061474c803d01c6093c08c8f7f1ed20c341ed833100620a2c10f8379100e1f028cbc339231238947b482b7040e0a2c8de51899cf23d7c0dd82b7040e093c7bf83db066246348c44e79856e39e40be92151c4a426691c8f689cf339e4712909921f23c0a84cc2b7040e0ce48f78f690f8e0a2c8c982669cf30adc10391ad049e0a147bf82670662465a3cdc26b00e2426473c920b056e) (ReplayFast.packedGroup 6 0x16740fb52df8baa17e270dc2611c353a3e030805d0b2d386e02f8e8f1c3606040c18ea09c373a3c02d805f1bde05fc7174e1580b6017c02e815700d2385470d82871c314b76235866ea5b717541308670a5a3018402e859f25a144f6385913ca5b31c2c09780fd0abe44b68968540a5af1754130846b0ce94b5628f92d3820244a27b3c3151ecb1fec4334dd380b6007c00b805d1ba606a270ac05b00be017470a8f6505123d9a968c5290b314b3e30d86f4a59b0ed415452cb91562042964c8910bed3a3e02d805f00ba38647a981851d1d4b1e1308f52a587018402e8e358a5e166a70fce1f25863a9c0c18e349eb320343ff4e1f9c3e3d62962c81507213a4e28b84c29c4f06140bf8e2692b31d1c4ac4e1f9d26061470f52c382fe06046fa52c18086021a95fc20f04221bd295ec6f504220eaa95dd1a7077202128f6c4d307e2111c8f68470a573135c1f88615088d4ade070916ca56b121424585a123694ace02c84d50ee54ac615e81c90eed4abe0658297010d4ab606a92ab839e02da954c5a709521ce2953c4e908a54a96737802f1dc14a8e32a86511a554a6e325864f0c8e349a949c52f20b949de0e79277070a4a4c94d81f4a54317542fd529b876e4a6a94fd271016e01741d5529d8922123c6fb529ba3360caa94cd29919f61d1c67c52998e964a5e3a78da0a52b1d3c6c552938dda0bec93a5277839e49da948c74f184d4a3e347869309054a36274873c8683035c0648dfc86770cec36b834087ff0ffc39e8629089d472614391c8a517162423652778af207f293ac1cf24c549ce8b5876d00d948d60189234a4e3017c16680b6a4d3444487192658d261a2292fc0dd01c2379a92dc0f1100545b6023916ca4b3179c929c71d0de9492615782df1e4e4722133c2af040a0a1c133524589b61834221523589220a34037921fa2ee0b8a90dc6c705c948660e880eb028946be27291aea4170be41db8326a40f074c1d082cd07ad47fe1d09118a3e716bc04081b2a3c7174c2fc51cd8a3a15028ccc5d3233146d62978594824703940b9411d8246006408e4515819a14528d7c3fb089d10ce2fb888f115110ae215801d0865469e0668086a33b010c25583f50859465e3748602a30b1fec18951818de2181a8bdc2fb075545e642f888d0bee1b6429f51758a52155a8b1c71f0ae5455e38f835aa2a7218429f50f98dde180a878c2f90651429e2118606a14b23648db50a184ea4422847c861101d42062ef8686a0d3168423d8592a0c7168c82ec16b0b2941662f1802aa0af015402c8ecb0a3e21d4820c8610a8140fe4148856a073044c2ab50278bc6178401550238a52164a80dc6eb0b2540661d88738a02b07cc0f880b6a0230454195500185b60a427fdc7d910213fc616a86ba9fbf040c0c649d38fc60a4a4bbc9d30e9e25da7d0c3931f0f202c3d24f4384ea1a2279bc27507493c8e17983929e0701640298f029e2b016402b8eee9e0713f424c4ef780aa014c0f2818a9ddf175433a4ee389ce1aea765c51f0b1d3b0642787a89d731c5c3a24e99809220dc41991510eee002c8fe4e8780b6032405b4e798e6a1cdc25e4e638b421662722c3f3089938ee02180849bb3121c24583f503fd372e3b488309803011c2ad88b9220a04da45bc02f008e02ec46588b7143b1e243b348cb830a01aa458c2b307ba0f123f3c5e50d0d1f5e15983dd2376207c1e247cd8b5206ca3e1c03b01091dfe27186ba8eaf03ac8a545258a5e164a25ac1d101d605ca205c69b09890d7e0e8813c86a714bc2ce859284d303940e5819102e5057605f8033092a01ba0a4c6910f9904260b9817701e6164a050c287040a4672038c0710142057481180d102123ef41279051029a49ca084c14920be042405f90691cad052612784b520a20344765814904d10426800820300923dcc82f824f20a204248ff431180aa012415e81c122a50426800805501be00d418887c520b241a472b8183092a01b43b587830f7e1d5c2058108866f07340fe415d866e0d4c0ae80a100e20d7c465835286bf0adc12780b9009e00ec6ec85250176287219bd19b1cc60d4c05c815d056e01c419b8e991efe3da401a83110f8a0d7c3f38f87050a38948d681a3034200ec196825321f61dfc043479f8bda478a317c6290c5e1bd22e5c521248215821a9c3530b951e662d687388b9701c4068815d014223342e58f5f1d32053480d45cb81a20adc12792152436149491c8eb91f42053480845259bf639ac0a68e3a86a7057405080710f3212d415b83531d323da4292817d2472455c7124525849e3dfc0a490f11e050d4e06a8525049e0d4c16381cf03fa172c90a879e8f371c6439e4353a2ae0d4a292c0d5049e14923ccd19b00e2057412780d5056e0cdc74c8f7f1ed20c4401a835f0fce1f141428e251f0e00ec8d681a30342021c129832d0eff12f43cc8f94866f01c40ae824f01aa1dfc19b8353058e073c3eb4337866e01c23ccc6930d2e17d4600477f81aa149619b907906a70adc3cd433781aa48520fdc3ff07fa1bd20aec07101a205740fd8fad0176485472641fb80e20cdc0fd8ec0866f05740388ffb040a03447b690691c9a02fc8bc903f24ca40e20aec07101a223340ae429f876e0c92135c05705720e2c8d341fb81a223320aec0711ff63b0401a8f6d040a41a4726828b0306)))) (q (q (ReplayFast.packedGroup 6 0x262602a80590a3614a42c789ba924f05ac9ee491d80b2015c4c4891f00b2014c4568851093213ec3a38927123a266402c8053115a214424c84fb09363c0c4c5c98f0af62644209898a923b1a6448e492780b2014c02b89270ce622bc45687e310a24fc4148492780a6015c49386c50521249e02c80530fc221443618498923f247c34b89a50e9e258a48fc91f00a6015c4cf869b0d26249c4e789cd13360a4416d89729337016402b87db114a262633993110d3e4cbc4bb491f80a6015c48f8989134a1a4c4ea892b1e2a086c4e988ae93131a6c4d2491f923e26744cd869b1311267648f805300ae086c14987db114a3c544c486931325266e48f891c925b1d1c496492986020d6248fd3f512521a54349891e92534fd432987470e9a24a434d89a1133a26a478a88a9111e4ca42bd899a925324a449689251e2a22a444793290af624829fac65300a6015c10d82930fba1f6c44788a50bfa3c5420887470e9a4fd434989d7136a15ec4e253f5933626742bd89a8a7e719949bf53f18d9e126249ec93d0e9e24c29f7c3a7075a0ec488e52478192491a9f6c6f10c794fae2ef86910c054fa617d83af074d4f9627382cf0d061aea9a0c207268144b628e912d27c928361bb837314194f9e20992a0a7cb14742b053e38ca6193432b8d96a7c34f845d8837514714f861b9837714214a6e32286530ca234b2691cd292536348a9efc203057a08aa3e1c0c70f8543b601e90ec95672aac559841315592e465c8841316f94f762948594a7b71bd491693d98bd200aa9ebc3ef091e11b29eac621250d4f4e34192b4a22f082c88b53d1807211742fa8416a79f1e6c1eb53cd81d646aa970c6930bd611e43434197832e4b840ba53cb84ea0a8a9e4c2030456088c3de87c6a78f010c04153c5807e013a9abc61526ad4f0e2d781b2a75706149d553c18ed61efc11053bf8df61bdc2c253bd8b56155a9ddc6e50dc215ca9dcc19301094ede28f853e89df00bc27753b58f8e08aa9d9c5c90e71393602980591c994ec615a87728ec7147c3b153af838e4eb62ad8132a7570a3403553a9830a02ec03653a7820e1e0c3ce44ef830a13ba152c02f01760a929d2c6ef0aad4e8e30882b101823a64223800d00264d8a9d0c5850b064e7e2d585270aad4e76146806e8ebf1d7c283539b840608aa9ccc261217d4e5e43387fb06354e563698724a7271bcc37685728ec71d8c29f5391840e233a8c8c2b723214e3e356873ea1a31be434b90d0a71b1c943ad88d0a7171774301463f8dfa434231dc63f0dd218ea152c18505493d769c58f5d030638e29c5c18502fe388a9c4c69b0102131a9c3c20326c54e161f8846ca56f06fc95b5383843617f2152c06d054a041a9c0c5d324814dde1c09376a6eb0ecc9ba412b8ba617da093c12b024e45729bfc70d0e554df634c8738a6f721949bcc1010a8946168c291e2826f08cc3c78136a6ef1c4c39551f3877247ca9bac5a302d606b29b9c7f3062943461db90d0a6e3168c39c536f82024da49b6cf65236d4dae2ee863ca4831c1c920855ca6d304048e65367840620c441b87bd22a22284111822f06d219729b2c6830d0a18da458c1bb11614d8e15888cea6c31bbc3798212a6bf0a0c13e830126bb0ec41d3535b83a247a29acc20326af0afc8fe49e393f2279c1b989e2a6ab02cc05481fca6a712ac9a8c3f509054d3e38c873ea69b0f64172534b876643429a4c58902c14d1e0df80e1026d4d1602381c723754d0e20186f4a6830adc119533f838a04da99ec4290c0d4cee1dc81af0f9a4ce60728802a66f33d43568cf8a66b139c33f840309092c2e80a93248daf22ac43b46d38e021c0c38286d70da61d243a3874b161622bc40a8ce719a24cd47c983bd19ba30a42ce91b5079a05441c88c68a66b3e4c91282d5077a33d44c08c290d6e1ab41ea83cd016e33e4634838f072209840a8815716ca2bcc1dc80750b5240540d74b0b99ce33445858f93244a0b5434f8cf5130230a435b86ad07aa0f3405b8cf918d219bc338846b08ca09846598b650b4e143403c869b09852c2e912869f19ea3374356835319f2119433745f38fe21fec3ad88db0be61c92563cac7266a27c40808b0aa66b03ec0818a6a958f286456380fd17bd4cce09f801f016d4cc62c6887390e6062a986c06926194cbe38a873ca65b149c995c71f0de90c5e208854510c6219c44887fb0bf61b6c18b532988224c9e2ea85f68dab1b5436b9128a64b16a42e753238a5e164c8d78572a643103c32a85f6a63f073c938531d882245e298dc7350e6606bc0d68041010d4c6623d84c4a62f19242e985f7262b125c428889288671754219866ea6270bfc087832aa6231a842eb866ea61f0ee434d8081054d4c360c7913b0a854c2e021808a9e37018402f8f1aa61317542fc9185a30a2252983c46b210d4c1602d805f0d320aa24acc95912b53bfe130812f1dfd4c0e07e91cca6031794356868ea5ff0ef439f4e1180c201742d185969c1b4bfc708848f1c194bfe24884931e7d4bf6387872aa5f70fc48ae52ef80c2017c0a4805b0046005c34992eea5f31a7c3a152f791924bd6432853ea5e7219446452f18b5e130a748cea51d2206046f94e8f8b3a3a3a977c43109894bb62fc92eb91221fda974c2f101f60c52973c2f106294b9644291baa5c7119c234915ca5c3) (q (ReplayFast.packedGroup 6 0x137c242541d879a506e38c8740a833104c88a541787f61394242498993121d02a0ac10320ad504e38b86f4951707940ef8a8aa82313fc7ea540f8916137c263499d80c200ac08c899c9ff73fec57649f583ca27d2a06c6510ca634c281cc5ab084a40e2a05c8a9111e4c9aa04c0e50231501e89a8392a80b50143a7874b0ea2364aa02d4050e921d1c673540599fa1d3467454038bae4a3a5fecbfd28031d243a58bba97fb2ff43a88bc4981b30343a58bc0a7ff009c00e811ea7fb22ac77753fb9eca14fa9fcc74b19f14fde298802aa7eb100c24553f1879a4d3a9f7c8d920394f5e2a193d390ca224a9cec4e7059e4e729e5c7150c814eae1678742a7530844301539d850600a4245538986b64d6e0e880eb02e94d3646987f310be0c5436e8540a69314cc0718572a677199c3045041a08222a288ec70922394cb612782aaa63343dc37a531780560c24982c5330de944ce28f8ecb226614fa977c5330272458a96cc1030202279a8efc0c523bd4aee05881fca5633c8c46c91b29acf359c3a78cc0a55b2ed4951c74f17c54a4e21c8616a51f227c454867498bf320c3a78c5ea4d3104488a51bfa37e486e3a7875117f546fe5dd91838e9a2f0a6c8d1830ea21d3c6c8518399ca1d3467c421f85e61c1c2e9821ea2cb0d949735153884e181a896cb33020635aa88ec89f1151302e5e0874f1815432e0e580b6a103040408189eea0bf203485f505d86d2309a7fdc1e114893e869cb85449f2f194c9944f9184160b2c1414ea79d460f647534f158ea22f0a781c0a7014a0a0c01281729def1c343a04ec185d60aaa73fd153115139ce1798fa10319397632291849cb316a499d43ff8ad20ffa729c0bd237d09ae0e0826a91bf012446f47d180ae1f42727c7032259393627393d29c9303049d544ef817613ba715c2b32699388e20793169803031490d49d780924ac24eac0c122c9274e0e38c0093a31bc49f741978396065a4e6c6952795272e018939c938b070c9a449c38b424c624dfc6fb265926de32392a2936b02fc8c149b1858e4ab24d4c51d25b1232e01788ca84cb0ae413248c78186231a460c0c1118122ee26988ba9173012c45c49938b46264a493c59f124d269626593d6934300bc9d449958b5e4e224abc5a725dd247e0e6813e923b03ac9ad47e18c8a478a3eec0cd25751f6e2d1929286bf03ac1af47a98d224202347c3b52609126e340911c89330b2c86540898112126434889cf127a247c029805900ae1a54495821b05261a3c3f04089893224f448f848d00aa0164029805713aa02243d48e571c4a1f6c88b869d1c9a126c408890f12ae0e8473987410e321c5c4a492190672383a3d4c089127a12644ea891f091a1ccc0298057123a1a7424d87a91022243c4ab89a112221f744c89111090e122472a84df07ea396472984571329268602a80530316063408181d701ee26dc4cf84df0b9e271c2e285c71cfd267e24384850a5226761fa85568fbb01540299117133602d427384e504fa09fc0148211091205ac2ca8e171c56388c37587dc9337121c24280290802417414048fd8e661cf43a186eb07421652044c93d09321ccc47e8089019a03242e789c70ea225fa044c9d50fb6247c246873300aa01649608089010e010434e849b102221dc4878957132626fc2c78ecb0a36155c4db49998b8a07aa4c9c16b0b2d23f649e849913aa247c246805500ae26640548487090a00743ed88fd1326022a4ccc9d5123e123402a8057123a0224043801b003a122424280b504fa264e4c8869d12ae126c17988110725264639a8733131f05ac4c5c5950de60eaa48ec9d50fb71f6c48f490f80aa015c79148fd814e02a413e80290909214e16780b68fbb18543208976893701640298057109e22ac24d8675080e17442eb86050cc625da3edc05900a61a644e78f15115a1a3e428849b081e265224cc93d09321a3c48e805500ae1d3c4bc894d0d2a1a4417987dd1ff60e4a24cc91f00b2014c3ed849909f61d3c4af47db8fb61a4434a88530fc61d3c3eec05300ae246449689728fb7247448f890f12f21f743ed8f031d823bda3eec91d123e1f7447e89b48d1f247439a87330d1e05ac2ca85970de60eac33e898a8d1f247448f848d0e9a1f6c347891d13171d3c4bc468f8e66015402c805300ae1a3c27585cf131619e433d8e5703263dca4c5c7330d1e13ac2e781f30d2a1cd402980570e7a1d0c37686e9079e0bb44c583ab131e39743638e4e9317015402c83a10cfa3e5c3638f7a8d1f1a5402a805900a6262c39e932f0e861bb4374871912ee0f3c34783a10cfa42f47128f6d1f223e5c30a80cd1f1a4c6c270931e8d1f25dc39a805300ae1a3c1d59269131e396472e8e5509be18549478e49005209024c7c68f0d2a1ccc0c985cf09be469c00e928e9317014402a805900a6015c33c867b0d6a1acc82f8e571ee603340b180b693131bb41d2492d84360a4a47ec99300b2014c27d840d093221344308545020223f23eec91d123e0164029857b0fba1a444c486951316263c27d840f09322134447892c931f1d1c4cc498b8ca619444cc492d8bfa086c49649898e8e27423eec74713ad1f6e48f873300b2014c02b89c50d2a1a4449289c304360a4c3ee87db0fc21fd489888510936101c2078413136226242ab898b01ee272c47c83750635) (ReplayFast.packedGroup 6 0x2daaa0c41125ed54fe17883672a7b040418a553b8a4254e6178870b113d54de0a881acaa6b101c23284beaa6703dc195553187064402a53c3b3294644ac1d592bd01ee096428d9041a0821f7a895c3b3035a529c05881cf22551f7e2ea86708527086c14987df06354af695e947088ef11dca58552fa0721074a58552da86a4bac96f530984364c22a95c2cf22711e563f98794a85f16bca9483b3294651c41d583a70036009416692bf07a202dc294942eaa5311cc2cb552789ce4d0c24555259d961b5c3375523805214e2a90c6430bf1547e2a193d3264d5476178836725a9546e32491e2aa3311ac24b551786ce3e8610d943e9833325451d8b571832104408083671f4154068bc883b08c544ce449883f08c53bbe2358413276e44cc431815111563bbc1d54fa184363e82436c52110d9472ea3883ab004a5402436c5b110da472aa8ac1fb08a954060148539257d17f69db93d30bf9536620994629e9b50147a6950129b2544e65d874f1ab9543617891298a3e44a2a84c4fb092d5366a80941d29f25424a85948b2a1a541c6c8846b29b15446664874f1ae55366a5291bf05e21034a2e93b710c6219c42787fb092e0c5427d94d8aa1f1d3c548550d9a8e1d3c656550b99aa1d3c6bf55099e9a05ac2d191b50af9541e64e874f1a3d53e61d982fb29f1532660f8bb9148253241789505820250c2a81cbb129a62ecaa80cf4d291654043a8874d19f232cc66e8cc329a63292a80c3b329161be42d187390b4605ac47e8596a9ff1c5439f54fd8d3e0ef489c54fb8a62504aa7cc383064953de26f8486a9eb119420384bca9e71cac388857c99ff34dc27f8cfea9e313f427c8d0ca9df0ef477b54eda99e53ae02181b0a9d31a7c93754e78dda1caaa72d117068a0e927b3c1011ecd538e2069114a9c314bca4754df8c9e33d2a6ec69f0e79536e080913ea9b3040454854d78bba1812a6ac8d30e49534e28f840d09f211ac29f8497109e218aa68c51f0b19533e0d681b10192021aa66c51f218d532e00d80290859532664d840d1955494e37c85dd24a54f862f1860680fb16bc34b801d00fa109ca074a59a7c22f3452c8371194d531e5168a0b141e0db45104e9380b6018405180af1d255316226863aa94701740109470945b289451694a2a98704fc1ab4bc789fa13fc5e34f4d876652ec7a691bea983121ca5fc4e724dd52f62eb86a10ce152ee17d9010a96b0ecca5383a7039e06b2a49c65717913d367a6842908420ecc2d694050e1a15242a99493295e52d2a5cc3a70752017ca5854b78a4e504a6e9c0a3015607f46e954b5876652c401594b382ce51c2a4ec3b3290a059c1d99485293a058c09f54b1860e0c2401554af80ba016c0d854ad8bc6084a7a6c9271e9952ae3828703183952a60fe81aea7e315dca024f4da83a4fc42d694a90aae0434a4594050aee3d32516c37306ca0dc451654a3a94630aaa54d41d27e214b4293948b1e9b050428787510e9a33746148ca519a2292c659812f0b6213e47a654a7835a06c406481fca9470d9c5264a2586d20dd41b98a24a81f503c26253f1924e4fc2a4cc2c304f95176a5194a4a7e30ecc2d686f92932155c9f880f7021a522ca5294a31b225014a528ef724de15dc17883bd0282143c18a87f10ffa529ca2e94a8a94f35cc89e8a90a93314ac296852729323644a02948b0912050428794a52952339c1b294a6a9531d3c5218cd5195a3274664846b09f604bc7a454a78a5a149c0a086ef1a8e35fc6b98a9108d604bc79787290c095296627874f1841528e1b28367148552863909404a93f0b3c39f549d86020f3438c947506c14fc618093f1079a1c64a4dc3a509361bd28acc10722b207aaa4cc3cd2419525e211949587ea1212a49c6f9060e178c37a54918e3a08f42ee86630c7108fe11f948f8c7a18e4a46c4e90899522e37c869726950a460318290a9130dc454654878cca1caaa42c301079a0e9aa41c301079a0e92a40c02b060e4f6a43ac66726fd21b643a886d223536661fa84889a4b366432886571a4936666cc86551a5d51fe09e8572a8fb07840c4547b971e337ca198c489b2f175c6cb54798e3a51de2f486f4a8eb445c1d254738b5601f421284c6a8e30eac1d382cd04f9449617880fb06ce44940c6546f8ea22c92a36c5e30c0551ae38d86f496f714845bd54698a424e32a33c301075951963a58be4a8c74bd4993546188224ca497ad2f51125517e28f851d1add51762738486a8b70d8ca2cc64326fd515e39b84c6a8ab0dc450451478b5e451aa29c413226551460ce82a8a89f04042a0544d8a3e104429f544b882645e24cdc7110de926462ad8dfe91fb1ccc4c8899b09ce23f2777c2591ddd51264508836a88f17dca13d427112505be0b783d1241a1652a22c2f11cea4592a21c3bd0679510617887090eb541663048603084e4162a1fc2f1062550f6975831aa8770c04a1cc71d06b916462c886f493d304044f446e5876605ac372542f80ee50ba7b3cf6726d150de32a9328a86b0bc41b28312a8670bc41b2821b0625263e2d183b3131d4d0e2009342a8630c54a1387f8a85f047c0d846e58b2a1b9439c542d8ff60c62a15c4e7016d50a644988950ff62194a148318a0bb0dcc82e54298dba150aa13c8650a89509620185eea8471a7c1de8742a84314dc0b88594a83f))) (q (ReplayFast.packedGroup 6 0xecca3883ab0036096408f87df036222a4457806310c21f8c4968bcc98932e3c5fa8c491a3a086c89582f108223132685c7db08ee3e4ca0e8579181a0ecca5193ab244a1a7c94a851f1a164feca1ac50b26494fee0f9819124ee0c9a795c2f125a52e763858b9c9a9704bc1b583831e552e762ea821b05e25532461cb9d11853516186874f1a89315e8aa87e0981b0ecc1e88163074d2e76386858091870ecc461944d28f6526c606952f293a50d45ce8cfb1a96315c20993fb286550d62ea8eef196a2de469f9435186d54be6a98b811ad233142ea9435293a30f2606c8c3289a51ec23b83b30b52542c60695118dfa557aa52c4111a0d30365ec8eef1819513623b83b30b521a7493d4d01882634028e5cf2b0e523d02461d44d28f6526c46186fd218e472c3a7949d1a89516e2ea94349a8b36845cf8d771a8a31642ea954aa86b1c2caa49432a39751eca4d88c30dfa431c6628cfb19a61754a4e8c2b0e160bc497b8411194d431e5e2874f181d230ea3d949b0dca11dca5983b32946472c863945b0dea0f341e785d1286a0c34461874f173e31646bb954b1a89230e2e883b329462d9c67e8c2b19a6086c38582f11186529444887e119ed50d6a8583b308ee528ca5986e52396431ca2d83cf02c651eca4d95110e9e303c28594350655544637a85d1076611dca2d83cf02c60544a5185a919fa33ec5e2850b294a33dc32286a10656518ca9281992a69542e662874f1ad551ee3729295a52a337aa3acc492a9651eaa26c6e508ee52cc1d994a30dee472c863945b0dea0f3c0b186f70dca0ecca51847728ea52942f7801b08625132a83cb7f0e9e2d62a81c74f187639d46a84d8999b61d3c6c454f9a9f21d3c6b69039188d53e660f9039198d532665c874f1aad34062088d00a7570f3c9d583a496f7147c5bd54a588ee058c285949f8e7a4c9435b9014a937147c2908d52a8eb48b420188fca8b7526c39f544d91fa52fc245543583224c92863c16307661bac29c922d080223f41e7949f074923f62d4850b097e064c992450b8a1a142c05b46e588ee0ecca5185a902d60e9c0b789930dca0f3c47e911f2a5202da36bc6d7218d50bea978556989b3134189540b8a56523a9f3c71b0dea4f662f393d898631c1461853d3883a155a92cc85b0f7148161e6871928e944ae66f836518912f36a268bcca08314c492c4f4d83f615ca6add1c30a053516607943318b134d641287669a170bec1d5832b04b203dc8204c39a8161f7a618c2f106d21d6c97b85f311a20c4c2fa872497f3096434f86709727234c42f95330a8111de23b940497233d942a14b7d8e160bc44644b47882610446824b398a3a175497b486d85e20d9c7b3447788ee21b47a68ce10e9e36324b8d205062921b67a684770e9a1d44677447798721f6ca7c847710da3d34a0e857712e22e4c6728bf91ab525c62bb85d527a625c46188b3917162e445be8b470a3e0d941788a0302021b5497b4c318aee25c49e991bf043630c468588950ff644acaa24d0ba7ce342a618cd45188925c65ba8c311a6a2f4410d87f712e2224495053d396ba32b45dd8cbb19aa086c895c41327ce35c66818892987311dc37b8f4d076630e42d6955e9a8b2fbcaa9821b286a313697592a0987353e423b886d283a30e45c98ce51ab635c45fccd4517f231346be84132237086ca1a87f91a0721949db4c399a0653e4436941d0baa30e43a795511729340e37b84772ac125c6209897098732d745dd8cc91976308410d903892e31044681447790da3644a0e94a529f246fc4b8874f172a086ca1a87f711224a8423b85771aba1044a834477a9f246fc43689710e9e2e5410d89c90dee5074a528d910baa1c34a889551207211dc6ae497190da5074a7c8d9116ba339c4b887db0aee30e4a85851f223525c6a7c91bf10da2d7410d89710dee5074a52870d1b22332481c8cbb08ee553a88dd557193940e617885d50a3a1c2c36f88c30ff62244189945b25bd30669e992a090db1bdc7a683b3183216b439c869d18321d443a686f71b222604386941d0baa30a44368577237e3344178870b08ee33742d88521119221c488d8a4a88ef16b40b58529285e166481c847690db551c2bb8a4b02a205ac668886d19b93066a7c95632aba1d44a0e8c19184e29245e0951d19b53066a0e94f92ac6557489587512992540c60c94d31472547460b54c9983e29045dc83672991558e89586f72ac33d341d985a32abf1a7439c555d8ea251863a68cc2a2571d443a68cc3283a30a48958cdd28c246fca8e8a4aa8c31d343a88cc32256337428f8d91194a5184a53c38328b144ae3a685af0ea21bdca0e8c291b221754386898102d61f6c668912b0e16147407b91cd10ba1d6c17794e9294d35c66728b9317f2086ca0e8c4d286a1fe44328d450fb635c4a0c8d5aaab74bcc2a14d0ba542103c6854c3197a232b4a198c30aa8b55145ee55598ef2220c2dc431782020c5aa96c51f2aad51d61809475125130e665d8bdd1872086ca9686531a15555e3299460a9670ecc01294b2aaab0dc45ee55539a82103c68a5551989e35fc5fd8d731ceb086c17885210e1639d4a1a554f8baa308466a8cc919ce2eec64e85210e16086c17886532a9b1d6c44592deaa971c2caa4c2f11ce9551e2d682fb022a52d2aa2cb7d197650cc61c554380c2) (q (ReplayFast.packedGroup 6 0x6ec3eb44c183aa48a2131c26311c512fe2608733097d569619893de9c570acc8dd875d1c55443630a910d26ad568e0dc9540a56f015495b55a1aa9e11daacfc59d0b9d56760228786ab370114889811aab33077c89d55978e1a1cf416a8ef6ab2b0ed419255938e2a1ae439f5591820646daac7c3b50e715636022842cab17035c8d85291a5223152ac4d145224646daac3c4730b2544ee28f80fd0a8244ec8a25585808601140d455838d12126432054a980ba016ca54558180b60184262557fa35e436c25e557d82720d729d5c05d00b6028c05593aaaaf71bac37680f4aaf31774aba55779202261c1b8893eaaeb1c7411e948eaae7031c04355718bc21084300556fa9c21662ab6c261203955ae30486030bc210b25d3cba7145b28b461855698de21ba41ad55678c621bd2ab2c51f0a85527e214949eaac714a42968802aac303a40d852bb814e4aeaaafc1cb1005554e022811eaaa3073c0d454b98056059ca5c428f84c20a3aaa7c3b3223d55363fd88db0e49550e210852b0aad412602e805f07553ff68248ffd051a3942a54c0a3015652a2a70c0612a8553161db8167021606c2990c6eb29c105a60b49320a65714bc9954eef9dde5312aa5c2c305921a22aa4c261071d551e0e8813e936b00cc4da554583a6200aaa1c3f500554ab624485e125594b5617992d4aa8303740995535859a0a0aa99c401090554be1ae835903aa04fa5b1c6f30de22d8aa96c55b256d54960b28594aa2333549db8cbaaa0f1c74a5286f4aa070b1431c54f986ba532607786f4a60b1c7c98254c7821600aaa5dc2fd05fe00aaa4fc3b70842527aa52c303294952ce2b685670de94fe629793f8a94b0c1401554a385a60902a4fc115293b4c4c19582fd0055526e08a832ca8f71c7c29983050de951d604092f0a8b713ec85d51ed8b1247b29fdc71327f551362d4927aa86b039c07486f4a85f1a5439c53fb860a0d629fcc5a30b25304617982f118214eae0fe81a884d7081c1354e59a02a02dc03a8e58a64314dc2ca498b877209d4990816b0b46262a990d48b0bbe1a5413a86890d1a139c24192ad87ea181a950cbd709f22f2a949c695249f0ee488fc5a90e71446e1cf8988a0bb418c4c990398a6a121247ec01f11f93e5e25187389ddf1c6c31c4d89949a1d3c5524d6f825e3cba6b3cc27149204bc6674d538baa4c82681c74727f130c639094c706ee0dbc5d04bcd86e233da5e0ccfd06e22a925b1c405296117ce1f98450833f17cc23b85a907661bec39c869d16c61bb40cf8740974f28b45d34b838baa19ba0cfc5a9179a1bb437d83b3079e0f441cf911f033e2e0c0d7419f8b5245f40cf8bc10e792f3637983b3295e50ba0cfc553033e12fa5e0c4e72a852d8e23b85a90be61bec1d987390d3a15ec5b18575293a0e14a518bcd074a445c5e08c0d076607cc8be93ab18620bb412b4bcd981a0ecca5184770b521bec39c869d0aea52742bd83cf0a162f345e081f305da30c412b85a90f8a43bc2ab801b0dd6527c1204c31a1ca527c3344bcd88ee0ecca5185a90df61ce434e8c0d079e142c8cd9324974f531c5e2836b174d2f0660683b3275650d25c9c6491b3d2d8e2f986e5876652ea2fec51f0a3a35b22f9c5fd0dca1bcc17d830116c61d2c66090630be52d8e372830105f61bcc2fe8b630e961d1c6148bc320c62e4c28f8cdc96c72dbc2fe45f39782336c5b18c2704364174178851f0e0a0c4c3fc85f31a052e4e2ea8c308dcb1b945c985fd179a1d2c5e18cc319ba33e45b2821b183235162088ca4979b1d1c2fe4b938bfa1b945c94b9b8e961d1c5b24b938e8e1d2c3698b9b16de0ecc66e8c290a3e2f346858b930e49342e1b78a4a979b19546524b9d8a3e14746634b9b879a3e4ca4e4b6f8e8e2d163a58cc29187104ca5245fd918617f437384770b520eccaaf847716de2d125c1c5a90e7212dc9924b6f86020bec18486ed0de60ecc9128f93079e0f441cf911f0b5223f409e924f0ae52dae1de8f92968b0c0417d82ef0de6418c5b790c7168a17545b5949b145a2e0c1898315043604045044b83945a1fc43ad86d51a8a04045264b6b9ade1474a3a4b459aa62e046b48c3d198a3564290945a91fb005c08f94ae8bfb11dc2bc88fd06020bec37990631ace302c6c485fd17361d3c5b145fd843617f46978c5519f2104488d45fd8e9e328c20886530bf923f647e85d506020bec17786f320c62d1428f8b6b179a1d3c5c48b6d17062d2a5b5cb6b043630642088b9d0e9e295c68983711ecd2e7664c9039182d2dae28f85d516d62fac5e58ba517071c2caa04b6b8e9e555c5d84b458baa2e745c18b45171a2dac28e870b22aa3e5a5cecb9d043653e25cecbb90e9e2fca47ec30105f623f45ce4c498d424a4a5ced507299217549569503196e325c6618c1b0a42194c5ce48fd8de6418a461c8c31a162dbc95088fd1186342c23b87db07665074624851f1dde341caab8d4c989316a4a888c48a543230c685950a8a0f470c28348fd91fa230a895cb9f0436303a60ccc19276d342e2bc8476979b2d6c5b2952d16a923f623b857911fa2dbe94b8cfa91fb11dc1d993ab244a1a7ca0e85792a161f6c6858c490a3e23f45cf955716dd23f62ea8c0d0766528c23b8bcd02a2549423288fd276e218c44892a10436431a47ec40711f92f36a5984770b52) (ReplayFast.packedGroup 6 0x54962d19524ad5316bc25e56a79c3a3a92b52c3db07ba387476656a394ca284c1b98a3aad434a747744ef5ad423bd42498dfcad4312542478dfaa95f0fb492241218082048296ec04502412d5e2478b568a0b470c28252cd80221102884d10903a60e92586c9f3161a04045644e1981e205ca4bdc0d3119925962eb92dc929f149ca35491b822a253a483c9071235253e1db85ad295d23ce34b88f29267147c07e8540920f241c4bd896d12ca253c130893292ab016c02f92cc9267018402d805f00ba01a472b8e1908d6055c4aa48f38b56108cac048eb91e623ac4798377126523ce1b9837511e53b2676f8eb71d9a3b240629248ad3f1d2c3a38980ad3b1aec39e569b8146013a4e4c75113913ad614582891d69434e34d90d2ad331bb43788636a5f702b405583d71ded3d5629094409d473a8c718ce3103063d520aac4d325f5054e0a9815522b938b60c18e2cad2f02b47aec0a305d93a5e7ae8e96ad2b016c02f82a0ad2702b405583d6a7db1bb49f6569181464262b47cdeb0bea37da70ace1513815a363219376ad1706040f556898aa610c2b43c9870e9e277ab42c80b221545ee02f805d075e45ea8fac8b923ea2712b23c7150bca591a82cc69720b15a0e014802706155a0634b8600ab77006c02755398a4211aca9c88a90cdd4e962d58423274a429aa3bc71528ed3c1eadd8f06acff017c0308148acfb1a6499e567b84ea0ec44e696798552032c0425677876a0a8ab3ac74f178959ce3a38bc2ace31d1c5254a0b86ee2ef24f2ca0b144e040c4f2566f89d2480ab36c6f70df61602099c0dd038e04cab35d1e70c7159a636d8312ac1f1294066960eaccf174c8aad1550bed599666296638e8e330ab30c2032cbf0ac48fe565d9a1a1d1c68744b3896638eab2dc5d3288141263738731015a41241eb523d807e48f2b2ccb1102022b32b2bc645153159563a78cf0aca71c741b0565185e609841c95083a06a3cd419c9082ac9f17943568688ac8b5914548564d8df60ee43cc564ba86a00aab24c6fb06b20d740ea94f9137e04fa97fc69f25fd591e3568636a4fb006c93e408b8082022ab22c74f1485590e34c8602ac83033c0fb563f8d5a49bab1ec7150d5a18e2a99c52f2a6531263268c489e1706fc0db81c31e1558ee2e181ec91c30f7415988e0ac5b1ccc39a81aea2b303740dc9158854f1ccc39b82a6aae700ecab945918b220eaa70ed62d1c3a060c7ab5639851a02f48d192318fd248c2b1bc6970c1158d607280e90b2958ce2d68556ac630df4942562f80be0b3cac5562d830a387270bc18502fe385ab15c6112bdd58a6142838704f5453e30882bd229d589e1678282ac4b13842295623847a095a7adc40f0bed3aae36e85609c4338840c1817f1c6d388671081851eb53a5e74b8df89d1b3a346f64e9f9d2a06047544e979d56060474b4e8d9d1a060474f4e1d9c6605fc70e56219d6238040c08e9cac3f06140c18f62a78300c414693c1139558760128118ac37008c2175619a86a0462b0bd2bf04f558560e983a102113bf62c485ba9de73bf42ad8ef2ac27161c0ba5611a57e4462b07c4df0a25583605280b30a25525626f9494ac1705ccb01c0192c05582601380190d261a44217560785ee0e42b02c05700aa38623d8d1610f6149261028287249148ce6f88deb246637bab01c027085d58060148027061648b2affcad50e8e2b5a8e3c1b9238e04c2afec147029637ca8a4c057055e0a1c8a455fb855e0b92416c82d0ee12cb61dc869528992c7e58f89f303ce2bba57dcafb0ca62cb219bc0cf066d57e62ee86610c05551e0759546823f00f408f55f7819e07f2afac1430282029492555f389ca0fec22a55f18c1e4d643e788a30cb54d9e3089367088557be74c84432bdb0034af5c013119d57a6af481e703ca27aaaf4ca3f03c22b9aae0c6912b8157562ee95d4abcf137435555e5808e012419f4e6388f6398aaeec59d0b2956b60718140a8b307540a1537382024dca5b4c10325cd0cf619e8b790e8e2dda5abc4cb0a090cf65ab833d16e615e4aee433da8b20d8c5b48b352b5a2dc41c089ff1686040409782f10e160c543f8870d0ffa56f419e55ada9ce15ec5ba54e78ea22d5a5b4c64316d256b45bc51978706539c1928735232d578e1d7832aabc303f42a24b6996ee195c5b455df8e9e2d5aaeec75116e9576e2ee83250e6a180aaecc5e7089218f2aebc115241521fe2dc815f22c221fa8cbd1970e5557563318602aba712042c955d18e6e173a28ac4a50a2945c60e5805d01ae45c2ae7c1cb02e557360e58e86a3ef03148fb475987de00e43ac55cb891e4f42ae4c05f059602daae3c4d307e21102ae2c0df036e057aae1c27f04f608443435279838e49e2ae0c5df0d114f762cf93dcab7f217c41d55bd877a1d02addc7291e1956e62f28f42ab6f448c0c4510d89b6080c88655b58d061212ad9c52f0ae556c637886e906b956be179875a92e30bc44b8833eab5b0e0c9bf55ab8df61bd42a5832a9e6f0ec479b4f438d2a3d0aad4c2cf257e4d7a724c02f1c91300615a8c00ab47051cad155298b4254a2ad3c69b22a54e76341939ca6771a6499d50a78d2e429a4e6c3b11399272e05e89ca93871a4c4e148cb8176232a971c59d236905a62d18168a4531a64a364127808e049a471c05925c508b6158822c8faf))))) (q (q (q (ReplayFast.packedGroup 6 0x269427183111bf926c68a782d1039e033c1268deb1c025a444d880b71bf24a0c2718dfd0cb7196cb575283ad6e43ec6fe514f85a2073c00b803f1bd637dc122824d1be238044d88df907da196c6fe8c33ab16380c36092449363033c0e7969105a202dc2708dfd09d2380c35f84e51bf61f146fb84bf253a117468245b38b662692002c363024a1f141298df71c02535cb48968f000a37d40e782c7136245f46fe824526ce11746fc84e9185a50ec9e740058f8a094c700968f1bee0d8c09283bd229e37e400290ef0ab2007412290fd21aa0d5c25f8ef51865453e1298e010f8a37dc26c83ed08b2453cb5c40059bd600143c8824522a24f7c6f641c5838a033c3e2804f1bee37ac00e933f10364a0a99fc78d234620ac00293df0ab237b487e90d5049a37ec6fe8e0107de572a002c1c5008e4d1c09a933f1bce052c0048005001e37a43e281cb019e37ac9cf881b103e1efc8d193df1bda09341228e011be25a3c1598221050e37bcae484c909c246ec0628dfca73f37ac0e292831be209141298ded1c020af4b4793c906e20f22941c2b3250543ce27480cf00be4c7c1678df5016e480c15e81cb1bca379c19c90f30f2245449cd8deaa5070f641e450f3a68e1564877801d29190b7e6f582551be656948d187e90f96207488182531be20f6419882bd221a380c16f8def00be0b3c84c80b303960734b5696d31bcd4266167805f019e58bc6fe8311016d0b7e6f5828705be023c1e449a5819e073c4d28df9221a380c16a9099016d2696067931f1bde37ac1298df1056e080c12a8225039e4a0c11587c72326099c33587cb11065b94701866d1bf646bc33296df0f8a43f488885870ab2505c2b5939f1bca37fc0e385850b8216e22d9d03f09ca138426480cf039e5b947019333057e37ac1018225009237ec02c8dff1bfa031436387c51bee4a7412a928304561f1c3e791a31086216c3bb89a50b6643cab72c2d527aa13a401180b6a4a35a44308860f1bf249447015283865e033c6f68df3066a4a0c6f24233838a011c19c81370eee46848d1800f046504de004800b026d5b8e02b820726c55b86119878f268d477e36391deadbf380cb6ec4dd1bfd5b6e02b86331bf2012c3118e01017202a405280a70146034c06796cf1bfa37a46f884cd0d9a0abc14388b32281532607694c8adb35b0c6fe56d7827a37920a2c5590ab60512b6ad28725dd5b4e9a38de4a1cf133c87342e38d8e0b8ab68c66b05055b3e06880b6ad9b0cbc1a2834f1bca57f48b456cb83760acc3b956c99bce0e1c0b956c780ae0ae43bb56c58d7619ac91951eb85620adc6f891eb1bdd5b0e2678dfead830fec86a56bf88861844b5c4efd9dfa36e46ff4efd8186012c265805904a637c4b588efd2d7722cc3bb4efd899620ccae385590186012c02c96b11bfe06f42e1855b0ef2379444195471dfa379ab58c2b1207d36e6b588de90b8606f402c845b1c02094c6f880c3099a012c1268deb1bda080c15893630ef210e46dc431184060ac4266804b018a02a42738dff1bf601641888de9037a170c3b988552d76115c9e28df6ad7b0f8c0f756bb899a140c9e2929c86230164266804b2d620c4441b883322a21ddc11581c703860cbc6f287571bcd0c461f88311088618447004145828a3792a24c4d91bfd443606793c51bee44346f5903f22af455c30a883722a24d62886c0cf0ab226446f2910d278a0fb46fb510d839a04fc00c90d91bfa4434999c2531be10c461f884d32b8e110c1888e030c2a40fe1268dec8623156481f89911bca0734067813f2a8e050c99980191bce0cbc16482d5059e0b4c86c8df11bea37bc6f68dfd018a081c188503f8ab202cc6ff855b1bca1dec09f465b87da5ac426696912d6e4d9c2fa8df1018a1b34a2486111bda0b4c32d84412d5a139c6fd8b57207e572ab56c0cf240626446f2465b8bea0fb441888292b9637ec41b88a12d625adc9b384e71be21b3432d860d1c0618446f682d310665a44266804b018a5ab406780b7036a073c3bb82b31be95126a248442a6cf1f146fb83ed2d6213346f5968f0072093c6f993672d7309146f656b78f8a37dc1f68e030d7e4912b5ac0c50d9a1422b59c61123f95ac622b96af8f8a37dab56c60b00b237ec02b8def0cbe4f9470156ab89c2137c2718df91bf6380c1228df12d56093470056ab87e21b0490092458c1a37dcb478459248a5126a24865aa723015c9c85495a40e379a459c1bd1bfd222602b80591bde37ec26f92709043127ca4a46a58d82183c158884100ae01540058def1bce443c8fe83a1059a0a143e7827f104219ac3524841a70e37aa32fc84118021b1c15a860d099a197c45986a88cbf1b1c306845b11121d2c32f48418c1a0ad436384cd0fca2104354510d856a1b1c0628255049a37cc6f68deb0c2a44349ac8457234637dc3f487c505ca0f8c6f456a381d6379c967c1c31bfd47869ab8df8a2af18541f684db088d44262ac8dff0a2e13740e491e09e2342948854e91872a0ee488c4e1d8c3e4b3a5ecc3b900ea06ca5d9d6a317660dd41b88cb497672ecc1bb8bd89c13387474845698ad2159437a4e058762442259bcb3705160a1c7044b379c0a0a247884aad998a2bd40818bc4954f15c437a4a01a94a455a4fdc9fb14022ab40808aa6940303ec07e8b3693f728044f0810313f5) (q (ReplayFast.packedGroup 6 0x37b402481b50ef246ec88191510fd61f946f247eb826a37b40ea8df504aa37cc198939a8fcb37ac09a8ded009206d43eb925f03a637d40e487c88faf04d46f681b502620cd43e4c2551be51e4626e84d51c0637ec1fd93d48cb7170428b4631a7be37aa21dd2bf05050b7e141848b070e45fa09ac34d026a06d4124824d048a37ccafe8e011be237941f180c103aa07446fa8de71bfe015416f8dfd099e1b344be8e2a85bf04d412495fd1bca09146f8824d1c020294900804f003a0b7c70186c10796488c6fc42df849a380409a92012d1e37dc1248df32bfa379412281d51bea37c41f18deb016602c421d8df905be11643158c9f27d61aea21dc633087504d609a8264887f02cc0528516826b04d41bdc0c1069b07146f44135801e04d41f183d91bd2073c6fa4135836a04d43f587b5038a37a40f785c1038a37a405980a51bfe170c1a6413586f61e2409a80b1038a09346f48e011bd6054c701843f1bde082c8628df9009618c46fa9195050a09f43418dfb00b2134cb654631836a07540e98de524be4eb46ff437b826a06d43d787e5038a09241228de91be637c46f583e3018207bc2e0837b217a37bc21fc2af050e27521bdc24d1c0209146f882491be607146f483e30182054c70180b10c1608dc31986311bf20dec46082e72bf637d41428def03aa074c13e93651bca379c6ff866b1bf6156c8f6437b81660294366834d8a2e37f20a9c2b50cb504d611e832f0492093412281531bca37cc0e28de91be20f8c70081b5069a156409a879110120dec523864b14950d366f981c51bd237c41f180b31bfe28fc2ad84531bf103860e28de907c603040709169238e1e442e0880906f61c842c14153849243c411e832f1be607146f482451be20f8c0608deb036a02cc6d181d503a20d341aa813b1bea379c0d488ef141e28fc4f3951511e2291c1598df9087e10f48b787d7042a08640a947578b4a155a32fc55b0889196e36082e48cb313a422a45c781aa480a2d9c2471be112c627486ba879737dc1f69244878f09141268df10cbe3802170c45b2d6908360e28de902960b8430586150c22380c7008efd1bf60de40688df105620f8c9cd820d0f950de6273806105aa02dc0e98de724864f946f742e1840607146f4814b037208bc3e5910305c10c466f881e984a63802092c1251bfa012c0e28de90372052c26680c3039237b419983db041a0c443c8878d103e20243d996c706f207a41e380550ef20acc13243c7831a1e944058f23078d0c460e28de903720b864c88134841b07146f480c3029606e43da85c703dd07261998203057a08ac3e591a322061ddc0048130824b0ccc0e28de907b606e40928ded04060af43e4412581a60ccc0e28de907b60ef40928363039237dc122824d1be20c4417086f1041a55a41948b4117420a1c10d8def18460b2c9f5827c86230304159833307b6052c0dc82850542465412c87e90fca1fac3c68805102e1ed48b48379078a39cc0f442e18182380419983db029606e402582e10622308c60b86530caa23041bd88070fd50c46060833307b60ef40a581b9024a0d8c11e83111bde12641c3830111620d6c40d881d0e2620143f5837b1182192c9f18ca08623012c143914916aa10dc5b042e1a7d6180c88b84b11bde144c264914883930ccc0e28de907b60ef40928363039255a412682df880e07146f483db1c02181422c85f5193d072660b824d08b238020e2c0cf05be380400289b11bea07146fc82491be637ac32d8dfd03921f146fb968f08b25aac2e690fb0a220064b1b914b185a0ccc6f241c98f8a001411c81c51bf20b7c7008deb0cb637f41228df12d2237dc1f681c91bca073461941c9800a37dc0e28df907da0b7c70084591bfe13644d88df503920cbc1248df3048a37c41ec82b30ab611041e58834838b00140e28265848a37c20e2c0cf05be3804b488005038a0c4470187c5136237d436082e1049209941ec8df285c3380470186c1056637dc26484e109ca37fc6fe8dfb097e3bd40e4845d00b2268c8ef4265800a37ac4d88df505660734b4880cf016e572411c8def0eae0a1c1028de705c23c9c132431185a659ba0e2cde5000a26c46fa8249048a37cc6f883330389003e1248df2800b0b7c7008ded06221f146ff800f1bf243cc8778def003a00b46f5968f040e4a1ca46860b0ad646446f287c70f7a08841438df1049e37cc19a8004801f37fc3e28df7062237b416f8e012d22033c308845907da136422188371066454442c91911bde0b3c0078de5039a480cac584e71bfa37ec9b38df1018a1b345ab400f9bda0b7c70086110f8a37dc22c83ed1bfe1364221883722a246446f7883522060c440078335067237cc6fa824f039e37ac84c8df0801f08bc007927886231f1470185b31bee0b7c7008ded0c1e033c6f5968f06224d6422c845d0f9e37e46fe88a309c2173432c85110e424e822d9cdf705be38046f6860f0d7e1b046fe8df11bd64d643e788390b9a37fc86e84dd1bf211641f696be862337acb4795f085bf16cc6fc831105be37d22d9d03f0b66380c9ea801d21dd16ce2d98df504aa37cc1298df1066226940e28de4934b033c6f585b31bea09546f995a523461fa41298df107b230046fe84e10f96220c0e691091da50b7e12682df1bd90c468868e03136237b41298deb1be2) (ReplayFast.packedGroup 6 0x2dc2718dfc812703ac6f381c1077a09946f680ed013e036c00f8025000a380c1aa80b90c6202dc6fe84e109be37e46ff8dfb0c2a162404988b5108a579c45d81e38cd60d246f740938c6237f46ff84df1bf61624049916b1106057c2dd817d0b82078c8838de886ab380c0758de7038209946f6804900aa027c1e296dd0eee20cc1aa85590ad637e430a95eb088d0d560758de700aa027c0e082651bda0124b6e91bb110a009c6ff83550c2a11446fc4355813e579c3358354878b00141e2871b0e3a050a1aac0eb1bce07041de82651bda03b404f802506a90f163058e0301d6379c0e083bd04ca37b407780ed013e00946d186f50bca0d561a48def069b5b749c8434985064d7413e4265869a0d3c1aa801f000a099405c8631016e37f4271874484cb10d46fc804b01d6379c1a6834f1bea07041a48df301da03bc6d183550dea0cbc02a809f0792380c4778dfd099a46ec40f83c507b209921e2c1c1013e009491083c51bde0e1c340962691df03ac6f3834d065e0d3c6fa83491be610d46fc83c91c06007c00284e30c5b034c05b43c98096070402a809f003e009400284db23761de440f875d11060f1c6fe83c9016e0d0406c8de91be227541ed88b1050a48841c3827b1bdd0f266fe84db0382027c26f8dfb1bfe16241e487510b7510d61a6834f01da03bc6d183550dea04e4013862d0cb21d121a6c0ef01da00946d18241069a37e41bcc62d0c6a1bd21a6cda301de03b401282410c5603ac6f3809f01c104961c396d081c3380c26d804b086a01540e28125049209346f48df11be638040db83e3018246ec3ae8152813f0ab41a683791c06009404f80e10d5a09021a2c0d31bf90386182832f06f2380c1a6809f1b4609146f882af056637bc6fa8681069e0d441a293050dea37946f980f31bce07146f495fd01c10de615a8df1048a027a1a6c09f069a380c15a8264869b027c15680db004a0d3427184e909ce37f46fc8dff1bf623bc120832f1b720de46f2855b24f24414ae34379804a027c15688ef0482368c07580ef06aa0d3c6fa95a906f123be35b834d813e0ab400f8025000a02dc1a682831bde1aecb6d8dea869b007c156809f004e00646d194b1069a1aec315c62b2acd0d360138387013e0ab406d802501de14dc0798de50916379c6fd834d0c1618cc6fc91f51bfd228e9ae911707590d3612083cd26be519a04fc2ad003e00146f682b11be25b3c6f682bf1c06139c6fd8dff104e37f415b8def057a37d404f809d055a036c01286b305060e1c1d08de70b1227143d188870b76170c1a64827857e380c00284e323d5206e39d86810de9205e39e86e90d0d201644185be8fd7139c33f92b48faf06f48734445838e37fa1f5c2bf0ab61854b704379857237ba188c2471c0108ce274800505925a44b674229856207146f480c109d206e402481b50c16113c8d783eb07e637ec6ff8df725664a7412a882727a238020dac2b1018206e410191fd0f9645444418dff099e4d142e1939100b237bc6fd868321fa44442ac85870b7104d616491b0824b094c122863a800b37fc00287d71bfa18c40928df9026a37b40da80b3014a133c0278deb003a00fc2278df70c1611741199387062100163eb8dfd2d8604946fc87d71bfa00146f48dff0b8618c41148233026a37b40da80b3014a013c6f5801d007e080c9c3844d1bee233c6f882bf04a6380c700844506f108ce3eb8dfd0c6204946fc81351bda02cc02c8055012e37ec6f383fb03a2074c6f28df504661564226463181860d32114c60b045111160928df907f604d46f682bd056e37d46f781d31c990de63eb8dfd1bf63bd41f7850310b220acae58dea845304946fc80b3014a20242274125826a37b402487d71bfa04946f281cd1bd2030c26681d11bce01540da81d51bea0af43bb91a310660294318804f065e00fcafa8df70ab2083622b8a22824b26443eb8dfd000a37a406184cd026a37b402481b5024a37d40e98de700aa08a410692b70eee20cc222845b0fca3802106c1351bda0ac46f881251bea1f5c6fe81351bda093c6f58df3066a0832114c1251bea074c6f380551bfe1f5c6fe80051bd2133406181351bda029430586110c2a38047018efd1bf61f94a96822906f11f9612a95fc824b1f5c6fe80051bd2133406181351bda0af411986111c0237ac09287c8800b04d400247d7900a1fac6f887d71c0204d46f680a5049e37cc6f595a5040637d40ea8de5066a08bc3f28809803a013a402c7eb1be207146f481351bda06d43e59103103a20146f2824f1be657f48eb83351bce074c6fa82bd100f0f6c1e44805826a37b40ea8df5057a07446f387eb1be237ac10187cb103a1f1c3de87d71c0207146f481b5014a02c41278df32402013c19883db23b25a3c00d802d078a37bcb1482208fd702cc05285172c1a169c09a8ded05621f5c70080b12402013cb479637003600740168deb04061f948fe87c70f7a088414282871bde09f434984c50d061a147018eef0d8236523f2c60b0c22436c6fc47d7838a37a409a8ded04a637c415880c11bd607146f481351bda1f5c12a95fd1bca07540e887eb1bea379c6ff91a300aa1e444eb47d7826a37b46ff87910fca01540048de703a2074c6f28df50fae0ce43c788048f2313643c88df8900b37d4318c1350c6237b23f2cdeb026a))) (q (ReplayFast.packedGroup 6 0x36c00f800506820d1405c863101c202dc6fe833909be37d46ff8dfb247e47d21a2c0931bca003c6f682311bf2136c0df809f00aa011c8dd91510c2a4d646f54341846237e426d800f1bda18540498de5037e015404f832f0fda03861188df90126379406d801f000a02e431880b71bfa137c6ff89d31bf5003e1188df90126379406d801f004a0014070800f017218c41bd8dfd1be20b148f381350482137c7018dff065e091c6fd8e010c1a274a007c265012637941a082d11bea003c1e4434180aa024c6f281bf013e011c07082650ef2440c1188df901b60094120832f0681099611894491bf103861188df9013e03841328dfd06920b4400f800509c60d12132c15106920b44132860b012637940df8055046237e4023809f099a0f1c3be8e031072188c700845b0cbe37fa132c23101260dec1aa8df1048e09921a4c3491c020de41bd85b286f337d41a48e010c46380c1bc8435846237e426d83c9846237e40498de500aa06fc06d809f132246821bcc0931bca0ccc1258df2869337d40a882311bf2024c00f80050c8609941698349099213341a2c345016d0d26049823102a2190c13282d306aa37940df80551bf2011c04f80db0ef2440c1368341a4f237fa136c0931bca003e199800e84cb55ecb4c86370dde03d2118c265046237b431986350e7908c60498de5088a007c0498de504620ce46fa809f04ca182c13682df065e00141a08df123f637f431893911bde481c6f38055119e080c6f54341813e0dec13682650c164e446f780931bca08c419c8df5065e210402a949485bf0b1c1668df11bde0dec9c8426d8462024c6f2826d1bea0ce4199800f1bd909b6264801f000a09b405b82d52dbd09b606996d884cb009c1a4844e8463024c6f2809f01b6009c13284c909ca13846ff8dfb1bfa071c02c86312342156422882651bfe024c6f284c9038e13846fe8631013e13946fd8059008e46ec442915109d2380c305826d1c02189c1188dec84db1afc35442658032099486c8dfc84cb37fc3188027089e182c22685330ab2024c6f2809f01b6368c0e384cf2342015409b8de71bda03c41bc41258f1e4d02077c79d2346081c19c822a8127027c06d80271b4603ac07680ef1bce015404996a3024a380c16482d5059e0b4c6f88df51bde37b41bd838b00920b7c1328df91bfe0f246fd89c509aa457a132c093024a380c1698ded04ca0b3c6f782d523de0cbc002918884cb024c0928e0305a637b402480eb1bce0b546fa82cf1bde0e2c10382c91be20decb5180b500aa027c06d80270f8e468c8c991610eee09b40b084d30cd6099216fc093024a380c1698ded059e37bc10382c91be20dec16a8df5016a03ac6f380ef01da027c6d1860b0c5e37e421a91cf23f9049604981251be20b0c1628def1bda0b7c3e383410c1646421a0c2df0f8e024c0928df1058a37b41618def040e478404981251be20b1c34f80b5004e3ae422a42df81d6379c04981251be20b1c6fa82c31bde0e2c1628ded040e5a8c05a809f01b6009c8c9916104da0584335866d04cb161c2458dfa824b03ac6f38093024a37b41688df5059637bc1c58df5038a37a41ee837b249237aa092c37b1bfe1374b51804901d6379c02a809f0eee20cc8dd9151000a04946fc861526ae1fb4009832f088e15640a14125812602d40029008812703ac6f392cf003e00141a480b7024a37a41a080931c06171c6f884d1017209946f680eb1bce01542388840824b024c70196dd01d6379c0db8471024a37ec0498e03003e00141a480b7017209946f6804900aa027c06d8027004a1de48dd916b110a4e443558def0cd60b7a238c4711bf204946fd860b0ad657ca238c1251bf6024c701801f000a0d2405b80b904ca37b402480eb1bce0154077809f004e185426d81c51bd206dc8dd88850fd619ac35541258126380c00f8005069202dc05c82651bda01240758de700aa027c06d802509ae11c46fc8615038a37a40db877923764e448b588851bfe37bc4e281250d5511c61a48027089a024c70184d7003e00141a480b7017209946f6804901d6379c02a809f0ab237fc0e18589100a1de2049c01f000a0d2405b80b9012637d41328ded009203ac6f3805501de03b404f80db004e00946d1873b0dea37fc0e183c51bf613542c487790efa45ac4418847138a16fc1c3855908e20a0c6f793910c161aea238c66b0bca11c432c83f11bf10f1633f87ea869300640f1426b894e1ce20f1c0a9009d024e1328ded009203ac6f3805501da027c06d8025077a07040498355078a45ac13584c909d2139c3be8df91bfe37ec4238589138a0fc41c581e308e109ae1e2916b01260d540758de7077a09946f680ef01da00946d1826b0c1618bc6fc8435069237ba21ac1c1013e036c013820707164e448c8816109a61f1c2c38dfb2326122c335826c86931ab41a4426b81260d540758de700aa027c0e082651bda012401380ed01de10d43be8847078a45ac1de80db004a368c6ff826b1bf616244e2838b1bde0d24340866b0dea11c41f88df90ae21962135cde704d61fae24584850b421652135c0490cd61a0c1358dee886b368c6ff84d909aa37e46fd83c98cb21fac55343c5804e03b4077809301d6379c0e08055013e09946f6804906aa1de46ff8da309b237e4317928686ab007c00280b90c62) (q (ReplayFast.packedGroup 6 0x7146f48deb036a37b412495c9047637cc6f782a107c609b402b82870142245c8a086a316c106d60048e010d820ab41bd81c51bd2183c10191fd221e468c14387e91bde23041668df482a75a440708dfd01a6001409884e1016e0dec16b81c51bd2003416982cf05aa37b46f78df507ba37ac919924904c60cbc19c96d6826303846fe80d306f65a440e28de9000a37e40a981b51c06138c05b82d3059e0b546f68def1bea015c10381bb026106d66fc80e11bfa002470086c124020f2a0b0c0d3026d054e06980091c025a4400286110c1a37b470182d3236104de2718516826351249b140e1838a37a40708ded049237cc1f181311bca06e4afe8153026e37e20a9c0091c021b341bd81c51bd207a40f787b30f6e1e343ae95fb11820b9c0a98def1bea0a14701820b218a47fcb668de6826f03846f68249038a37a40988de52bfa06e46f983e306f60024700816108b613340f792592d6904c60e28de901c237b40048e010d9a003400281e9027a0d3c6fa88c103da1fbc6fc885b099a0b82070c0091c02003400280e11bca07a409891e91bf104c615884cd08b61844b5a88591066468c8ea40e185620dec0048e01038a37a40dc80e11bf2133422d962a81c307146f481b9056201240048e010d9a0dec07096c323761d7417288c107c637d46f986a51c0608a46f540e180b237ec0e28de9235e182c6f581b5265d00260e28de9026e379402381b901c237f43188253049a09546f88ded1bd637ccafe96b107c60cd49cd87cb2346454488187b50fd204c416582e5001213dc8dd40e1a666190c0708e03026e37940e28de901a61f946ff84dd1bd606e4023800506f65ac412682551bda37cc19a939b0392468c6fa88890eed04de32182310ab204dc6fe80e11bd6380c2b592011bf209346fb91571bd90b2e1bd96bc84db07144598de8826f07146f488b3026d099627382c92d9d08c60068005027d04de99981371bf207b6006800523d104de3e481c51bd23bf46fd800d026e37dc01f94e1099a012c31880051b460f8c09f8deb0ada159c8a492bf1bdd07a60e28de902c3170c6ff4137899a012cb5881c51bd218c4006800508ae0fb409f8dff0ab2170c2208137106637cc3bb83e312bd04de02581c51bd20034002813f027a46ac2ac832f1bea11041ee883510661ed440e877703da22c402a817d2d9104d6266845724c104962ef860681c3380412a81e91c02034c0708df281df0fcc9ea40e189c6145c2898df106f600142e68dff1bd21e440de83e3024a37b402480ef0c16038416a82cf1bea37bc198918d2d8d038635d80e1016d04966f8837b000a0b4c31195c92d8903be1bd80052dc637bc02f885281c359fc4ab857b0cd1027e34a82aa8127036409a400d846237e4a24800d1bfd003e2e08502801b003c6f38125001a0cbc01280ef1bda0b441208da301e603c4315932e801b03bc6f6812505a2024c6f281c7046237e42ad800f1bce03cc078809f01b600946d192790f2620e407091a100ae01640068def1bf6111c1d0860b1f22090434283510de903861188df906f60d540708df102c2380a092c0ef1bda08c46fc801f000a37d40928137017218c41bd8dfd1be204d41628e0301c205863068310826f37d409b82311bf2036c0498de5024a49e43c988390f1a03bc6f681c70ab6003c6f380f1008e027c01291a12d8e00346f784470596182c120871906b504de07782491bd90496077826d1bd903be13280ef1be208c46fc81611c06185409280931bca071c2ad809f01b6038409b91a084cb03bc6f880931bca0cd41278df2824b08c46fc80931bca036c16182c71bde37d419c812524f105860778df1012637940e382311bf2156c0078de7013e036c00282c906aa05848d08265065e0ce46f48df501aa0f5c0b381f482c3003c6f38027004a015c02c8def02c237ea132c0ef1be20b241aa80931bca071c1188df90ab6027c06d916d049e57f2077c0931bca071c1188df90ab6027c06d837b038a37a49d18e0101de380c13287e522d90996012805700b237bc6fd826505bf1a0cb1340ef86f6024c6f281c7046237e42ad809f0c2a03ba132c00f1bce08c46fc80931bca036c1c383a11bea0ce493c920f116105862738683050605c424540ef9d3257b4223400f801e0b7c701801f000a0b241aa96cf05be380c0498de5037e01541188df9008e027c26484e709c61df46fd8dff1bfa20e4077400f85be380c0498de5037e01541188df9008e027c6f8837b04ca1df441c800f09ce138c6fd8dff1bfa03be1f8855b1b721102007cdf106f6024c6f281bf013e015402382650efa221c3ba9193001e37b40b083391bea0cbc0778dff068237bc0078ded040e08c46fc80931bca156c0df809f004e00142df85870b1237ec245866b24d90d061188df90126379416f8e031be237fc2ad837b037e027c02a804704ca1df444380270b7e161c2c48dfb0d06122a0b0c2311bf251246f8837b079103be1bd82df1c06003c6f680931bca06fc1188df9013e036c01380b505aa0b3c6fa8def06720e2c07783c902c2134c2c38dfb0d6a122a16fc00f1bda024c6f281bf046237e404f861509b60d041a28df106f610d419c82df1be90d161a082311bf2003c6f680931bca0b0c1638def1bea081c19c83eb1bfd0d061188df9001e37b430a80931bca) (ReplayFast.packedGroup 6 0x10ea7c3c6f10dda1bcc95f8f912c4e18e23e7c7cf0b3137be07881789a8313fc27d8d40959706dc6f740d781ae2b2a6dcc8471b71253e37d894e9e7b198caed4f2789a247da78fc91b1ba537ee3778dfa833f17c40cf4f0f89a64e1209bc0d9026d0836266820c85871a6c1614207876a081a132c06104c93bf606c8e7a9da707348be4eb98b564f4a74cc59d2b0d39ce05590489ccb1794b1e4e5b8e36576228ac4df0a29394e0bf95c49c8f167c81145638322158a715c6912439381e029960482f707440bd4e038cce465a259c0cd09650e661cc911a9c030ecca5c4dff860a53e26fec0bd246913069e684c09bf714d49904df983e649da618c2af1ca523ae4759576944b28946184df7860651e21fec3f307fa155a6fac4e123f1214e343868d09d2214a6f9c0c91c7537c606493b89bdf02ecb454ded85625aca6f5c04307ea12ac2174de983a649c2035c0bd243e01aa6f3c459295d30ce089810d27b12bc62e98647186527d64fa81e103ce2bc24fac9f5149137961b583bf180136e623b8da38d364d2a6cad4bf0d75348e7ad840f226530ce5539114985b3fdc3948fd498030bdc89e4b93954e49a25abc719290a0c041e69388968f1a6cb264b4181ee54da59bc5dd214d2c3e34d9018961b538c2068863107a42ea565c4e303692a9e964886293af174c324861693ab104c28e80fd2619274e3798301060605ccab749c5820606222fcc5f925d622d24e1d0551ce20a24836436986d22f0c607836d17490da61b48c2906e631621b4c36506d233f24dbc7192a5d26c615582a10762589a4d2c47b0b2614dc08d80450082270a4d1c5530f91264602296888f6f1edc59b8e0692bf1774a354917ad0607ea477c12f067d23060f0812f09b922e613c8212916b0bcc18c48b3a87a1f82168c2d1048122c61bf92849113055c0ef83bf228a3e1cb03488588d61b5c337488382ae581a423c693269504963488124908b14bc834482d80661054416806c9083086c44687f32cd217e241ac20b0dde398a413c5ad036606a41d99562903f2d1c686840f1a6d2076847910a900f03ec0808ae4900b0d542f791210036046236fc5d30e0e1b7a3f7c7150fdb1adc39e47e58c8e46123e7c59302f11f2e7068f3c8f9301149ff84308f6f018c59b8f0f051a3c7a3d1c06305123ff23cec1fb08991e6600d802502351e5605391da8f23009401494cb20b210c23c7c11102164f623bcc04520c11b0633293768d572c3435580fd0206286a355ca6d01f62f82223c55b088d1aa6067931e8d4b1c543a046a3a4c61d02336c4d52515197e0d780410359055602c81548cb30984a5e46358826547a318c0e927ed18ae33892cb071d189e1c195948b8f180490e85e1281d16fe81382628b6b0ed4a4e45b381ca05d22b8ce3f09263f922b6cfef092638f22b1c0e5039605d227bc0410109137607d8367029e1e5497344db83f61142165c7330e6e0b2c8c0832a89931a3415484e726a5028605093e3099219543278d9489934f8c6ce85f127c62e4a253c02904f60a0416792e088e300cc05d818124e6057a096c12d0b6a158a22ad0270c09111634a827507620aa2221c11100191106293852b2ae910d630286090de21cd419543eb882617da1e5c42527790f26301873525090f1e1da832a86f70ed4b184379898e130c1fa848a86ab009c00e811886a30d4407e810115950d4658780fb17c50d3603082d32855054e0a98e651c8e0a1c72d4349966603ec6074345839659021a0c6f926f90c4634d851285cf0adc9c842e585e6086cb288261125a060c18c42e182064db42a242cb884210a42aa949c85871684136c6fd2b1d098e34c860684670edc8084231805617b413c820a8453045c006420b88f61eea103c117065507be0ef82db1f8e3f343368fb483db00ac860841d2c6507a6066808283930ecc37d8798838b1a6ca3a41bb8d3257520dac2d52555001e26780bf092216240af87a322d6211c3b6846d000e01b20a9c153209e0a2c8054153851a0a24801414583a65542098c4a5234e0074a0f40e1818648da050cd23136e4a6c699409d88ea023e34987e6801b0becaf140098b8616f2002c0091c025a440e28de9000a02846f8824f048a37ac6f98ded013a024404786311bfa024c701860f26b21f2c40e800d01c247ea006c0a11be237ac1228ded000a00247009691013a18c46fe80931c06183c9ac87cb103a023c048824f1be607146f4800d2d9e03861638df50662201a006cdf9014237c46f582451bda00140048e012d2202743188dfd0126380c30793590f9e20e400684df1bf637fc95c88b90ab204fc6f2409d814237c46f582451bda080c06880091c025a440e28de9001a001407096cf099204c404e8827057e0af46fe8e031bea08cc13292511bf237ec6ff845b07e2170c2218835106e220c8a8822f065e05142de413180123804b488005014237c407096cf099209146f681c51bd204c47018093046637f46fc8dff08b618440de95ee826300247009691000a02846f880e12d9e13241228ded009237ac0e28de90c1e4d648d196bb1c0237b4307869f00b225dc6fd84e50c7503860508df1048a37b40048e01038a37a415682c9058e0b0c7018df51bde183c0dd834c8143002470081531c061b04b4880e11bfa034c002813109c202dc156837b05ae)))) (q (q (ReplayFast.packedGroup 6 0x324a706c74b0e8e32ca3e5ce0d0f96383c24a8f488a13134436385089f8f153487b4f5ba5ba181a75ac66726ed2fe639a83cd29062fe439f4ea78166120a718c5df04c5386621c8e969417282c6788a9906e230126c0c3b104ea48ea6bcd6a5077a0f647188ea69aab12648a68358991b139cada415d841a372c0ae4c8980aa48aa642c1d3073e386263ec64728c5304637d926a97fb011c0248f1c866b0cd479c4bef807a592a5eec7330d192eb61a889f70206287a5d4c0691c25286675a800494173f1c5058a18961306a40d985a32a892b6e1da832c958b0df49054aa78de608ca1f5c413284e0faa549c4c3278e12f2534c1030a3a104caad4a318a42055c442445fa22a56fc22f49e78c92174c7ad481d87722bd43a78b328b8b0f4cac942e18f3a19020edc5210b624902031c3b900c632242e281db05c251ba2dec07905410b860318c8921b6076c2e2881d07620b8464685bd06e22a4a2dec5bd01f62a4a2decd8107c3055c8db87f10ff2202c3d5910b07c24512170c7510b89076e2e2875121b6018c1dc83b1076a15dc38885c5103a0a140ed8b191aaa321468a8a8106e240241708d7883b715dc0ed8adb18fa040c0fc811d14620dc40ef8ea50702304489441db83b62c2484089ef06e2439a0edc15703b616f407d8a688b7b29a41b890c483b7055c2ac851f0206279c4e2959103b61fc43fc91310f562194765858d1fbe150c26a8493006641b42de887d0ecd279e1b8950e8b8b20744f38c8900c6436c1dc83b10b8a318c66a8aeb19d2338c38885771976147c0818aa719c2199c1f4c3e90e552a9e2e98c9d0c92104455385428b8b436c1dc881d13ce32242e28cdf15d233642bb8cb9158a335c64d85d3020619242089446958b171486d83b10772322466f857719721c446308ae9103a0b8699d8667080e1cac1b182e08b8b32242e2874d19f917163a685c50aee330a2e2c81d07720ec43a68af30e9a040c89f885d10ce44c43d68c6902ae45142e294d0942f078489d481d80c60ee41da881d17522eec56281df142d2ea688181e103ce2aea40ecbfd00c6436c1da83b9076215dc40e8751175a2b145ee8bee903b2aec40e8ba8a20b05e40bb935b01e6009c059844f0ae5440e3a88a0e97bb2f7489d8a1686f31cdc39a837893cf279c031940491b3459446c9054a1e7423c2a14acfa8c232ea4f3d10521e6279c5678063220e440c08180fb2211440e38d91030cca15dc39583e91975440e88190e7236e1fe43d5914503c244262bb8a3ca2071c6c8815107959e279c88290f300c6441c3a8871b0cca1cac1b191b70ff21eac8a281df2c89441e4f390f300c6040c07d85770ea229a2882c063076244143a88c8aa20b318c3a68c6899171d3c64550f380c60ed41d890f3175a1d445d4510386c6521a879c9e700c6436c1da90f3177615dc50781e1103943ce1da806313ce2b3c2bb8751142e56645ee4acf93ce1c6c03190db076a0ec433281bb0aee1cac1b190f3159e440c3a88c84a207440c88290090ea23452882c7511af1440e3a88d54a1e70ed41d88c611772326c8799009197143ee3a68cdc959f1d445f749e7a1b60ee44f38ae900c61d4458c49e79912018c1dc89e7159e1b0459249e787620ed41dc80631912279c3a88adb158a2c94a2e89ef0aee4b545844acf876a0ee4644875113cf2bd43608acf1576279ca8e857715c943ce0dd8cd69d3b55348db4d598e2e0fcc946844e9913018ca504c81939645dc8c54bfd80c60ed45fe4baf8d5a1f9a588c1cf1f252b7eb0f8e3f02fe38a256cc0172c352b365798bc301f6292a510c1571d3928363e182a0803f007c08c4a01941a2b7c1b88a36938b055cac891231389208e05694a50e3e459c500481d9772283c89d8bb487d30d8c873406395b215d42bc90db076a0ec45668a211622040c3a587170e820ef40318a89146e44fc0ab881c80c7040c3a590db07620dc40ef8baf191246dc3f887f90fe6202c3d58823203a063c1f4825900c60b5c1504baf86e2040c3a583b121ce2c6e3a78c9296232c443a58a7296230dc40ef80fb0e963204ac48d5894432884a324adf941a2eba510ca210e962eba510c74b17ea56645104acd95b215e41dc83b515be1d2c5664adf876a15e41dc89e315b215d486d83b115be1d2c5884adf95be1d2c58d4adfa1e61d2c56f50f3a1ce1d2c84c50e7a6da44fa56cc5750af2436c1dc83b507620a148738ae913c62b9456c8abb25aa279a873c57921ce43aeb398bc4a1cf15d487390eb197228f462e87170e820dd407d8157077a3c42875c74719ba040c89f885d101631a4179815716d60e42873c5750af2337c662909921d644fc38b874102ae21741de9684a1b70ee41d8904ea18b46dc0ef95b6a1334264b2c80fd01f62f9284cca7313f2040c510434986922a92836c0bb00dd41561df9606a09f1cdc8da87170e8218a481f49e393c6413c56683771575413e4f1837506e22bd2804c41105c118a638f852f0e6e1cc491291b50e8240241e9859309ce12d433f91630c521aea824c741207f074c3514f03848e3e441504b21857a0ae48104a8f9e060a824fac9f519ca2c840ef8a8ea0472a4452581e513ed404699a8592a01715147b288b4a01314bc8da87170e82504c0e98e18a0074c8c7e6c4b523693f1e1b9837514893ed637686e70de6) (q (ReplayFast.packedGroup 6 0x34a42098aff2d22349423587ef090e1b2436586bd215641d4857960d01252bfe2098aff08d64c9c21986c326292bfe3a38d308d0b34a42098c711a3634bc6998d2b0a3e31f210fd1ff043e325c680821f98ea58fc8fa8413043e346c68c914b11262194a0c8afe843f47d42098685043e31d4b1f815118da34ac65293b710c62174448880b025641547bc4c6da3ea104c63a963f1b791a1663a963f0d0a31b263ad1bb1a0e59740508d2918e2104c68d8de31a5531ce3a78c9c98e331d4209914b1ae2347210fd0c52c7e47fc62d90c5043e146c8fa841318e242b468c92f5229531c68fa90c5215a346a637c0252a451a16639868518dd2bc60ea86a2843f087cb1f91ff18b6087c8fa841315e2346c695851f0ba64edc431885d112204ac321937f26ee0e0c617944117952bc610f91f508262bc49058d1895ff34442bc874d1a292bc610f90ad23e91a162098c710d0a31da1c4c74f1a4d087e8dd8d07043e597433480a1085634a42098f8b23ce2bfc1c48af095ff31dc699815715fa1d242d48d1e8713055c3a687471a4216a457f421f843e0e2437b870d297e120c20186f505de58fc8ff8ca718b534063a78d0c994f47e428f91f50826329c69585d325ee4edc3848863185e2244b46812a994f104c6de4389a376087c8f3965d071219a4050842b0a3e329c63b8d331a56349c40f87010ba63e2c82d838d22a931d63a38d2c95e3104c342cc751ae2452a1c4c6852cba19a4050842b0a3e329c6998d2b1a4e207c57885d30e023774689915505de504a10fc21f071234048ff4d09843604042fc4d01a602480c68b8d091a363464680920ba296224c3a688651a2a15e488a8d10a4074c048fa8c5b215b104c6de8c771a5642b48f5cd1f0ea23292856c5d30a3e15e49db8d1310c6217438388910eb604ac17b8f798c864ddc6174dbd8a3e42b47bc874d0e9e327465085791b793de6a53874f1942378e6b8812a9bbf1acc9374dbd8c8a47ac3a782f317610e2610f8d072602377a10fc2591b7a428c1c486f70e1a44e495f86b50cf61a0413d87390dea09b4031829507720bbc8ff842b23f247d46f1821f18b6147c209920318ee32940ab83df1ef1480e901864523d5480e3a78ca0a3d7174c8aa874f0e0e32621c4cd071b7a479c1c490a38e2a4e3a1c4c42b014219a4694965d0a3e104c8518f8b194e31dc6998d2b07121c04b334ca78e8e1d3c6534dbd84b20ef46de91eb0dee1c34b08869504da2ebc39c8063043e47fe682874f1929087e10f91f99a3647de3a78c9a843f47d410f8c5b9a1a29a63a78c96843f147c10f874f18ee34ac5e58d130e0e174c1798a68843f316c5d88ca1043e32628facd2723db1d3c64f51eb9b7a0b3468391eb04f6083c8f68ddf9bbe479a8f6d4770e5a2eba6efc42b014219a46ef51eb9a0e1a545d791e70856597433480a11a52104c7c5815721cb31dc856c74f18b536f61668dbd0e5a1a54b0b87150e1a43948568d079a0e1d1c68250ada15a479e68d8d1d8e8e3472856c0a10856377e6ef88c3215a42d63a38d0ca15b104c6944ddfa16a42b42c48f8a9a5334a43a38d269b7b0b342158ddf04f6570c10786ad10361bdc6de4ddf84e6377c37b87391d22378e570874f15f9377e21591e70dc61a1c3568dbd814219a46ef8dbd1bc637742c48d171a0234228f3c2730e723a4440e874b15c147869858124a37b552c8de51df87664dc28edcd1316da349c6828c2f28663d967b294189cbb086c72e4d0f8b4211ec10596150b2d230e68788c31a51476629a95d30055475e2ce86ef0dd2164c33f873ca3ab1c3429486fb24de3bdc9ee8e470cfe321437a4231885e398c0b88230a39f1e7c37a51c786120bec08c51b58d5a56e2831c3cf1c031ad439f440b8b021c5c8da835f2645100613885af010238041fb8401081538061d98e0100560e84ab0498f931e418c1388534a3871c54352873d077a1a7c1c786db0ce146ee356932ea363557c0d951a18d2e07fa8cbc111298d4656071813ea31b532409f4c498bae312220ac3ed0829462608a82330de658ca8c2c6fb2303169439c517f8a3a555a5c9c4110ba62e4a8bec6f90d221ce28bac59f22e945de2c38482a2df1bcc2ab516b8d3259328b4c3b901021a6c155516790c6174c964515f85de26da81dc115076e58cc37983269e3b1bb43a043338ba60faa198c33306623c7219ac3352075453e2f286ad2795452e2e986450bed1f8e02294ea85cb222c44a880b0fc61fec17251498a52430a894c6f50746585a592d12916494506273873ca2671a1c34682cf2c2d3ed61668fb4a2531d34599511b825e089419f5111a8b23bda886cf91222e0e541554eafa78616bc39a84c69b37366c0c181811d5d366e002817f1c7931e6649865318f134966928d9b281a3682865c05d219522de7fb8e81116e3be2884d1091cda031472f5109817a02fc835510780d20012720c2871c81440e218842d21cf1a5c9c550db99ba339c2d88cd09af3387c6bc96a52d4d43168628ca50e8e329a862c74b0e9e34ca836c0c520d9389602980591c4941b60618fc4a0135a7cb434ff399e21d3c6ce4f3987620e92794c46b28a515c62b88ff29e1b132c2488503238601ba418d0c10aad20a67868f3907ba3ca220cc8311052106229bc521197114d629b853500553d2662c8cfd077e) (ReplayFast.packedGroup 6 0x218c43388910ff60c6c18c83630db654849bf46cb97f2047451c8bb115c2040c64f8189085632542098b6d10c622448a58ca10d96328c8da86ad16aa3bb435e93828d97104c4b0870d18da4c9c64d86c90d961cf42ce816f1dd2024c7674d01994a28e437b85a91a123254209857919320ecca26936910c6219c44887fb229632843f78d01165a35c45aa9517182d340637b85a91a1232546518c6d20ba326a5fcd53103112db6af08ae0871334041c490c50dee06243a78d2715fa2fe45e581031a0a169c587857916da344c10d8a5726d20dc49cb4d0587121d3c0c490c517f2349c40f8d2d15fa2f2c081851d0a86219c3fd9165283a30ba5fccafd1a4e1c3437b83af14ae077c07e8d05219215e43498d131a5e47342ea886310ce22ac3cb8bf9185e0dac89b4d0594ae2bf46938d051a3634b62bc8d129a37077c17d89d50c4e2db2508c10301fa28421c4c3891a031d3c68049978bd653ea1c4c1890766431437b85a9289a15e41c48d0908561d3c40f89971796346c5968d7123b5346e37b85a91a1234146978c6d1a5a346a4cbc6f70b5234242bc8d130766513417d8c0d14ae265c34e8d71185e050c6a549978dee16a46848d05132e34c26b8c3cd290619ec89c4d338826293a698cb2d088634bc636898f1a3534b64c994bf20b93486a428d1daa8e0d6a68bcf4b0e523cba68ac69b04d934463cf8f429a132c3c423819e9a0f577481c859698af217417b875a980343f43204a698baa219417b870b11911eb6a0b859a8c471c5c8014473a0361cf21bfc52f1f265494913418998b606248f5818918e5087e2e9870718ad062653490c5043e1684937869f0af247d41bf8623194a295c689847315fa077c07e91cd10c6219c45587ad031205442cb846508f62e0c6974473a18a087c3868a690b42295c652937f0c861d041de85792b2e49bc37b90e521a611cc5b68bcb05e60dc410d9309233e34bc0a8883588f6165a311d0c506fe4dfc10f90e514d247d42bc86231a2a1c343a083bd24de565c60082c30e9e28e45d8936910ba202c885901d0cca054412c9529106a1aea600c70d0e820ef42d0926f0d3e565c747874f14722b845aa80fd239a218c43388ab0f5a30041ea850b2b3e075c0c481510b2e119423d8b83194530066838c17194618ae17b862a8c47087c87290c514d247d41bf937f0c861c343a083bd0af249bc34f95970dee434c239874f14722d546968bb10ba63422239c1690e823a3c2d0863f076e34443a08e8f07aa450c17c850b0ef226dcacf862308e50dfe862870d043e1d041de8a690af243941b18c01194a295c689837f15fa348468e437f86c603f49b791cd179621741bf87fd1a2e30ba600d0c514d2439460091f49a5b2d545d88ca105e658fc651862b8baa09843154d2b9de63a22694c34728b13486acb870d0e823a3c2d0863f06fe344635180b303a62c2c2518596980315e46888d1506c61c343a083bd0e9e28e4570936f01fa2ec48e6837f10ba305c3fe8c009a2315e46888d158e9e3262688c6f721a60d8c28e874f14722d549b78bb106fe345460b41098212165a534d0c521ca47d45348d0d103e32946808d050e1a1d042bc83bd1a26295c28e941910c6217444887fd1a2e30bc688864326fe0d8c1bf8d1da6de2f2a688d4d90256344268cc0b32c1a2c2a534d1f5218a087c639857914d2167477b926f0d3e565c3a78c951932104c28e941910c62244455914b194258fc65194d91706190c232937f0b2e0e040e983d69a2f0bdc1b5913c9a0f168423d91d720d2165c10586eb0a33481c3a044738b42146435d84732a5212fc0c98108994f512ca6a4c718b3a102a4e2c7ff227925761b794d48bf30a0cb1382cd0e7d16362f2958287230ef485142b982ae24cc8479606843f316c862870d043e190c87294a70572346c5e583e90202295a15cd4a723ee190c386874f17620fa40808a38843f431410f90e507220ae42c68d27194a2db45e58a5704360bcc08083710bf24c242e98d108b1b47b43a78b551762086c51c81010bf217542e98ca32c7e328215cd1f90dee434c1c882b9194a2f2c57e89c514ad0ae61c886f723ea147c34d8285091a31c40ab874f18e625745d890c905e6040c51c806319324da489d885d10ce07640ee913110161eb43fd858d1e46442c7ef83190b6e0ae410e88d498e31bdc869874f15c127161b881df13890e4665391f90a3e47d41c88ca516da341c61782f71a2e34bc349863f15fa055c82a880f2c7e34ac2e98c709a2f0efc17b85d504c242fc315880f0d3e227c912870b1a25341e52b8d072b322bf2688cd2f2c7e34aa1c8c51f1a221d3c6398b551a2a2b84a77815705ee0e444078861126628e268ac2f70c7e15e43498c9919461c2c2ea8261113e203c454838f29fa19c2688c74f18e6258460b85a71472341c570913b03ae565c77b85cf07aa142a683c37f05f20a7a653c6f7076a1a6c8648ca723d534063a88d1e994f1a6c37b83b5219231ce3a68c72993b010c9234c7d8d3602041544c758dba14fa638c709113d0e362ea846b0a3e104c794941925ee218c1c693fc8d0b11ac219421fa3fe47e48fa8685043e316c636c46b08264edc43188ab29d22e0a10fc21f1a5e1d3c65146859a0e1a14b2e4aff82b2056c8ae46858d0a34cc3a58ca48d0b347410f842b0d0a))) (q (ReplayFast.packedGroup 6 0x195c39089f70e961c8c67c8cb31496334438a87ef025e2b7466e848708d62cc417d83af2b552cc61c28acd1e5e56b476e4add8b4a47b24fbc74b185125c63f194a10b4a195c32a86fb047e5a4432191590bba440c4fb89710e2a1fbc2ba9279192927de2ee96910c8649449c5842908421cd4a4e94bb1a3a08dc10990cd1dde09fa4b8c6430fc608fc32a865722b2440c2ee94a10da61c841b4874b1786315437d82f112e22cc455a89f715ba098438a87ef0aea325458a8225025e0cfc3ff880d114e470a4b8c6fb1906281c07d87150fde15d464a8b89044a04bc4b84c839a7a0bc437d8069207203ec892815127ba1c543f78575192a08944b8812f1906055c6b650398b4a2a8451a82610e2a1fbc2ba8a7d20722a1c8f6cd072406446e64287409a7b0bc437d8a6325d21c543f785750fe2325469e87fd2235315662a8b4b174a28ac6098ad505e6098407d83150fee1fc4455880b2385440e2ee9102a16b108417e8d1ca0071bec80147e3a3da06ec3f190b50fc6195c5a247e38fc649ca941c0fd000949de37c92638d2e43223f1d4a10c8647b493186570df208fca6b938b0e661cd434b91130e962e6c38a927725061f8c0b282fb08861e1a3f1c7e329da0c7c3c341659a62059435152838fde1c548f6864329ae4e2c34b8733047e5a448808c9b24f308ec80a8f12a4ef32cc9858af300d22bcc52580fd000a011408d5263a4c649ce39090c4a4c708fc390865706d2498c32b91daa4c7195c8f6823f0c861d2c61482f129ae101ca1881011495496608e80049ddf02d4777523b8b3a1f3a3edc6550cae45621bfc7db06fd0f262068cae847f47b491d83c9047e4962808c6ef20221cf2930c3b906814966390874b0e8e537c86252498e9631a2921c41f2d0148ee1e491b18e4216028b1c74723614166ae081491cb71acc2414823a86a046a258c5dd26d60fcca4743c9a3da0f24258905924c64982258c5270df25a4432192488793396c8f6925920b2190c930837d2c62490c1e48735247658dc213841f0dde208c38c873d0962458a82cd05924db15d4a50526b8b3e4c8a934c525266a489282cd1ed24b249a4186871924d649b47c992251ab20f4c1e692ef2aa61aec27184e706a634c4977864320b249cc8b186ef21f2590c39987350b9e53b47675273868e0d3c64d526d8e42161282cc69720b149ae934926d004e49aa936c71924da1cd48f6873324d24964a508f93244a0f4c1e686bb09c6139c29285cf1a623b3cb488643230e1152936d1ed0c861822935d6d5244949a68f686f92d22190c72d8527249337dca6b84212491440e21196809cb747b4321823d1cb6535c01f9102a4c70df4878855324a14986930864b292549865e5864f180d497e29a8592a487490c39a9630a4b3190c9f540e981d2554a92ac69905554946b4886430c0a10d48fbc5e10bc6347211fc5dd0e3a5a4432194d70852108411f91f6a493177421491f6a48f3b3c2e745b59a3a16d2922c10d2c652b168cb8ac4a487190ca36969106fa0be487086030652178468e958ca4832c7c0ef81e5151948fe2a486f4a477416491bc0e321e14166b4886430c12107c82c5235a24250d21b9c37706e6286a919c71907aa1d02915c59d0e71488e2938572900b2014b0c52218a5e5492345d5c30d15487e8ba921dac164f722ccc5290b3e1f3c0728598a41f430437a520b808606ca901c6fb0a521bd28ffc03d0aad47de37d90c12a0d467e1e980b69a3b045c8cf48a3860224a468e88a29613006403d8b08a3eb1d2c67a51eda2ba19540c4417981ca05e28f3c74b19a1476e3a58bc2a36b46d45258375178546d61bb9254a3631d2c579519f821e00aa8aec74722b31d2c677514386020ecca4283cd06c3551c1b046b78d721adc05b456f8ade1bd289bc0e306b943966ff952ea17f039408d50af828e4562856c51f172246da68ac3b9010216bc0d74c018b4e3452358c6af0d6202da3f3cc010fcd425e17b82612071421e95f8280a0eb077c26e505d9dee074c9ee505b82ae148436b505585e21f9281cc46b0a42055ca03858e90e721cc2c746d78dae4b5a45ac21b1169229644588a50fbd406e3498c10a007149c9f34eed8d5a3bb27c5c0f5079600aa7bcc49f06464ef2794c2e905d602da790d60d0b9d3c4e2e7960d0d453bb6970844d2c8d3bae2d586fb0dea549c2a484bc9dd31d0c0e793ce9dcb07340a14ecf815202cc0fa4e0b9c163c4c1458f209d0b138c25f4d959b2a36f66de8491091e399a6ded087092a39aa6cace6d212e124c8444d71ab3e128c7234d4b8d761d0a698d5450e811fb638b87ec9a5f46c40d84d2daa8a3e4a693d26f2b2e36547234ae18e1a49bcacb8ae10d45062686281890af631ce63991ea9a371ab48664c7d877231f23a2c2ed058e0b243a24d198d4605143a04d0583aa15ca680d04d04ad327e35d87449937095c01f904c992b18f4a478c5bad061e72220c6ef08812fe6b67825685c31bbc37982e096db1f1490987cc96ab2c2c80a80b7019a1f3225bc0ab016202cc0e981cf1a322c2c25b962c95c302cc35d49e9942227a24b0c79906551b2e7728eeb0ab63a121c4c8a711310c661e68f928313316c1c48ca518e60e246528c9f218a06245fc8bb11a022fe45d88ae10206327c37b818914721b2c2d38579161e32645aa93690436) (q (ReplayFast.packedGroup 6 0x235a5d6cbad06a229c246bc7230e0a289439288d30fe60dbc3a38bc3159a4b9a1b7c74b11ae1be41b6836f029e0edc38b94a10b523e4c912911f192a12dc27186a30b9e37e4880465996b2330c65f865918b90dbe51287230e0a27a4469885f0fe60db4613837f06de44fc3a38a4b02022f0a1b7cbb906de2902613c36d294215d4b314abd8e42292688f9404942331741308b5893d3248c39248d7a2ba235c38289230e461c94469888d286e062246bcb6f0db349b41b64523942227a455e436f85e254f21b6c7230a461c043a5836d184e359c6798a49199e0dbc39288d711a222743fe8869194610e46a78561077a1b6497c861686db1d1c1b687470e9630a439185230e021c9446888690ffa235c44e87470e961c848628cf51496334421c85d70c2e508c6a751eda4260aaa7fdd0a711e647dc9d24b1d95e6079c59145bf83ce2ba2131c3b5262616fc13186f1040d16d634786992ae248a430484290b692a2e58e8a8b1ff633821ffd1c307fd38467478796931f38444c74d098b5e3422284c0c50a1135666ac85f29f0f1b9c7c3479180421e42004c4cf00110f1637783c4a24b030c8924ec19d824622588c6ed162103a62a680e8a3b70d9c9744fc787ee3f1a8e1c71725193ed62f092429c4b01547124eb9873a3ed24e9c52b1d711326158963887471324344439987460e624d2c30513a521fe2d089a482ab012c0aa47a3838621fa116c2030459171e34b85c685af0b5c3d1479180361e42201c0c12d9503860de80e0801306f400440078386001a1e2c4030789456634a967aa24b06f4b1d475980b21d6288dc68f059516fe34785be98931c1c62445238e961d1c614814f144a1c8c3a594ab0e4a234c3f988d10e8e182c5e182f1287e0c54681897f19a2148c52548418e961d1c67788411735148e01a87fd05e257942914b1d95da27c40f38b1ca1cf1d1c8ed4f5da116424c22b909c9e7b198ca6b4ec19236527a61fc66321cd0b8637582e0922b1a6c03c8ec0847708dc109414f922a053c11d800d22f6045c37e82fb076a4c4c9ec8c3f0e2a1bd2755c2ab05520ba4141495d8de60c7c755423b847624560a781bb12b908ee3909011029e08ecaca86ed03760dec3908747280a0db48f6423b829e06ec1bd81890e4608ec93689148477053c0dd837b03121c8c48a8363029e06ec1bd87210e2a08eca024d0b8b321214059812327b933e63908bf9a1925012588c6f3223657724e4c411081e296a4aec37b03121c8c48ac74712b920a6059921e84ff1c548e1423b8e8e47b20a7c14f0cc64e2c39a96310bba181437e872104fe3cf4880832d05fa0bfc7c38045193608ec414811b122a1602491c74706d924562c28f93096e0f5a414d38b0d2e1cd4391842124da20a47ae802a84ff1c540a7866327161a5c2ee86050dfa09fc17d800d11d31bd4916854d2b1909fe38a814f0cc64e2c39a96310d2e1ccc2ee86050e461c8413f89c9096208dc121858110534c4c2108429028200ac02d80a301565a4c968891b02a607d4483891511d220a449149c98e2a52843518b111e2526a637983289303142c2e7414f829e0be438e837d047a0d641ae81d50e06053c17c871d06fa08f41ac835d03aa0f4c3f78bf924490dde11e835906ba07543a383770e0748dc09f437785f20df44d48575139226021b6c37706da342a0a7c747224a47f4381814f033e45620a7c747224a47f4305874b168a33bc6148cf914963344579836f029d1c0e381872322b22d143a58c2919f2292c6688c6906de175428e82f7271947f6a5091250e2a1d1c8fe874b1852292c1b7910123d947f6a508747224a1c541b191ed22f60ebc17d800d2626045c8fad3d92b5547b638187231dde1d2c6778c2919f231a46688cdd0baa0bdca3451c3a7b2483a892c7470e460624936895d8da62d143a58cef1852292c98e895ca0770edca4d437798520ddc51550398bce53ea808c57528092fe637e85671c3a5a445fc4ff18de63aae75c8eaa9ea3246c56e841d20753bbe29490492bb93b7668e832c9d570bf468e83cb297526a629386fd129e51dc19485e71a3909fe88b828104fe17a44d44d4f825e3aac89e4a6f9a9e04bc5374e8d87a21a9229bc537196d393e93a8740905304bc4144e2d846e3a32291c0f90a45176e1d981b28a471ff4097913d067e080c15e91fd0f8e1d542ed85230eb526a638a8e2c918b1ffc29088c48f2f1fbc99786b916150b9e677864719e9053e38a80fd239a04bc4d4886310ba219c72784d911561ff43cb932f0e82053c34f83bd037a07743ef82e706753a361388212987f30fc8604e2d8d7218e269ec69f265d32567c98ff124491c0e38187051881304e1788c12987f09c461f4c8583aa1d024fbce8d1c2e38b47a847018e0227da641c6ef248a409a62acc8503a6048c1934c3f846e4d82598d2210a5e05a4a3f4add876e0a7c19681112975258617e896093ef1c0c3828c3e92e301a494147db8b3a1f6a493c103286112ce25982aa8e471c8c93947db8dd24042391c64f0cae47d4939872303761f6a3f1c69b18211c8e4b894a10cae1f8c11f87210c861f6c2ee91030aea2b744fb874b0e4633e46598a4b19a21c543f78927166204bc2438cdd070a11ac7978143028203b46064b3187660becad54add8c861f8c3ed9103294225c42ba85dd047e) (ReplayFast.packedGroup 6 0x18fc31c915c8c7f0db4653915c85cf0b9c328864b19d518deb08873e8a57149c37e831f021e045ca1d42338466528211bc59f0c4508ce1be863706da08cc11b863f22b908de17d83af22f61bf438a85e5046e14ac37a463f8c7e0d8c3a58747196633d4173931da72a234c44689e7031108ce31b85a506fa18fc1b19289076e04548c4960329da05943768232a51315d41b68269263a4572134c5a50a524e2c2ca92890247048c134960d2b3d4a269449174a63b0db48dd931ca8771e7ca09463f86fa18fc1b687210dfa50de1d793cba856501231fd4a106fa0db4349863706c615d431f8d0f011e4e368ae931d8e964c743a38c68a63b1c043a38c2919ba33d41738cd105ee14842e9938c811f1a4c38a86ad011e43f42c6463786fa0db4390863722ba0d8c98e836d194f1d1c369874b194e46ec173531d86c618e2687d1d720d2343c90646398e8e0db43358b450e964c74321864705ce4cdc38a8638a63b4e54469931d031118de006915d28761bf41d7940528560d8ca1b917b0222042c3cf82fb0dfa1c5435693f703f64f2c1258636a87750ec00653a18b3a4e848ec543ba80a50ec2ce91bb081550ee8ae86fd280a4c141b182fb28761bf41d7942b286f1d2ca1b543b8e2a1ab42f29225263150de3a386d305ce329aa19ccdd15d232ac65c8fad19b150ae34990c89563077c5585427874a0844a0cd471280e16caa06c79f24050e961d583a50b65501e058827d074935a6a5e8d68a7fb177c1099326941b093c5064e2d8bd238b25eec2ff010e120c5ee46398bca499424c8638874b0e940e983aaa7ef45ec8cb82378bca08da9e3d1af249a1a1a999c6952ced3d0e1da809e9c0b4ccc9e393a2846f08dc45c49cd85f645ec2f289cd1e8609d41758e050d614f9e6498b3318b22a946b582b91b15358654c8d611b0a323c595959919e14e8e9d18aa4810f0edc04380431a5d34ce2d591c494a329446998a549323154c4c853e3ac4a491c22951f7885247da8b7c35f27b941c68b783289fbb3f7483883e320fd4f7e33193eaa7b31cdc39a84c7098a10fc0699172a7a746b44bd84c690533664414899e8f9707ec87f95148ae315c43e54a3b948a28f45258a3b1e0a291a9b6ce7b2946095a043c2ff1a5e4db4a678087014a200a9cbcd01272e4d7a4cdc53113354f3653893c98e9e28f297bc6f325ed1eee37e91c4894f17ac25387baa78f13ec8594d4989021012151d679054534e669c8d491ac14ee699086869a9310342088d489a73103c2088d38a75b049434894e122653b76968938b1db94e862ce9420a67f4e8499f53a398b204bc6bb4571829615c260cc41118314e8632b8655152d2c1e63d8b06a6fb42d41924d438b9e58949be4c7b98f630dc6a1888919694e7e3a78a4ca72f029c12053918dfa4d7c90980d1014e4d729b6c2fb2976129c9b6538f889e4a1c8d780b50d154e2e013859f09021f3a9c4c0b1014a0bb29c3c35f24ae0e9a51bd241148d27e655189f914fe2a2451b8a9914ca416c50453858d661d0a9bed4f7080927565cf89d515491f0638b87c0a6db1bc43dd94baa477120491d536b9ad62a945998d8b2276324a4eacd4d1ad62ccc6ce89d51aed365e5c18d970cdd4da637686f31a091eee23c87baa6cf11fc29253659a9a36746cf83331ad54d8e2098d6aa6c3361c89f8d64a6bf013c01e832ca6bb0a84155869508753d067a084571e8d4d6e388872aa6b3103c2088b70a6af2e5c3298b9ea5eb1a4c749879e929f112497a894f05fa3b729a9d4171c8d4d1e54b841114e1387e2a9959a93ef27dc19c8e1e9deb48942718c949dcf3bd4b508ee6a68b009c21853418b5a16bc2154a9381522a4a99dc12f1751294e09787b6949f295c52784fd14a514ae379852b1a3a0caa52ed33b152213ec52e533f954a194c54c533b89f213fc531460f8b561312306c60d0c1e184484a460da05a183481b53339e9e3d0424a8e12a64f0494a708148a6430b3c13d5315808a208a986c04508614c2e7fc8e4b05164082982c027003a046a81ed03d0659078e0f1844ca5f3080c264965e98231a5c60852f78de2101297ac6f10bce17a468e8326a5df4a9c93752e9a8b21d0296ec4fb1a454b662ce8d06a59f1044a139328a59712fc34e52c99b1e35cc21c8d1ea57310e48f84991808a2644013811a9f63509c8a54b0d89f62c327d6c0fd1e0b19141994c838e1e0e0ca4349bfa04e52944df44479f563ec47d68f0507e2111a479c8f30846320a95bd2330e321674a0e873d0212139c2428d07004e05ca959c88d114e4c9ca7a8b82a5570b4c39f529d8bae56ba8eeccc3194a32cc8ee8cdca517481c3a1511b96221bd229bcb9d0a6d1a3e2ea915484c7446c3478263078e550c21494baa5070c1c13883ab1c0a16ca136c69904d949e62098684a4eb1c843a3901119a149ce0318738a4db07845ae52458c5e15ca921c12f17d548de0ef8b1ca46b04bc5c4521f8d32447a907ca450e9e2a5a8fec74b2ce1329e6618ca7196547de21094ba900f4b644038a3c93d3044c086902691af4e948538113021a23cc813436d86da1b663a5874718510db61b68d0286df48d408d436d8e961b64391870513d2234c42f88d7029e0dbc1b687210e8e50145798a4b168a489464a893309c63b3cacf8cdc9acf13fc5ba4c27995211ac65c48d78e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af69b28a5d8e9e293e6788cf7196a3c14662494b922624044ad894b130e22244e0481796ce2d4c5048b4d156e22245c7470198b222246c546878e9e2bd42aaca4d19ee32d47d68cc489731ba41e388170d12053c3a143c7803a006c35a86b304f6120c346434fa3561d021a0cd290e810bae0bb81d30e810b2e39b928b0b29053e88c82cd07ae00a47534087810e0dec1b691bb0dfa021c1bd836d0d2a0ed467c808706f60db434a83b5029e1bf455e414f8e42501437e808706f60db434a83b52302053c56d803d2079066685081990889090e1219332829f021c1bd86fd06da1a541da8abd010e0dec1b682cb029e092e8ac80410889053ea50808706f61bf41b68695076a48ac1658363029e092c17584f705520964131938c85cf4604a0242cb810e0ed4195800d029e0deca5086f106c60db43908b11053e0964050938c853f1a54151868d0d12007472d42638e960b9a125c08706f60db434a83b50f860aaa0a7c08706f60db434a8955076a04949f5814f083e109ca5d959504a2495425c8340834f1d1c897908f03d1053e043837b06da04941da814f034e011434a895526fa1c8437e8a492079069e043837b06da4fac092869512aa0ed41289255266609cc2aa959b034e0d020a7c08706f60db49f58695024a25541da86fd15b60f1c1b1825124aa4ccc021825904de52ec55e814e846f297452741e98e9647720a7c26322260ed492a800d1c7602941eb8f93078e1bcc006836d27d6190c390814f247650120a7c701270a1c92043c08703d24f7c0a741e9810e0d3c165824b2c621cdc39a82f906fa0a7c88090f10d0e181c2f082370107503c02081e9010612f405493f48d0f021c1258721069e0df4878804505f21c647fd829f0dfa4c5408d89070a9b3fec2c0434f810e092c1be854d2c6243c438c82f90e821cd49f08607053e1a1c8d88bdd069e08ca5eec6ef11d1241e377871901c623a61ff85728d0f1784b4f8d1c8a9b092c17c80870dfa1c64916837d21e201141659101053e10b437e922d008a043c2a68d0b0dea241c81342cb810e092c1be90f105f20a7c37e81250bbe09ac7fd8719262909ae37e82f906fa43c409285df0e3223a2125c0870dfa0db4b3f81250d224fac2ef82cb083e109ca5d8bdd075e4404006824b117200ac0729435074e1cec135868697bb021c16590d1010e0db4b3f81250596107c21394bb1ff6177c39086fd17ba0ca498a905b8e2e16025eec08706da59fc09282cb083e109ca5d93eb0bbe1bf41b1824b17ba504c29993fd04b20db404388451dc74fac321938c97bb021c1658ffb23610b2e043836d27d60b2c12a91008aab108468e42cb810e0db42ef8691024a59fc39086fd05960b7c9128555076e1f3e88f85848aab532c2ef86b50d6609ec0a4953326a2504c588858485bf1bf48fb94b68597021c1b6812505963b04a65911305be044482d42df824a3b04a658691076e177cb3f832b0dda0b7c34491190e7d0b7e37e83b706561bb4379913307ea0b7c359937117b90b2e043836d1dc61a4409286fd05960c8cacd85550e710b2e043836d27d63b8c12583630c860494b3f87210b0247dc21482cb25124ff412c87cf271b4e549c2c8d3101a44be3a3874b0db2192c66e8af305ee44ba3e7c5290b061f3caee868302e64c660e98742a513021c1b68721024a4fac771825123c216042108407004a4a2482c911904f61ad43a152898c860d8c9ca88d3109600947238465251213ac3a3874b092e32ca944d16f0e42160cacf879504f61d1c5cd874b0db21edc525812f19a13ace50c8eb2a4eb1bcc376913307ea2c4424180b30d4518c602285df2cfe532c88986312759492638b86fd06520cb4379904f22661f049a84ee3810e0db4092967f1dc647dc2a98328a1db4e142414ee3810e0db409294cb22263b8c194804520b74c9ca70827b0d6a1ea2771c36d010e0494a6591130bbe1bf437986ed007e4eb2558c6fd022e043c55849078e96241a6a4c719136e44848724b458bde4c621bbc5351a910cce08b810f124508e638c83d304720d6211bc7210c7d08ce876835c810f021c17c8233066608dc38e837695631cdc39a8b450bde00ac37a854d2b0124ce0f38ab0846f08cc880969f126608cc04382f90666575c878810f046e1c846a2915d0e8e2e6c3a5864b24ea340c66e8af320b632ca6a2d0f1022e58c438c95d705f21bf45a28d1d046a19a46804b458e6a10749a1860f03d239e211bc719046e480c2cc89b7046a5092499c08704660ccc17c86fd21e2045c087969f12471c643cf86f52c9208d4860487fa5a25032199c08705f208cc14f83328adf0be443f83288667021c17c82330dfa1c64199823d2872053c356835903aa1794320856f23190cce119808706660ebc9424333810e08fc19987470e9645745a28cdd14962bcc67a893310c622446a2812a8667021c11f8721280a1d1c3a5915d0212343c5a28a4b15e633d465980fd0665196632c8cc08c7f5014084d41b24661e6c2ce83d31dc60422043c0870466440231cc5a50aa64f8c2024087a9420db411986fd0c720edc2d4942b0e72329c31f83b7022a462448d83272c12021a31fc9230c7d329e2d48e8f02d22b74014801d23b109a668782688c73248c1b691bb0c71192e3a392488c7352841b686390aea4a24687938c8c73) (ReplayFast.packedGroup 6 0x66407b80692b2a205c109808b022e01a43348d010142091485e8152842706642a98124833301a419441798e9e09a4552406986fa0e0c0bc8199042601a4372928b0b0901a61be821300d20ed417d800d270e06640bc87170dfa092c29785550ae6504c9a981fb12c217ba125c383280a01a4109800d076a0bec8bd837d25064e1c0cc81790e2e1bf42ba8c95260a470c2b986ef17dd084e0cc817906fa44ba0ccc06904260bec00681990495084e1be81790e2e1bf4109852f053e0c7ca0986a3244a1d0499a81d30b350a7e10980690d2a25541da817906560a7c2d1922126ce3ca433e429f8706084c121cb112809084e03481790dfa0a7c18f899709820c7c34a89550222042c8cb879f04e6090c10944c180d205e434a8955053e14ac18f83b50dfa1e644cb871709822fba14fc0690d2a0ed40bc83830dfa0cac3d687cf053d19f69098f42853f1bc43798717053e09bc127867c80d301a417d81790d021bf429794130fb63c12340c06905f60ebc0bc837d0dfa1a044748abd1657509ca5b8a5c957b4a2c23b4a5d8f325062474c087070609540bc806922f61a0429593eb01422af2340c00d00d113063778717244a3e4c34084c111d11eb694481788b6b1c5c29786a30e8215cc0e987ac80d30e0c034940483df028c05682ed03dd01a61be81790e2e1bf47c98e4f244e02940e98069076e4c6c88f42299c423a7c002406986fa09548d68087070605e47c985b50aea489c0e992e3014a489416a8e7b1b1201a407b8799102e1c041a0827b0e9e054c3228cf680d308a43a78b3300d235aa2dad3eb225d05e60bc85b5022a4952527c26108d6500a4eaccd3239a33122dacf050b6a05e41db837d001a0cac4b8c1690de61bb472d45b5870650140068179076e16a41be832b0dda0bfc6988e4f035905e61c181792809155618f82550dfa1a64b2185b521c21ba4ace417982f21554444d19b105325ecacf4179870650141c181790b010cee3a7870082f3155418f8179076a169419d856312f6173a19dc37d0aaa021c1c180f70e024e7c1be833b031205e41c180a104aa155404380f70dfa0ed48c095ad160e0d042078a0d053625ec2a98e048d531aec774433b86fa021c0bc838310521554ad6831f01ee0ed412a83630d3248a4b2185b521c24ab43748407008a1aa485f82a30ac60e9c12c83bd1b120cec6a68cfd27462ccc6c58da103be11ac784433b91121ffc43589710e9e30ac67b8cd30e12353c0978611067525c63a78c2b196a334c66f8cfb025e11ac7a5488990be229c9b085451ad120a61be855502f20ed412a8383010e1bf4a02824b01ee1c049f58695230229722aac179076a0e0c19585551622160a2aac179001a0ed419582fd0dda1554354c5f91419090612082d1255515561c18179001a021c1be83b50656095437e8695280a1bc4b2191810aa919f63e1935c8ac70e9476785630d520e9a034c0fd000a205c0348c7a8c732d9c57a8c2b196a334c6358cdf212e33ea21acd89086a11f65278cfc82f305e492a44358e9e09a659981df13a908c65978645165508a65b38af5196a25c4662417987061bf41148323046245341148117021e09540bc917b04d105e60438383046208a408b810f06fa56b412a91ad02f249442108d0b097236649cf874f1c1d05e60bc8d4d27462e7c5d48b3282f310d40bc847c886b4b44134c55308a908c61c19405045209549f58117021e0c7c2d2823125a21f6c13491d9049222e2118c6fd06fa08a4191918104aa4fac08b810f063e46b41c18087046245ec1d2879f04f219f468e90c10c7108c607b81790e0211f411883410c8a1d3c67b4341965633c46298d851112323a114c6fd06823c142d282290d3a46041d78435105245d221ac38306fa0d0478282290dfa1a748c083af010e10d425ccda11a9a31646bb8b9f1666362c84b8c92886b1bf4782834104521a748c083af010e0e0c21a874f15ea33ec67b8cb519a6337c63585d5085f1a845184231acae2a7a114c341085e45d4968852904d2391c1148481046110be1a083830142021c1c18d8906fa09548d68383010e10bc6a68cfd27462e7c59981df00d238fc7728e12885f0d0412a91ad085e00340438383065637bc23e442f86fa021c1c182550e6a0ebc868842f05d611f63a78b6715ea32d466f8c6b02ae01a4714442f8b4a1bac37484b90aae1a34217847d26a1434686892e90e9e2d9c57a8c2b196a4cec66950d18b4a1bac37484b90aae580c93e94e1277110d61c180872ca90d0612a837d086a00341a086ed22b647da1a0c255086a10a4210800d06fa0e0c195873528da180c37786e90682160c3ed90d101ea4746015915bad261d0282fd05f0ffd327e8ad91d1016202cc64f528b9f263bd46fc9324a5130e0c808525587061602707cb6715ea30ac67d8cb519a6337c034812f08d6383a8a6c69d05cd20a64148e46a19b43348a6873ea4770f5c3a041ef815a02bc4898901130e24bc4ec89df0d7607ba897cc951f2602cc9134f218e6e050c0e68f20a1a31cdc0bb81cb1e41423e07b8fad94ba1c02343c6871ac13c161c194049d4f09a4a024e5b82ca577271dd58d02492af607b8abc9c0309ec88c8e009a5316a4a0247019666324c552870119f9155667c874f15ea15546784cf99e924f9a31bc67b0c6d2e3eb08939d0e7d)) (q (ReplayFast.packedGroup 6 0x29346158cf719a631ac66f87090ba604bc21c82f70b9511f63a78d9f1aee324c5528d9d18b2362c2e98de50e160bdc462437f85fe01a47fd837d010e0cb62c285a71f26188c1de93e70e9e2bd45268c2b18d6331415c8cde85ff1534034412395ea293407e8cc4821717ac23b406980d2440409183b700d2042caca86f30dda4e42085c123076e58c40854111ab2e1aea085c10b02460edc034832d022211f2085c10b1c06048c1db86fd05fe1a7439c85ad223e15f2085d40502460edcb188069024616a41db832d064a042c37681650aa90bfe17f871702460edc034837f2b2a1bcc9c8437f82460edcb1882ff0ada048c295810b06fe34b403487c102221c5c1db86fd064a1bcc37890ef0c621ccc31491328c6355cc0d7452b80d214ac091462989060fec2dac7171dee4da4351456d8ada501217fc56d05fe15f22b6c123076e58c409180690b52329c37e83b7223e1a54295810b064a1bb46988555aae6393c0d7452b876e0cb217fc12300d240ea091c0692202048a16fc7131c060be437e87990d0105e669c88c2824705e41bd8123225e05e434a8955076a01a4aca86f102461c5c56d82df05fa1bf49828bee85bf0b7c2bb855482f3048c38b86fd05fe18a470185770c7201a48788629024615dc70182ff0e2e1bf4295863902f114ae38b85b504d72bc477b41998ada3f8a0bcc1230e2e18a417582ff04d601a40fc937f0c86380c0c48577242636440bc81990baa1eb466e8cc319ce534c6594179885614ac3a78751103e05e223ec71708f918a6135940485ff0bfc09180690c6218a4942463180d20bfc091826b280a15dc9bf863121e10bfe03481230d0e09ac38b940526fe1f0417f9305089e1b94ad9863181ee190c1358069024618c40c487170dfa1a240cc8a3b286600f441185d10f5a31a466187cb19cd1eb63a692dd19591b9692b8ef68d1303dc3218069024618c413587170dfa00f441185d10a561d3c40f85f7112621942a287511ab90bfe091826b00d2501417f904f1dee489c62a832726d246bc71a42ff82461c5c135868700d2501417587c126fe07e437e921304a6093419683290e6a1bcc37882ff22662e3c2418689003a1ad402780a5027a0f5c37287ad0e9a292c66e8c6919861f2e50b8af28f5b30845ae8aeb13ee1eda372cd790e9e1d4459146318e2e1bf42ef8691024a18c4924468784d64fc409142df8bbe0494b3f82de84d7048c034826b225e325477a8ecf2ba24a12135c08700d2048c2bc86e504d615d417c80a1250a413c19480f70d0e4d92372c1231f26489c05287171c9e01a4789873726bd16669b18d4c8ae30664295c74f0ea236321bbc377005512e627f84fb160509b63a68cbb19922e4c671419999c21d34677417984522c8a091c6fd02f2066409182f90e324adc136857d1a164d0c2cc426d8ae2048e0cc817900d21bf413681231c061c3425c857d0a52342c2cf859926860c8439c93910d39048ea02826d0332160409193dc84db06641368e030e1a12e42be917520ba487225cc59d053d09b6a02806903322c44194419982f201a437e826d05f20664701937f049a35220ccc199280909b60cc857d04da066408b94050e1a11f2136c1990afa01a40cc85830e1a10d41968737278a41c20ccc17900d21bf40cc84b904da1c3429582f91a9208d434083288a5709b43868199097205e437e852b0c7300f41b7452b80d209b4386852a84db12e40cc817900d21bf413682f90e32352411a86390d034c145a2463984da15c603490f084db021c25c8199211e021c25c817900d22b6c1368cf8897301a42bd819909720ed4aca8adb0aab045c10944b982f20664034857b010e1bf434e89f909724604087811701160c84b4385550e3235249198d55046a46543e5802b268648b40c480a10cd243bc027897b01a23d740a9857116f115562bd81ee897301a4878808702f207ba136c74f0c7109062d2832920e21bb417e82410cd2326a0ccc1991c0616020f7c6390e9e12e20ccc5a504da01a40cc963105f243c438c8735021e26dc08b810f1c06021c37e854b0aa61bd48709027048e244c4ad892f1c2a26aa0ccc5a51c0605e40348087033203dc08781171296409c0f786f30dda42d4a5d8e4f1a8507be0438e0301ee252c08b810f204e0c9439a85530c0d06662d28e0300d2021c37e83292a8641c437986ed091247dc8438e4f03dd05e60bc855505fe066401e811a8aab06642aa857c8cfb41641fa81488aab05e417c86ed00d214ae1968737053d06660bc82ff05fa1bcc03481991dba167c9c592d1064241c401f802a833305e417c86ed0332045c23ec04f086b0294351424b8e9e1d34521421385f20bf43349396833305e417e86f10dda1bcc0348adb1c021bf419687350e6e44cc34490710d664d420bcc6fd0496084c0cc8799260a05e4386857d0fb63a3c5f7429f9c9e3c4a0bcc21300d20a7c0cc808701ee11f4034959502f10a7e092959b0651084e12582130332043c08b887f0e1a3a9a125c069033203dc12593051c760a7c38c843526fe48cc8ca84c1849a0d7221ac0692b2a021c21a429f84960664982808700d203dc71d8fad0e1a15f472783250e6e3c4a125c19900d2021c37e810f022e092c49189b72d0e09a6126937e8497066408b810f0dfa092c386854b0dea4bec3cf424b810e) (q (ReplayFast.packedGroup 6 0x5012103cff3040e1d3c6498c591aee36846b5859905ee1c2c59c4207985632d46698c6b19be33ec662870b071901a6a028069063a0bbc1be8045010e1bf45888123187e50ac6c482072a1633e46b0945f0e9e2bd46158cd319f61c2c15c9302840f0df460086fd063a50ac18f80450e2a021c4ae8913125e256c4ec8e4f1c35048e2c0837d008a1c542d2829e823732d466f868519f501a6a02804506fa1c540348eef0b0101a6043811b008a0df4600808f00d2081ca858cf91ac2517c3a78c2b19a631ac0918cfb14d2275215cc5d525e5081e022837d0e2a021c10380f70646043c08b894b23e9081e08d8207008a1fbc600808f0656274c39a848b235a183a136cb6719e230ac635862b19f5081e1be80450e2a0bac97486fd245a154c2a4947722b63e2a08dc581008a0df4043811b076a1c5498982072d0e47d208dc7ef0e2a46ec0f7810b8b3a341c81f86a480d3011438a86fd27be575461f85dd1e7a1cd437a922d065649546858fc6808b1bf403480450706046c2bc82b9076e16bca548add04da0bec4cd8627021509b602282b9076e22c402282b900d216bc1db826c85730ae4a988044857301141c1937f00d20ae41da869b04a647b215cc045023615dc15c87111c061bf431c8045023615dc15c8e03132200f40348693008a0e0c81e873727a50ae6022838321e20114570804507062b6c08d80690652129c3e0844f0b6909c6521874d1495046e02283832202011408d83b7116201a408d85af076e0114136c6fd238a2b8208dc11b04da09c416182b90af90b0e022871305f20dec1c18e0300d2043ca978235156222c2138c04504e209b215cc045070609b42bd811b02120b7c878426d808a2b8408dc26d0afa09b4022838302360be403486930dfa16ac7498333008a046c138c38321e109b60228e030706046c17c871306f601a434986fd0b4e15ec878877927a5046e03480450706380c9bf86430312046c1da86270fc60b0c60082ef0ae209c429b826d19a2436c9c08cf484e349bc34f874f0ea2363c6278d5d2592174c38485fd23e1046e03486fd023650ac699857c82371cdc03484a7008a0e0c701818926fe190c977870d0d261bf4888811b0de61bc4190913300c211ec5c78ff11bde49942be86b51c9e3bdc1de83d72712173c8d684eb04e24f3415c84112a010ae64f88a951c3229e2138c27105d20c9c15c8c1b183a2e4c61242b9865a1edc0978cb715ce0ae4663432d95522d6c15c8b58864f317c62e8b9318cd0ba65768c65184632f415c8cd684e31d3c13881df1c120f947514271962a2ad45298ad482371cdc022870d00d21bf4138857d0236043c08b854b25ea1bd2138c737008a1c3403486931c061bf42bd8d0f02361de487b91ad0dea131433f926e823701141c1832880ff142c87a404582360ebcb18811b05f645ec03486fd06fe1c5c02285af181a01fc221808122d231f4aca800d088a531479482710802327c7a690fe80ff01a402285af06fe046c17d83af00fe2af423b832d064d01fe37e8846808b0dfc38b834102360bec1d780690dfa11f434d8915001a4e1c295855506de01fc02282ab05520ba43a0873d07a24a7c9f28e848aab14ac38b852724d6504c94185ef03f6488a295c84504ea0e9223ec34106fe046c1d780690dfa14ac9e582fb075e1bf40068961260a11f452e454d8a5e504a295d01106ff01a437e852b21a6046c2958341010e0dfc0cf8ff28a57046c29586fd075e1534034452b8b0250141bf86fd02360ebc03490c9001a14ac8cd8d708a57003403485ab05f60ebc8bd83a5283209dc2b1852b07a22602295d3e90b6602cc6a5437f8dfa01a4a1b811a8683046c1d78069064b49dca02411b82360edcb188324865b3bd48cd85ce864b0cb489783250b010cb6034811b0b5e0edc3dd432580d2046c1db811512362a9c4e983cb29390bfe09784391e5908e61a08a98823701a437e811b076a15320ffcd6b21e607fa109cb1b18d507fe5998c931e9231644418d8a8237046c1bf821300d243c4b1887350e6e26449e9411b83fe084c38c837f00d21bf4b1886971ff615548788737209e4c1408d80830c0d046e38c8427262a241c08d423188723e3a0ffc37f04260be411c8069010e1bf487896310e6a1cdc17f832d03fe15bc31f41ffa60a1c6487b86f50ba214aca028d61064a08c42fb84072b0248cc28581fe8a5733f45998aa503be4daa0ffcd6104620c942fb840703fe22fc2e7432d810e084c1bf80692d0e3512109c37f065a084c9128f93244e0294334804f00364db2109c21328090c9644988650e9e0c92118cd61046219146488cf71aca361cacc8a9e864b048c4ea4213810e01a419682130a5509064bd8f5c84270cb41bf8241022e15b410983248adb01a42d387350aa64f4a196c069010e3fec19682fe8aab3fec37e81250bbe59fc20f842710460ca434b86f122a652ea2a6c69b17f111f629785ef28250dfea02854d06fe11f41be8069010e1bf489792251f26343ca1586b5077a0f5c0e9832327ce1d3c050866915ea31ac66f8123144115361bf847d06fa01a4043857f0a57169c2058cf91ac21d3c6158cf718d633145ce812313aa1c242e98c5688fb4044034858308fa1bf468785291c8e3a642958d712b3e3de48c0452b8f2a1aa223ec08706fa0dfc0c4847d19e2) (ReplayFast.packedGroup 6 0x4cf4a9295dd008a14ec1c294e10336065434181230402567ca5680b901b2089419f90af1c663edc6188fc084731a4405586f904da08e48d84279801a439a136c3b32455091e08186d5269a1c92121c7630e4905b60818b9116d102ae1b686910bbe04940b695d5278e107c05595a72cfe1be412382430e2e018c136802b0a6615cc076941284e70ec413a83a2848f082c139853520d1090e0b6836d024a1c84211858083d31cdc155416d86da0494055816d034f4564021844482db05b437c836d0bbe069c09294cb001a444c185854d2361069e055836d024a19f413a836d024a19f40b68259034d05b61b693eb0cc60db405581e9294214a42ef967d0d224fac092967f0df248ac58895dd1c8e011423f93e504860a841238f2902da4ff2121c7dd1be6567a0f4c00d0e4228b4055836d0bbe59f48ac81250842416412c8ee2815709e4006836d024a1a44b3f86f90e4202ac20f842729620eec5fc40ab801a1c8451680ab04f20a04390939511a6217c3a3824303d102ae37c836d04f2177c09284292cfe1084a588721214e02aca0242798e4250140068a2504f109fe6b18d510872343213cc00d06da09e413f8721058649dc1dd858105024e54469885f070e177c0928427083e49dc20393eb2cfe003437c871728263e4c83193170a3603a41e883950a1622e4123874b1d92201c29f8bb485871c841c2427f86da049413c8407001a0a041b685df0df21c843a38369272a234c42f827f282614bc0f4427f8e96334488a8cc284f71a4409285df2996444c13f86b5078e09ec99342b984064f0213cc721280a1be41b686912302177ca5b82b927d604948538429084259fc2a485531e4209e482c93a1049a22e213cc279073603d401542b9801a1c8437c83bb06da1a4417342a3854613dc05382828503190c9f5872284ff57043d4827b016a4d4213bc3cd0e8109b613983a284774e54469885f0e961d1c8ee42339c020a02103c74719e907be1ea919e82f3142c1e98740829f17943f3413b914a4b7a09cccb519f611ac66f41238d6a1acc05b411ba57e17e208bc259021f11940a4410b8b4a550a055c6f10d2249d409240878bae10ba034c14f21d9011616595c0801b01a41d79631008a320c03482fb22f6011437e810b207202ac043810f1c5a465c006410f8dfa011403482fb021640e48bd80ab010e2b7460683af001a110c9fb878f232e11dc11d82771f261fbc88f8df907422c2cb16850b234d02ae37e804500d20bec0859039075e02ac1d58e351c9a4892055c10b0dfa01a417d852f022e0112043c06905f6042c1d780ab270e5014022812303761bf403482fb207245ec7168d1d010e27341d783a504b24894087869f1802146c0c48179023634947f986530fbe39fc6b5411b874a09647f9811b18724a5a091c06905f60ebc37e804523762caa08bc35f021f1c5492292248217160437e804500d245ec17d80ab022e043c13f854b28ed02ae0068069808a320c02280690dfa02ac08581390a5e37dc961804505f21bf48208ac5024504e602280ab05f21bf4034837d2082021c09c968715b904e6055837d05f2011411e943902f6042c034813b06f6021c091805f00c2028c489892f12b6261c48089c1260207d40ef8157258e2762091c04505f20df411e94390272048c38d823d0465048e08b9002821702ac1be90f0815701a4055810b0472048c82785852586011438d894f22de488a091d2c3008a1c6c56e84491661042e05582b902165654a02804505fa0ed4034871b0dfa48947c991bb2c4e489c0e78c01014a07bc103410ba80a0ae407b8069008a021c37e92251f2615d48dd869f077a489c0e780a503a6042c13683b7024509b619d826c857302ac56d8069008a48947c9922727120ca49b4862103ff18cc12b40ab815601a411c81ff0b0908e67c992e303a6489a0ffd01100d102aea02804500d21c6c37e92251f2615d434f86ad077a489c0e781d3014a02ac19181ef12c254d40ff8c01040f13dc15487331e2507fe04380f70e02042c3a7826c83df3e4c091c4b7223d042e02295d5187e3cf498d959a815701a47c992270156074c0e783bd008a4894356869f0aea021c091832b26d21124a5d810b0376300458481891fe605e49f386530e9e046a085c03f24263cf40d4810a824701a47c983bd008a4894356869f0aea021c39a83b7076a5754085c26d0e9e4f9a034c0451906501408580450e3a0be4034823d06b250e40ea8702821701a408581231ea21602091c581008a042c600808f0e2a3bbc17590cd25d201140478069010e084cb4381ef01ee1c0440b874f15ea2934615812319a507be02286fd13a626a47f894771f15048e66f8cfb02ae3bfa085c04500d2021c09181bb237607bc085903b040d07be0228069024656548dd8adb01ee06ec0438b1103de3fcc10981ff0e9e2bd465a8cdf19f614dc66281570baa18d435e888483ff35dc6b585990a3a07fa0f7c08700d2048caca8b11008a06ec56d80f705de0ed437e918104721c0434a81890ca607bc207874f1856334c66f8cfb0e16148434741ef960e2992091c0450dfa46ec0858123076e447c34e8ec10b01042e3f787150215048e0438045237607ba034c069280904563b28de480d301a41be81230b020edc37e911f008a1c5408a91890976393c9e141238246)))) (q (q (ReplayFast.packedGroup 6 0xdc4658414d85ce003427b814d0a56501410f82e10a6a0b9429f851f04610b96912869f001a0b9c1a9846514b21044219865309ed0b8629583a50a8613dc52c841122961d3c4498a4d26f62f12118d55714b1087e2c0814da80a15d437d8363029a0c0438c9233079a11d479b934f06b6551c8c6849b075905361739405029a00342aa85430e0e174c2b184f7096e0b8429f8521043e14d43508a59087247c41799674843f0b9c0068555280a0534170853f0a4213dc25b92330e32150c2b18401043e02a400685f113c60bac0ab8a590cd2114c118421f8152029c72c874f043e2f12170c2e7001a13dc2a1852908f241a47238a591766119427d8e22829b0b9c00685630aaa1beca0283630e3a08f411a87ef0b8a0b8414185350baa15fc27b82e7001a14d4a0285c50fde48cc05b85630b4a0d8c0a68a590ca60d844f1874f178a0b942b68f290b790d8691985c50a161fbc05b871d202a0d820a6c00d0a7e148429a85d50ac62ecc243846b029a278c0bb815714621b5c362856d1e523dea0a6c53f08d6158c80a8e590ada098496b8fbd11521d3c3fa8a4d178a053445a457f8a521e6ca0d95dd0d3e391c1de81512a8e1194a1c866f05de4b144574479864e04221b0c07706f206cc0d784791a610b8611e8719029e453c356869521fa0b841b0456f882211522b6cb6728aa2cfa2b1ca0118d506960d288308aab2fb453f837119a5150e54f8cf706e2302225bc4f7096e19145e68a9e8a7f2fd4544837119bd14d66058aa306e233ea295ca73198a0dc45f24479860a038c23c44f79782303a172c21b05c912ee3a78d9e843f084c3a782f316ce33dc669821b043d12de60786451811129e179868e88ab10e4383911510c6227422a873c88ff1d342088cba84df1c64137447d86020f3479b447baa8e398a1bac00d28020dd43a48747152111e611e943888eb1c641e688a288e31c6418083b3079a348222ac69f13ad05e6919871902f11126208840f1951111600b802308625602181d0c10df600ac8e7841d25c211e495392f685a33a1c87a426f879a24a211ac025060608d4a974241807e10c20e2c24704820db4349964d06da46ec123836d294209044ab81c5001a1a4c39082d0838b07c42e681c508ea4054794826f261d0b4604083b90b5e47cc0d780e506be4ffcaa989952afe16049dd93b28483091c1b68721294217c40c4865523761a4c2f882d1048217340f99473009d0906334800d070a3f6429d85c10d2605f40e484a7271e484c73780bb048206a477092a506be42bc79a424193460902168c00d070a17c43348dd70d26160416881f12696489c7c942d18b0200341c285f10cd216bc38b85cf1f2614343a282572b760b42221c693016a11d4345869308ea138cb5441c383863c040e38f82838706fc0e18f32885f4f1490984c4885346dc5a0910a85f32d8c1d54247801a2894006836d048e1944323874b237633d2123c6d921ce0bc4103836d0d2619ac39082f922c61d1c3a594050b4e091c37d901b20322e6c10d87e519ea4cdcb27839529fd091e3a58747048e330a172c2e525bd10861798c1287370c1c1cd4207808a081c8ae441f80c60eea151c2a31d551006919871902461cf2103c2e7040d0f1e2098542829f1c64356823d029d081e00683c7283a081a1f2c6fb0a521f6c88d43c7840e08fc17c43c58b0e438a103c00d0e4228b410383b78c160db4335874b0e8e4cdc99742079c1a011413183b70e96081a1dbc04526390ed652f8a6b081a29521d7c9c914a10e9635692248747034c289423b8be208ea1cdc5ed1171008600d8020871b139c1e24383a4063baa1bfc05515fd0df64e98f8a86f7030c3eb43738e32450a1b7c65317250086010845486d306dc2384361975e4c043968636868309d44c4433b84364152199d2eb270508ee207818884735a0c9a1404580d206ec022806904761c742ee86f90cc608f479e84b1085251ecb4d8238847701a4022823b06c602aa11dc04500d21c742ee828127be5754331823d1e7a1ccc258863d282e08ea16fd32b0a5e0b7a196c3b324090cae1d99482815702aca4880d11cf501a617380688653538492f406980d2528218ed29d19e901a6022831d00d200342d49261283a1c64140939511a620343a083bd0e8e340c3a5864b173655b45e143278b524b44294879b28360c9c2c983d309ce4052193c79b2836567c1e9877e8477149411d432386020d841d3427b817e3c32034c31d008a1be439086912cfe04942ef8719223e0ecc1dc82e90e32177c37c827b2836160429784f100d10c7600682c306390c861b98bbf06ea291a18fc7190df204942ef842908425294491852d0de90c76022800d0502507417cc7470e961b4c3258bc3159a3a72174c4290842529491f42a380820a8a173c00d05850b7e1a5857285971c7c2ce8fcd00d10b0e3a391b4853f1d1c8b1874b1986091c5e1426d8dde27a4b194239885210844df4225a86a3d6a055c6632c4501a62ce9322808b003451286d90e42501405586f9008a0ee490f404586da02ac2d486f90d2259fc0928045223e19f41d9827b084201a43d486b30d6a405490085ce808b1a4405586f90bbe0494b3f866b05021c1439288d10ffa234c3f985a90b8205f4006872104da09e417892e7287e00d488f897102d20a7c37582391c8e) (q (ReplayFast.packedGroup 6 0x129c2bd84f70792155438c82350ada021c238856305e6069418f857b0a861c1c1938cfb027214fc2eb82610a424a3a18fc3c905cb0d8c18f41a58b4a1a5c211927702f2131ca3981a4810f129c1e483630af6150c2aa871913c611845d983e50a7e0c7c1b182e519f6021c2b14461a4ee0eec18f84748793129c09683c90af230142bc812d09e10f261e4855d08c204b47f94461825a0d8c360845508fa159c0c48471094e04b4230874f177911863a7851d06c61c4c3958643025a29146758c6502024734383843905e6218c42e875b107a175c67684012b2e118405484eb16150f26096855d1fe604b425383630e261cac360845508fa2b1c08e864303124bbc2b3874f0afe33ac275817908720f2422f45678ace29aa2bfc74f19d610e477886cf04a63b422b3ccbd06e22f7a2aec12d094e15ec7f94525871219c2280c6632af113c667883711531129e25394048983198c2ee8fb52ae912de145904a894f3ad4096857088ff17fc136447d97d2332c1b88a7888ab300c54b837119dd10ce52f8bd306e232ba212c7130cc21caa20ec1df16250ff6a7084c2831f448c0c743ad8d5a16321c7c47d08e90d8621c8b8686b7001450c828d1d8d0d462b384f0861f0d541fe412dad2204b2172c31908e90b8655b80fb14110b7e0ab910a84970c14abe423186aa274a0a6d3fb298504b600685f106c6053409682310af21b049bf85770312190c12582df05c21d343a78d91061e2eea170c74d06c10b7e219857f075a1044095889310ca4de478a4231825a0534389800d0be20d8c9bf86430cca0624118857b05ca0d44170874f05be32dc5db830f82024b3a170c00d025a05341b1937f0c8619942f88189046215ec17284750e260d4417085ed0e9e0b7c22486a11892169c0bc889925661a6c1c742e1861e1d3c17043518b7a15fc2b783ac85cb0d8c2bd85f126fe0624332864308ea00341a882e506b6172c51e42e585ca2a6c8bf8a7a871f223445393290cb10d6e006847526fe190c33285f1031215ec3a783518be2287c53e8a7115422a7451a93470e0e14742534231829a0d8c9bf86650be20624321812d08ea00341ad874d0462174c1a8874f19aa318c6728cc91776148417986a10e0e4ae21adc00d029a04b41b1847526fe199412585f1031216f421983ad0ba60d6c3a88cdd0bd62f0a1adc14d025a0d461b1937f0cca349c2be430f98160dc467942e185ca0b846668bbf08220404994851d27ad0b7e6608cf3199e328c6058411020212da15fc7130dee052e37786f321c904b60a6800d0be20d8c9bf86430cca062409685790aee0afc0a582df061e1d3c23f914b112621943a69510861f10cc2bf84110ea233745e1916729b5052e006836326fe199415f85770af217c40c48643108a052c2d182df0ba60c3c22483512296224c432874d19764de45dd43518afe0d441f58454861f1d3c3a8843285bf10741d642bf8af2092e138874f0b69052e38986f7108a149477b9269235e0b7a096c5f1029a0624006812d057e15ec0a5835b0be205341b1937f04960afc0a584010af604b40c4864306e20c3c20384490b4e1a4c0bc80c7098d0d6e3a78bb506de2eda187c371025617b4449937b196d087e2088bce82970afc919814d06c615ec096824b0be24dfc0c486650c861c4c37b800d05ca104410f835b276e1d3c4318bbf112204042fb93830ba22d848c6847d165a319c08e8aef05d644ec0ab814b1d05087e2f8814d06c64dfc0c4800d0cca0afc2bd82e5080202e4096824b0c861e6ca0e941b23ae1a7c1de821f0e9e2efa10fc41122f222f4335837102024de4633900b10ba0bcc10d821710160e3c12c87d104161b4427d821e857f04b4125814d06c64dfc2f881890c8600342be8425057e1404203840f0e9a130418784438e9e2eea187c5d306e2332466a87070a42110c57580fb0aba224c464830f0fc1157629084390e0e1eac438856102964514a0e8c6288870dc466487070d260d8c2388b4718c6110c179855d119114063a685010bdb04ac449883f1116225c383843921761b0c4eb455d88720d8c9bf8643107e118477b959709d60f548a380b6857f10940a6836326fe04b412585f10312190c00682bf0aba103c3a684c08abb04ac449883f0e9a1304a2d850197ce0dc466444c1995a0dc45e84425825a05341b1937f0cca003420ec74d04610afe9bf857d0a5219949778713046a0afc7318425083a551ca5284c0825b092c2f8814d06c64dfc0c486650e2600341d685bd025a15ec2b7857e825b00340a6824b0b7a0d8c9bf8665075a174c9778713046a17c40c486430cd615f4219875112fe25f45e1812d080e0afc86d8cdd0a42076c2ae830f10d62234a8d42bf86ee4752096c4390e0e174c095888b112621a444b883f025a275c30c90bb057e1344353850125c917ae0ed82f318d116f65f5837119a11156659837117ad092e1b1814d0e2617c49bf81890cca092c22a85bd0e9e172e1b78a3e8b7b1d3c523445588222a7422a8a7c849705342de824b0af64f221bbd175022604343cf83768b7b05345388a4b0af616d63a88a908aff330c1b88be2896f147423cd3d7229510ce5fd837119cd0eb667a8371180d0d86aaa8cba86b72a1466c837117e10b965368cbf06e22f82170cbc906e23282118cce329122fda10fcbd514c2) (ReplayFast.packedGroup 6 0xfbc249866d1a6a01b207ac6ef0de203d22d1c5532aa516362c685a31e823d3a2d1c45908b63cfa2c6cf471e8a117479d457f865e04bc2b6c0712bea1ca47a344db8ad2136a2b3c54908610d6e1ad8eb2866b006cb0e4331a1060cc419a45638b121e8a2aec36326fd0efe139800d077e021c3a78c1706ce28e21dfc74f176101f6213812500f909ce1df90c484174fbc8db41a78d32177c4c58275024a09cc10581a6877f158c65283bf1a1a159c617836505e21c3452b87512a7e347c3f885790ffa14d42a1d5bd22790efe2b38c2f077e31dc0c48a570af615dc68f853511822bf40e4916b0d2211da279c7f310be150a1dfd1eb194a157461783bf001a2f2c1b282f30af215ec52b853509e634322b3ceb5031115762ae857b1a1915762ae8563801a2f2a2aeca57010e0bcc2bc8f670a6b14d464c455581f60784ac44543862a1b74a27453f879a1cfa29ac74f1a2514ae2bd84f7856e57da27ac7ef2466171405b44f3a6e62712278c1b3035e039408f44ed8e6e1ccc99644d9963e49040f08ce289872c740f0923719cd09ae386826a897b30ccb1944b9944e0d9450a44a7810e2e9a250d0fd2c4a17cc25e44838436469223dcc5b089911c605380a507ad115631092a6880b034c06384be86ef0e7c1854369873e496a182c789105e156c26c92cd275d0c0e2508f96856f073c77b41138226281a137c74f16fd09a6af48a76846b573caee41eda686507a0edc0192689070e9a18482829b10fc351412ba6aa4842089c74f13f90436386923b01660442038c45308a202a44044049861e114201ac2b108a9001e00386c12809001e1348007006a160c38c8235031209a413782bf25de4dfc77b857d134615441ea83d3022604348ca802b2b621014a5f80b70172484c4bd919b04a601c402483771a4d01260be8087065e55140d781c307723a44703812b094e4c2c7fe804923de0adc8d1877709e613b427a8d468257021c197903120d6422473690530066237a038c3032d3900d638c803d09ed001e38c8235031209a41378087065e160c2be86f7057e4bbc9bf8ef707aa0f4c003817d0b5a58cc90982532bee04b401f9201035206cc0548bd92a8e3a44ad8835d1bfe496c0f694e123b2161c35d8035046e129c9858e0b13863ff48f78a190f8e051c4218fd111763f4a01ac087065e40c48358edf202639b4829803511bd001e13485831dee0f5415f86f70afa1c6411a800722ea167c23d803f2c0626944db40078b064dfc129921303f209a477b83d5057e15f438c823504de021c17584c31c12001c39987370a9e0aac038915f010e484c28791090dee06241378719065e05341e996110256013c05b802d297e13c4818906b1cda237c829412b8dee58440fc937f0c8602a4b4e866b025611c4545840f15c61d3c5824071810e484c28791090e3209bc17581f926fe190c15f86f70312006401380db27f637fc182804f2c22174433580a908e2120c54584f100e23e048448e6d2136348c2c48368800f143c13781f92426021c38c858305d638249bf86430afa06242ab812d007e580c05289b7027e2674177800715162c7c2e981db163a4b743a78ae2800f38247528f071c6630b47eb8f571fa60374003412b83f258442388a8b163e174c09581db11262c7441f84b908c5130e9098583057e1bdc2be87190b5608c41e594a521b200ac872830524de1a4c33f84c288f708c41e5802b294a0c1423d835c83b727b44f781db13d513de1aa8119294a44da278c4b91b7a2c12259d2a70e7909a61348582894f129c27c84fb1729129e6b38b7688fb138c93744719f823e6c7db8e33055e48e2182c305224d01a60348461884658da22fd3a500d11156264939a82971bac0a54433a3f619021e4d02d09b240ca193cedf1db2115c76d412d809e4f148ff4087801a021c0968eb511d504b6043812d11f625d41b8800d1275021e006808682230444937432184523a5c22b82e99b363d846cd8e271d350b9657b84b9164502ae45b8f4e810f02ac253808705ca0ba403186f9243d0ba625380870156018c17482e524ee0112174c0ab094e15e416182e9010e0b9434c81bb0df202ac2538579176615e44f1808700c61c7c2ba8a59023a4264295840d09f648cc18c9225245644142b1853f02ae3a6c74a809309650ba604382e50156129c031927685cb02ac2538579025a282a125c71f0495069638c86f90bfe0ba209cc6f721a502ae253808701561be434c924f010e02ac1908045094e3ad40dd8a59034a0b0c5d9855509f6193421c81391c620b94203845f0a5504e616185350d42175c6248899114e19bc3a792b702710c860558eb50b02129c2d38423274a48cc0bc91a10f42173a161d1b509ed069619085428157129c096836308aa11f450587130af61cac36085670c8602ac0d28433161a06220d2c12d14161bdc04390d3025a129c505847d06c615ec36087130e56115408e8ac703124bbc0bc857e815733ac54a837117fd021e1618363079202ac043871f094e0f2475a92330aea3e4c18c922507a6158c34f84f70ada150c29581a51766296432684fb081a1d3c5e28a4d0202402c9bc8863063f213c3b0849d051a1b420d2c6f90b4e1a5c93b850b083e173c585922f22824bc2043c3c91d6a1604253857b218e0d8c1e480ab094e15ec27b874f06c6))) (q (ReplayFast.packedGroup 6 0xf2481b804b037a4ec2064c0412a8e15641af81d100ba0004321823f123a4f14064902d20560f248188459144620dc12b88a11ff2024c2fa860d0cb9032606195470ab20744000891d278a40b481590330792116410685c310662164b5a88c70a06409435f848f206e0994817404180020024020408b8002010692590331d7e00049e2902b006e3dac0bf81d71b8e484c027800d1ff2392c0d4801d017616d48178041206a094c81288e1241240a43b381d5027a04fc8f48351205a0f241c6804b19120ad481b40419ff240ac6e385f5008204fc0a090fd0166052c81687eb08b2049457c4041806e15642b5902d07920fb422c8a230a461062004c8cd00030e0c81980cf1f4e034c81885c3099e002405c80410a06215c3b4800100da00c47fc400181163afc0678fa7000202940be818101a101060699031092a0104815408b81a640c481980cf1f4e170c2678009017200bc0c28403205601046ad806c808300040699031015212342489351205d00062c380e102e63dac0008e4b030203ba000c0010de6161c0b985950b421cdc39993dd0b363dac070817d014603247d3817f1d7e039c020808b02420beca5d82fd09020a8a0b9c383000203840be80f1014a05cc0678fa7030a099c75f40e181de031c72580d3206240cc2678001001202e405285c3037a0e7481483f31e32100c815846d0b7222043c695a301c111b681980a90ab2156c722902c880712546ad89b4873b40cc0699031080644941ee839c880740cc0de80d32062170c26787af10fa16ea1f9c0ed069604f21bdc7b903d5099e01e91c681c33afc00680e70b4503462d98f6a81971564106406f89fa09ca000c0d3206240cc00085c301dd00068198001205a031c72580ef0196014c02580d32062133c00480b9015206f403780e10eea21548c98503091a124424a80d1205e40ac133902480df032c0699031099e0024068902505660abc814902100de216442b883310861da41bd902f07e21244ae3866d08da156c7b585871e320e840bd437b81a640c4201848d092a32341fa902a80df002406990310172371c28196b5091a124481a806f205d032e81b80cb073909ee2c393508197014c02580d32062002415a86c706f603ba037cc8d27ca187c9a14001870640cc000806f205e034c81884cf01961dc442d827b0739032e819800100de40bc1fd80d1204a0ad4157903720423234246840280df034c81884cf00de215c3b480cb073b034481240cb81a640c40638e4b0922100a037c00901a640c405c85030922123c725902b0196409415a806e800300041c1c0c71c9509ee00480d3206202e4281848d21c6002406990311b8e1424b5a9037206a188499a854d2be5000606990312066133c00480b90152014c0008f19008e071c3b9877d10aa221c281848d092a1244815902f21c6161c2dc85591c89000600080ef819e3e9a037d6b5206e03bc81a400180a6034c8189033099e002403785590706038400080d1204a43f4817827b051a3fe21c1c00901a640c405c80a910aa140c24a8e45205501be81981bd00a6034c81884cf001202e403787732ab221542c38503091a1244268406f801215ac4c6400981a640c40548dc700de002481a845d2056034406380cf07e639148128e4b1f4e113c2ac856b0aca40cc36685c3037a3c64023850705660ad41579029206e4084317839d0705141e0699031099e014c05c875f2ab21234248858709a3438c8174383855e40843568f86801301bc0699031070603bc22a86210ab246bc81980d1018e033c6de90251c963e9c201876710fa00221c1c06f015240dc1c1902b21be189439e4383a066034c81884d10172034406380cf204a392c7d386c7092a100c2e1850680df034c818902d01a2031c067804b08ae116c8128e4b1f4e40ac81a805307061d9c0379037056a0384819406fa066033c7d381bd00dd099e1fa8c8d090a408433582671ff10e0e01f8403091a124481783f5070610b42a98ebe8807272c7fc406f81a640c4266804b0ace01bc81743839c923fe2037c03f018e392c02980cf1f4e034481280b91ff200c414683830ece01bc4659209091a3afc0be8e1e87070fd406980b91b8e100c3b99029055e4084646868327ca12a475c861f0c36198c1c190608acf00fc0638e4b00a6033c7d380d1204a034c81884cd009602e405480a71b8e12441f88ff90062272c146876711aa209420182af08de40a4810866b0d763ae439d86631c3a48b42b345e3874240822f0cdb50e71136637b8db88987478c97591b283fb0adc0fe44618e6e491c1bc429d83760a749f59637084e130c1d884611d6a0434053804e88c311842f744c3853a58dc2138915009d10be2619022864b136451b429d8cce0a741d88324853b17cc374873d0cce17cc2ef85ff0df217f493186990bc2169c2f786e90de20a74777940f2a4e01e4217429d8be6177c2ff86f924c61a640dd85a72b02178c0bc829d234117f633385fd00c6160a2fec6671822161214ed41b053a48cc1e683d32a6a4f3c3e986bb09ce138c73c45f98e9e35da2fbd12d181d17ce85386670df2501493185ef80c6160208bd5910fe244c44058ecb022e3c8a25dc4bb19ed063e07d91db03c2063a087c259021e163a2f6cf1b0d6117ae56b81031879172e50f8365149516f605d89988b6b) (q (ReplayFast.packedGroup 6 0x3dac042817d0326392c017806d017a01cc3aa9025050a080412f94992041021601d8fa703961dec0ba405fa05a3c640048ebf01ba017a021cf19008640c4246803b1b763e9a021c48d001e40bc01d8fa70922123c725902b008637cc6f8817d1ed606fc0048ebf01ba003c81780850f1645840af8589206502160048ebf01ba40b402fc01304cd00ee01d8085019100ee00980091d7e003c8179033037a4804815803b0b82032424984ee807700ec007902f00123afc81984d5037a0164000850f0a2e1234270902d0096017c3ba87691342032202fc0bb019100ee01d80010ab2017c816880921a9017e81980090302156c045403b80763c6400780091d7e017c06d80df1ed60744061817b096a4fe409f405f80763c6406090251ff2026c0489201205640cc0de800f205e002475f80130002017c8108b210576081481490370eb206ac09b87b500ba016c2e08e1703d5017e01d8f190182409415692012056003c81780091d7e017c0659037058240a40ea91fb205a484c7258253092640d44d08dcb1bcd032e007902f206613540048ebf012604dc0e885c11ed605fc2b140c180020acc15782b52052408481b805f035500ee04d82ad001e40bc900902b07de002475f8037206613540de805900260374ad192810f16210c1118e4b00760304812403b80760804007902f1ff208148108297255e09f4246866b08dd0306007902f00020acc15782b52052408481b80c109c6196a061c05d00020ab405b84e3206e0b0415d85e3205102160048ebf030a0042007c0851c96003c7d380091d7e061400881b704ad02160078fa7206606f407584a5206212bc2568dc7018605f404292732359021604281068187003c7d380c3002640cc06585c303d5021607584a5206202148158457099a003c7d380c3091a002475f80132066032c0de85c303d6140c0bf88591ed620cc0c0820c81d7003c7d382572062030c0099033037a170c06581eb02fa1f0a065c7af0196041c3d780cb01d6004c042902b0f6620cc819800f1f4e00241068181060a022e0458f1881d702148158457020d03862c3848a81971564042902b105e1e24106902d026640ca007c00f0193484c725400f810a40ac0048ebf01c21564065902d019240c400880bf092a0834266845702fa060c4198f6b10b2003c1a240c989be0322065c0eb017e032c81840eb800203842b58f19206613942ac80852056002475f80eb02fa060c0a08f6b20621254267826481d7004407080091d7e021481580371bea1234819806d143a04ca070c0091d7e03847b5818302960042070c053010a40ac0048ebf002603ac78c80dd2066071c0709171055a43f481683c9275e156c3c9916d107202f4511902508b2094c81a40e181d63c6481980091d7e0374042902b002640c40708107a1fa40b2070c457099a4ebc2ad87931072288a042c0091d7e021472582a30022061407040eb81d6247a042c043000212ac04292c107ea10b48b58dea820b0ee4a1740d181be05fc9d391c0819700040658fa70176485472540cb89ca03262e6921080230484008406f89f201ba008d03100123afc0178013205626d43b588330f06004422b902d05c60324083853b02e50046818902b136a1dac3c188330026002475f802f002214ec29e80c9020a032c81682e302e5032e4da876b105620cc3b3849500a6012c06883ed041a04d420b87530e0e085c32282f5233103260048ebf01ba037c78c8f6b123a551c065902c802326d43b58783017e00bc0648011020d034626680d085c702fc0048ebf005e004c2b590331e3204cc06e878b0ed21e044da806d020e40ac246853b007e49fa068c49508ae0342099c0091d7e004c2ac856b02663c62151c49f04ad099e9d7903284cb014c0048ebf0026000406e81c722da5504156878b21961da44d08fa6844706e40048ebf030a004cad1878d0f6616f481941b780123afc25282231c961dac3b6876900a602ec3c687b5036e3dac132891d2d823c642ac95a2836f02ec0048ebf030a004c0db8e7d15950996816804b00123afc009800120660f240de81810eea55041568f1903a245ca12bc4df0002144a111c0091d7e123425289a11c9507de2c390d6830315642ad95471e310306000805f2066002475f801301ae138c7d38de9018206f47b5817f0b1207ac3d88e5282e716049f9807082bb00f40068118808312fc90b91ac8027004c81880411f4e052e2e6812a8283173421f81f68027484c009412180024f12077c1cd000207d2009c01320560104070c7c51f4d034605f850500d9004e72580bf00021254009845708ba40b481a804f04a63fe400e9025051a272c9ea876f206e1d7415a82e28027392c070801d007a3fe475f80ef206a17d424a803301a204843df882b27a2004c20d4121892a02fc0208fa70ed621644da850302fa060c2e083451ed503be24a8033017e094c81289cb0ed61dc4419882b10b63c9c81b93d5205a133420a820d0a0614ec2ac85c10af90386000804e81a3133c81940138026040411140418002010478c8147119a3afa064c4951059010602080c9206a03448188001278a40acaa38559123a094c81692131ff24094725828d02b90346064903500820174000897b2426094c7fc8ebf1c96409402980bb030a238490490290ece24740d5902d2066) (ReplayFast.packedGroup 6 0xace3998556855b36544d3874713550a8e2bb9010852b4cfc0db428fa0ce41fc1ee8fd084ef36c439c426785c22cfa132c0a723a5097e1998fa08137279404d8ad102022ae212bc52f21850916187844c839b1cd4b2687951d9e0ec412b93dd0e6a59341d881f924261f1412f846104ca0a5406a81f5039e07340fc919b141a09143ab83570dd6393a132c79505420a0c00d90ee84bf1cd4b26881884af432cae680d5151d020e1188082846b1d446b942238e9a30a2109c74f1b1d083610689e113fa0794501420d926649b455441ed83da132c93341ed9fd2134c7f741eb8e9a05ba0e8c3b90e6651420e3c2af040a47220e0c00d070906fe517874f146906f61c0800d0aee001a061d41d0c4501b608985790dee169c58781b70ca60c34386813900da19942bd86c10fde0474974847b0e9e28fc4038d2a80db1bdc2d38b0f036e15e409c800f0e1a17c42bd80c300da1d3c0de8a3e80db0c34519806d14da060c4f941bd8ade28f20dbc2730e9e28e20b4c5dd02d106ae3a69512834716a493041a185e2397204ec09d1dd900ee383803a832f03c41bb41958c96084a0c9c08728b9008601280208323439c607418583a60da204ec6af0139060e08181572b7a3c420c0c0fb28f905fe33094d682f70a7402241798e1a09da0b7c44317f505a63878661096218120b2c3810849052e32684390ad900de10d85d505e609848d992b1189a1fdc3f880370fb222ac405892d051e19c433a901d017a060c24982c109ae07048c74137a5b64bfcaa441098e523b7a008cc8b18c5003e747800f265e1fbc35291bb0d72003444480111622052c08486fb0a524f74723917528ee074c25584a9255202dc1cb83bb026e26c2084c1091d1e003c99786a50fde1ae40a595dd03a6142c0b7959e8213042429785808297052c1a9800f00221c541f281090b01052e00787ef23764b64352871500224adc0e986a3072e0db490383e50fb62c444448109001a1644042909920e636c2008c8890212003c99786b923761a943f787151d1e16740b48e1100224dd40a586f30b265774a92882102ca142c8ba834b282e4e4c2c0414b9112003c38a8e8f0fde00449ba8e11029605ec0bc84a51a3105ee0a5800f1c22222499786b923761a943f787151d1e4b640f681d30e622d520a5c1091c8e05ea08cc03d0231042600787ef1d1e052c99786b9021205be06780b682bf054c1ad8ac70ca62eb20a5c00f02123a3c99786b92b3e1fbc316413781aa0364acf4109801e0424332824f26fd042600782b72b3e583437b859d0d4a074c2cb83032c1e128caee816f014a46ec04886651bf60034886815e801f003c084959f029604442ce8e8f2b2e3bdc09b862c82bb057457d8b2682bb19243268b28826f074c41a960c801f0424acf814b1d1e04dc9198719001e18b209bc1370212567c2ce840b240245d20a5c59d09be138c239413790520426747859d021204dc0c895dd0b2e1bac8a08010826f1674084963502b90426747814b0e325074084813700222c4416585810a520f9490182351a1e4e948904137829604243cd84e7026e05ee1a9858082eb282459f8101170104260a5879b24663a3c08480cf0245057e15083ba821316742bc814b0e32003c2e6941b0f36507408486bb02d2139c2cb8593032a064c379815f0f0a0e049bb8f032a5d057e9bb859d24f61e6c38c800f0d76139c2c986f30af2507408481690e5254bc7c882a102be3ad434e415f96da12fa0a5c14b02be033c77b87430e821bacaee81cb1d1e048c1b6859d0b260d347c9921908ca1a7c0068189014219a40ba8385066105d625d929118b2310c62483891b2d057e06781cf1d1e05d40da82d509ce057c1eb4175839e1cf437595dd03ea06542ce926f0e7a1bac5b696330815057e4c981f4829716740a585970b26072c37587410d46003c39e920702d6052476786ba8297052c3a1873d0dd6577490395c102ea057ca4b917482eb02d4767816b1dd1057e0a5926f18e1052e273814b019e057a0b9c8071575057e74790cb036a4834aee414ba7ca139c2ce800f0d6a0b5437586ed2bba052c9308f392b9e009c14e84848297139c00786eb2bba565c35a86e90dda0b4c9f2859d0296267c638414b801a167493b8697032a0eeca10815f02962084303415f993a181a0a5ce8f0b3a468421394ad0651050632b864f153904de2738e46826b048c6884133a14e0112021c043141d04862d38b0e822f1c3482d41078a6e1d6a077c4390afd03ae2eb85250c2d037e0ab811681971be44af40c9801a2e92036c06d1435030e53a8a8514ce2a1c1b78a828183426492c409b81fa03ec5d1406d810e01b2048d213119a06a2045c55d010b00342534073a42613c2036ca2906ca291a02fc5cb1455010e3a78a1e807710f42ec8616805f37947ac93988027154c00687c90cce1612008d015001f1cf416a87408013029c164966a800300bc01d8fa7001e002475f801300021f1487792130032392c6ca84bf001a0044509817d0306040c7b58a5b039645240cb812c805f00bc01d8fa70b9a4372017c04300763e9c769802e8087010c01d8fa702fa004472581a10346064c8c390ee808700ec7d380ef005f010c0048ebf1e320374007902f205a0fc4269804b00763e9c02c805f0f16210c3b48f0f08de161c33590330b12))))) (q (q (q (ReplayFast.packedGroup 6 0x14e988866f1a7a12ea028d41d0381002e8fe8d888007000c3a580030e8e25fa001c05911e20034164800b123224c402b8053000603ec149897300a201543d387f523b63ad44a0405580b223c4006893100a6000c07d80550319016602c800b0e9e24aa02cc74f00b21d444e3405980b21d3c47f405980b20034001805100aa014c02b81df059203ec3a78293030e1e9c3fa91db12923ad44e74059801a000c0288579061e15ec49a400380060224482400b800602640638099001604c404c8051012a15dc02a805300b225bc4b485b10a424cc40f088f080b3026402880950aee015402c80530ea226e4290887303be23e204ac099001a002c001805500b2014c04b89391262240c0b780950a3e0794439409781320144386800d00161bdc001805500b2014c02b809703f204740c089af2a26259c47a81e50592063c07d855510e63a2c7508ead1286254428d839904ea549c15a4181a82a04c619889ba812f02640018096818f031c482409980a215ec028805500b202643d387a50fea44c440581311d96163c2908579135904c6028800d0016000c485896b127226bc487810312a645941d8894507022d5a04cc00d0016000c02a80530262026448589391fbe26ba098c00300aa014c48289311fbe259a04cc00d00060154029809903160c140ef88f481330034481890905fa2392044c74f1221002e005800d001e486c498400b80a604c40058089031e23c43a88089801604c42c3805500a60b8404487f90f5602640c6408981324592005c089001e002c008941d128d002e044800b283a1d444a041318006003c04bc90d00061d4448240898006022404b800f018f1d4448640978112025c02a800d001e05bc04c830311b2021c4a34099801e00340b780fb11f1025e3a88088812b003449a40898b0e000c02a82e1120a0034498890f10261eac0c088f08007000c028c9850e9e2772001c329001a000c1d986f700a216b417a405180a20254006808900a21d440b789bb05fa544a04ac75111f1023608095128113003400186f70111014600186f700a225ac00680898112477a028c003001a24c404481c912ce0bf4478400380061bdc0be808d01320254028805500ae00343868097297e066c77b926f2b2e0e340ce8e071eee031c2388239036a3d4c10787eb02624ad42458f750b0e14a42e185bb2a2605bc4a389b9110e21b41bd420f9c0e015402b86790a2a46f47ba8f710b8625bc49282db138d031e1ea80c6833b1a0c86640c780a202dc0638e068337025c386800303364334341926e8337067402980571dee565c0e983d7010e0e047284097801a1bdc04b819b052e000c386800d00aa016402b8f73219a0b3410780890d15083e02c805500ae3dcc00182972232084410784991eda1c3486680970dee433c68d922f237a3d7c7bd82e307c63dfc4bb870d0dee015402c84db0e523e343088f9485c725fc3a6896e852f000c04b870d001a1bdc02a805900ae44e414b8f731f0a433499090cf093648bc8de8f691ebe3dec1ee89191262086c4b9866727510a5e04b819d801a1bdc0cdc19b033a0bd204bcef700a6016402b8e571c4a025c90340038dee0164029805700060a5c17182fb1cae389477b926f2b2e55140c2802501e6206c14142fba97e0a5c00186f705f6381c38681391dee06140e142fb85c60a5c9ce926e85c71364001805900a6015c1718e571c4a0e8477b42f581121ce204bc381012d0b8e14b8003297e01442438d8104ea381c0b18f28852f0ee417d4097810e39aa001c3b90dee00341718003001a0bd404083b90dee015402c8057012e16b4b26942f053653047b9409780aa016404b89bb0022544c0b78ecb226a243a04bc297012e0cc63a8896a812f015402c80971d950a5e3a88966812f025c3a88930812f21ec40a890f00171d444a6400385ea01d403d808107720a14046800b0006025c028805500b2015c1a2834b29823dcc14b83311ed23dec2f882210f7e48c2198c2f506960cc42b8434b80f6263a198c051077201ec03a834501021bdc02a805900ae53047b9829b2c9a48bc1984345a14209d418483a907a204d2198c05500b2015ca608f731ebe0a5c7bd83e712c625ac4b38c6d12f10bd60ce83b90dee0bd439c432986520cc2199c00f29810ca61dc800d06510cc6006857b0af20ca41d98333066224d2199c93d06660b2408090570606003c4a9433380a6015c47888e711da243c40887d9200223fa198c05500ae259c47a89ad124225441b8890f2562203c10d88011366379475a894286530224a26430f860a1e9c3fa8861061e040c2a086dd0a3a0c5416488f6861f010c9818936860b01540298fdf031a03f40214303a14a243a17ec10120ad0bee37b937105eb003404442e381124dc2170c96b001e25ba169c00d17c103b607694b285971bec2c2401f802e007a164c2cb05920d9c1b591828597022c1648367010a05bc2bc836b0cce0efc1658bc3177a2edc2bd836f17690b2e04582c906ce0214332836b177d0b26165808505920dc404580870cca3092165c08505920b2c1b8808b010e199c611808b06e2199c1df82d30af2021c60e857b06de306a169c579010e314462087270af615bc61d42cb85920dc4043822303250b260438ba10e9e0322160d19b009e031c0d742bb84a20d6215ac53f0235) (q (ReplayFast.packedGroup 6 0x4c1a082c2831abd025612a860280eb09d41d9869505520ecc02d807500f60d140b38163026901fe3909405001a01fc0ce88d3053e2dbc42f913f23fa0404873407f80fe02542d492610e420db48dd8105028219a40efc0850382375a0a0c5a906da46ec930826281030ee40ed842b2aa6020469741318b5223f204ac747012a003c09840958e8e090c0ef807f16de0034873836d074a147c04a82b50525025600687210586439c1b683a5084209cc04a939525a6050204ac8d3012a47f2121c1df06da1d1c5b7828105ae003439082c30da60494203824285af2dbc0ef82d722b90a0600690e703be0db48dd828105250b5e390800d21ce0b0c8f381c50e962e6c36c8cb31eca3e8215ac6f90d22553a0efd41d03bd0a7e00782978e8e04c20efc00d21ce1d1c14b8045052e1be4919807f0d2e077c7c9922507a65a7c2858b0b264a139c91792f083bf1c840ca829703be003c369819d11a201fc14f874b1a0614dc18e429facfe100405380a90a1a2c2a14bc00d033a234c11f808703c901fe03f823f05ce0a5a03fc2e7001a003c3a3874b21ce1b648b1807f16dd040e1ca90a280ff040c66e40798fde171434d9233001e13d428580791bb201fa14bc00d053d0a4e8ae87470e962e6c36c91b5067633d2147c8690ffa0bc47aa812f067e184c2b042838e9e041a112cb43166a2dc40b68aaa80af3ff402b8e411cbd020e34b8b37026616ac22f8423010506be0d79339036503f60218abf01fa2f3a10fd55d2a2508467ee828f07b20f6c7e241fd948e1d4454641ab870215ec0034139999a1d3c6ba410382065432034c06908fe04ca083c139197e041c3609664827304e465e810719861d1c75a8cc482735994a74800d176a330c32285d3020e1d34a89800f192e15e465b853708721c1c8f882f302f23172083c13915ca2b3c0d58cbf03fa32f42e98b6f198a306c384800d001e2ed41788a3d23b615e408387f08273306c0fe8cbd16de331437b82111a12317417b81ab197e0894661800d02722ed472e8b5884232b3c0d58cbf03fa32f42e98b6f198a325c60d8ca913ce222c0068579001e2ed465b8f55197107f65b78cc51986325c0d58cbf0c9a306c333937f147a03bc10f8cb68357599466181ab03fa1c3c661866504221caa0feccc3037600345da870f03fa087e2bc81aa83fb28f460d8cc3196e15f40fe8807043d089600682c9147907f6386832f25d228f465b812f001a2ed41788b59001e0b2464b82250fe221247d08cbd0cce4fac66081fd291632a4a608c271a2e5424326840702fe32fa0fec66727d64dfc64b870d03fa4334792864d197e05a61248168844b003416487fd29de44f210fc2f1001a0b2497387f10ffa150a077c55901dd08461088cbd001a28f4164870d0af232dc1c08c1b25d204bc64b8653192e00345da8cbd0e523c5c10d8b59027210ac22491ca8423003465e8bb50e9a04744039513192e194c1088579070232dc51e870d18364ba40978e88842332f40068a3d0e9a544c5da800f018e2b941c08665183632fc8ed85d30fe23d542bc8cb6841f34147c941fd942233020f5c23d2a8e594a0f2c84121cd077e260804483935394191419d847e021c9ca419b96a61d1c5a8418f8df2089201bc18f2769000e0018036824f000c093418f80061d520c6c0030ee9005600180148317000c4674187978e4a82087c80b2262055c0878f228303103c10f414b83a63bda095c43b18de0a0a063c01119ad028e3a780a30302311c543800d17e615e42bd8d6d10da355a051c0111d6a360a008c0a3018e00345f9812b23f200446ab841102962a1c18b950504360bcc5c68c8707020c641c7414b818e028c0068bf3025647e40088d570822311c1789505150d04ae0438365188d031e3a780a38022031c66e91f90ca6003465c8bb916b6104410d93831126225443287fb0256307ca1f8363014504ae0068bb91972021c63a8312818f33740088099018e0bcc1788c6102f2307a063d1f91972104432980a306c62904080892715d21d349678cd5165a336a051d1f9197210449bf866519b2452c449886526f2290204cc00d1771004600881870af6031a008c187002215ec00681ea8023003416491f9030e00449bf857b0aee026405191110cca4bbc0958cc7183e0bfc66c412b8e9e061a051c5f1001a001a04cc00d059247e405180af12da26f40fe851703ce5042008c577030e02648fc857b0702061c32980110e5204ac097874f183d04ae8fc84ff0e1a4ba400682c91e9e062c095814d1e0e13640f085be802347e42bd83810e1a4ba40c3865319aa311409790750e522c640a5818b09b204e40478011171600bc6be418b9a82143c7a7414b988a04bc0a58d7a813315dc04c41878af6060666e87511afd04c63a58cdc81db0ec41a040c78e9a2a0204cc74f198d025e1d9944c80fb011403e88f30265025608084f281130a241468ffe80b30164145828d1b9101666e082891b85015e7fe82d70516401202ac34728b246ac83980ec80a7003429d940520124a549db851f10c6219c432884f11561fec24b84eb00a606446d082c300aa19bc34f92250e7a35dc38c8b7d18b1015600681910db6175c18a84bb0f2e17da029d295276e218c427849709d622ac8049405001a1b0c3a78bc519f6014c4b286db09761e5c57a8085124d) (ReplayFast.packedGroup 6 0x15c4fd8b0b297e3ad425f8d950102044c0808b348467126415f827683ab1c3422a948d26fe0d0c0ea41f584aa047a00dc97b0035041608281b283d34dfc321800d0086003c0088081276e218c4489383241d006e386801b2b2e1d042e681e9242606a40a2805d0a1507a693784e3074506c610d831a820b0ecc68c406d801a28145c28105167621b49b78b49283a2d3a00dc1b126fe04ac386874124de3bf427195970b9206042bc857b001e003490092132d22034c1249377009e02dc00d8019003a0f4429c83bb04660c2c0fa81cb0cee0e8c08885c70c16057c4fd806d000a07a417a86530e9e2d7a17acb7f17122cf44368b4a83d33af476292f91dad06c693784e32b2e1c343a0812b001a199408896910746142c16383d1077504ae0d8812a82bb05740c041b1849e094c9bf412b801e1c3490982a103d215e417d874124de565c2bd82f51bbe138c09585cf07620e8476788cd03610bd6b4a921303d21c3415082fb24de1d0400782f5263e173c1e88311273a144c9e284c485fb1a0c19942fba42607a406980cf0b9d0bde83e906f07c63f6a040c57b0102041a17ac0b724e254aa036c57b001e0044386800d008606fc03683e9279901b6021857b158e01b45d641e98e6607a2077cac3157203bc564409b958e2eb404d86ab034227ea176c2eb024228fa175c00d176e334451f82ed020e040417582f485db0bb4668857b05eb1d3466442ed99a21d1c66942eb8a76003c29b801100fe334c0c0950d183a1b0475a813919963344208847885c7003c008400980122922170c009252508e600482388257002409542db801220120e1c00903850b5e004891685a700241a842cf801250ba08dc00902350b2e00491ce858f0024a1542c58012471215dc009223d0ad6004918c8557002486442a9801244a214fc00917dd0a5e0048846852b002458742938012368a141c0090f390a06004856884ff0024b00427780125842139c0092b4109be004954e84c700243c34255801250d2121c009257907fe00494fa83f70024a4041f580124eca0efc00927b5075600481fa83a7002430e41cb80121bd20c4c70b11dd05d60048738826700246dc4121801a0b2206cc009203103568ca813f0a5a155a056c09906da177c099807e81331d2c04c40a39a7629840978c34813301fc006800903024574a50824706da4a4c32a94a10aea52ac39080850e4a079446940938012434a008c0a301aa028c056801119ba060406c84fb19561a5c04995f919b1024e05180ad0302024c60f8a410af2331c097870b0af614dc08384390ac221ac3f9953f013103660c080a3015a004466e80d919b219340498c1f0e1229042bc857b198e14dc09784390ac221bc41e889d21763124203812519b5036605680a3148200440498c1f0cc20034045857b0af22ee408385371e550046051801119ad024e05680a30125035687d8cd48023004405640c78c9a0602051c0a30159030627d8180815b0a5c94a40939d6a031a02cc1210013035402c81810312024c004872f0df21cc437b86fb0e5a1bf490980730556426406c80c11b5a36bc146825526ae178202cc1810312024c004872f0df21b8c39886f70df61cb437e80cf2336013cb489213003600fc12a82ab03a605d484c8059230e0b3c13e86830396214c26285ed2b1634e405080ad1bb5074e39680090e620aac39786f90dee17846d68daf1b6600142fa828d172d073ea89908102dd024e04986f90df6073c6ea818103a6117422d8dcf247a37420e9c0091b9a1be437b81d31bad073e0048dcd0df21bdc0e781d38cd23714126860b00024be49098daa839f073c9008dce839f1bdc37c8dd701420604004845903fe37420dbc5590b01036637d86fd0239016600480591b5236941438da681ab1b8439e40af88220602056c1810e5e1be437d872d1bc2115c6ee842b03b61e4401f83fc80130024b3640938dfa0b2437b82e71b11002612980ad036e5a5c9c4800921d2024c13193be80131b8c37080b50011024e9c496970dc61b8406c80932a060bb2056c0ad036e1cbc37c87310dee1bec39686fd015e39cc06a81cf03a60754129808b03820b2c0ef8dbf1b6e173c14a960d028e345412140d58fda3ca2057c6a5036d02b691981b70dc61b8437380af015a02d416382c505760022057c1b70e5e1b8c37087310df61bf405780d5047a07d447e80b70896094c31e40af836e1bdc11e80af0596098e39785ce815f1cbc37c86fb0e5a036413180af088a144a131c6e30dc2024c21941b7836e1bdc37c86688487047413b41b781161be437b80a1049e375a0c4c6fb00fd060600690c5031209cc3a783bf18e62ec475a81b7182e15e42bd82f10a6a3d9c0834097812e11da0bcc18702dd050690988cd0f9904d6158803681034dfc0068181031215e4082800f00221bdc08b814104862f6c021866509660b4c21c8263174605e413785a921a62cb40408333026909be0068bab001e045c56082eb02ae3df2121d37f0cca0414007801126fe00340c082430c8615e408b84b30e9e09fc6a88d630a421c1c13185d3187605e463f82f329d247c2121c74f14e1060604382c9097105069bf8579020a19940a081810486086c1374263865e04bc8888f2c848700349514181822e15e49bf86650966403a0a0c74f04fd04d66058bcf0302))) (q (ReplayFast.packedGroup 6 0x4cbc173438984364bb40d8438585c6148417892e70e161fc43fe965b0eb644f417385d507090a3e0518544840f1774331860080bb002c164805d00b6081c00f8e08817f148414740bd817e02f476a433386660ed21c2c39125310e0e9a085da8367154c0d9437b886a4f121bccf31028e3f520b8c17103f50dde5458353085d0dd6377852728150dce0d892eb09050dc62d3898084731fbc5d7823922ed0606231818086df10dc0c0436d88ae06021b5c45b03010da6204818086cf11740c0436588b206021b0c4ff03010d6621c818086a7194c0c043518b0e121a1a6c587091105de2c381768697161c40140118b2a00421a4c59b002105c60b8801082d705ac00843478b3e00421a2c59d00210d062978010819f0c64067420f8e2e083a19fc01b09ed017e043805e867b006c26c405f8592017a19dc71507590cce2f883ae8663064418ac74f21d5022618a80891caa0a1c7304089811212da194c7291fa108963a8880681fb003494c804501fa256409b8224864f411c82185891edd0c8e46685570af90c76006831c86431d44176431d84fe10c218dc2d7250d04de10d91b30fee1fc4455880b05e604da18bc2f305e2036218acfff1c860a24803430f81f6002a08ac70b022901fe04c807f2bfe39d40af400f8302501418790110622003c181929918320042189d4292aca17ec43386db28590c3e1878311a80a06042f89011001e0e94181801105ce02842088de2861f50140c09299202200340078f9306060044208851f00a60c14aab82bf01260c2a029c18120220c0c2089405001e004494c846b00a50aae34d82aa8617501400780110a3e00340c882c305ea05ec856816d032a0f34056430582fe1d3c0c24045808a3fca181c0452a150bfe0228b2480a701140294267808a099a17ec0450bf10bee02285ea85eb01142fb42e7808a12ea15fc04522550aee022912c852301142cc4279808a31e2123c045103908fe0228348846701145564225808a24fa103c045122507a602289de83cb01144ed41d5808a260a0e4c045130d07160228d768387011463541b5808a33a20d7c04519f9067e0228c36833b011469f4185808a32d20bfc0451a9905ee0228b3282bf011455b4139808a30aa095c045173d04360228b6681fb011449740ef808a364a06cc0451829030e0228b4c815b011462c4099808a2bd2041c045167d01fe0228b1680fb01140cf948b1fe501a614881a8808b01f4022807f08462cdc2d580ad01b201a40068721024a020c00780c30b05011604c804522b903660bd807c80d301fc034807c819f0ecc077407d81324572034c07d008a2cdc96880688133033c04c808706ea03f41b64099813201fc06c82070b5a033c1dc819d11a62234167810d1a06354c0c040998be20262086c7470219048e8ba8010822712f40e5410d8e96036465940fd85c2091a06cc0cf0d3601fc2d580d90e4206540e2819d11a61fcc13c91b701fa458c07d91fc81fb033c34d872107720022067c2e70e9609e45cd80cf04361d1c63482f323661f943fd8cf511b606741db40778fde1714919800f0b5213d480a850b00ed033ea50807f01fa0ecc2f882bb0aea033c04c40fd8e4202142f88247047e0674469800d03c903be15d80cfa9060f341b99117019319ec9a740a3881a060204dc30d094d025e0e0871906020f3418c81c880ef01dc1bc81ae81171a7415d408180fe35aa036d07b203e0a347404029a61a168c2ef8254803700a4333806d2c6e04ac014866700da0084acb8e2b04fa4dfc386857903aa4444937869f003606042bd800f00220034909824f02fe181430492ef021a044437785d10de21cd42c680a9048623340a880810226022c91a8b4a81172dec04595df09f6221485b83611731022e19e864d110a2e62040c35b02a60204045864d0272028c290812f110a4a42045c08b24860322045c1011a6e30ec53795391aa10206021808114fa2a84515953914c502063a7864d148d01b601486670af601b439985a7007e55aa036c01b04ed00a600d857b057e0754937870d0e82006c2bd812b001a00a42d4932503e6393c1d988fd2426025a014c12b235a15ec006811d01024dfc04581d524de565c386801b030215e4095800f0022026c25990fd291a58fc25f802904fa01b4127815e813704ac006857b023a02049bf808b0af20754888926f0e1a1d0400d8181001e00442c6824f235209242e785a7019e01b40af849b240e18f4190815d01fa026c077804281fb3b9c7798b0080db003408e89fb16f601b477393590449033e00d937f0e1a1d048d485cf0b4e093c2bd800d023a15e40ea911124de0604095800f297e070c17e818502be0c844fd8aaf15661b2a040c57903aa49bc00d81810af604ac006872908aa199406785cf264a169c08e842b2426094c040832701fa27ec9f28056810304ac0068729010207540c082c900be044c3a781e90822291207ec11d064e365404d80fc819f1c340ea926f0e82006c0958e4f0f8a484c06790792d22025e15b81b5024652fc965809683ab0e049bf8eb5049a08cc37892330af215ec386835d136e46540ed81d48467006c2bd82331d6a0afe21585a704ef1f142e74233801a1c342bd81f507020756043801b030215e4386874124de0754b4892130256507400695970af64dfc19382530466) (q (ReplayFast.packedGroup 6 0x506a031c00d062900ee00684a7280a46ec006833105ce00ec171805b05e6018c032824700ce011494d874f0ba60b8c0c282ed0e0e1484045c23b22a9019e3a782ed0a42043c3f8830f236d019634a8285059e46140764063850a0a8c03180ed059d00ee0068315280a022c9f5864300b600ec8d987f70ec21d3c08681d501160c1406a82e305e6030436882dd05b20194203812480cb1fc440587f7109e1a442ef8387093a125c144806708ca119c23483930f521a341bf8201264100ee02d838723760b9c3a7810d03aa022c18280d50d2259fc17182f30432085409293eb080e190c060831f1022063c09c803b0da222f4425849d092e0194145846708d20e4c80e83c306fd00ee18f88771022085410c82e300b60bcc16e82d9050e0a341c9901d093a05640ad83bd109a238c7c9889b026200ec2c585b706fd022e02d82f3008a46ec1738e5d00c101ce067917c80b70e8c02d8195031206740bd80730766025c0ce8195031205ec039805b065a02b40ec8305253211ac004808b046604c400682c30016050c0978f2f072e505c796932f04e906760ca818903b2037c02d82330e9e02640c282ed001201cc290808b253211ac0ee832d02720bc40ce82e70fde0d44042800b028635ba0eec0730766025a0ecc26f05fd06260ca941d0311067e2e0940483130034198818904bd062e471858e8313016c0ca8233001602fe178812123b61fc409887fd10d21484385913d025e06243ad82bd041213742af80bf03b207742db818a80b709dc02d8194822f0404005405ba532045c02d941d0546003419883b1280a0c1409882e3230a14842358699008a17540a7874f02720bc4a9c819d0d3e0e3a0a7c0ad035e1c2ca22405b801a016c0a7874f047d053e006833100b60c3c04c41178746501402d9299029e1a64022830508d6175400681170d3e19bc18188a9115a147c209927910c22144a8c83c70d920bd20a7d41d07624a640ba819f029e22b4147869f022d0a3e2358b8312ca01140ddc1bb05cd053e006833100b650741d88175029e067c1818865051d053e00682f5029e0bea0cfc17f029e067a13bc285001a1a540ca8331076209dca0285c101da05d213bc69507624614a02427586b20b9a137c07300b611da119c0df04660c6412fc0ad04731d3c09c4233854608cc0398477010a002c1818101047108ce18c823301be0a8c15d80ad280a0c3416182a3010208e6a8682e284670c6406f830d05461d3ca028303046604e417180852a19053e2d3814e8437501cb0941f7826e4a620f8c2b30c1106d67fa8fef0b123d820d3c70728050686171828505e612341c387352baa0b9c383818f149e4a620c7c2e30802177c9f58125014e02a413d868b0d1a4c840d294ca81ab1a7c06a929903071a841c740d5891a0b8c34f83870f521a441e2833b05ce1d3c246869f0d424a643d4818f0f36030491282ed05c60f1409c8117010a0d6400581c1025e424479681f72c1a035208bc1170e7905b617191bb25ae4a62039c0730d2200220a7c00d06620d14178814f008a063c0b69299030a041c235851f033a060c173419d8bae447498841838e6657520a7c305068a0c0c28f800d1a52104c3a7814f04664a641a9951e82db1d3c0068d2902fe05ec04082c303220bd4a02834507c2147c0ca941d015a028c0b640ed822e053c006818f008a34a43a7817b010203bc161812b05220d140c18195061603b20a7c00d031e01146948733030a06bc0ce81b50b4a0d1408b8233020e147c20983c710c622448a5831106260b9c10d964f029e043413a8238833b1d340d7418fa80a033e2d280cf033a1ccc00685df1a52045c0c78099046606140e181a723c2441c086419d819e06740d38194833b037c399800d0bbe34a42d28117031e47843a7817f02f60aec883812a81bf003419840cf801a0cc404283450b4a34a406780df0e9e026206fc3450b4a037c18140cf82f6037c040407380e65012064c10106e5022e05281f102c64c6a039c00d04de01ec022805b07660b8c04580c900e602b40c882c3057e50fc17887fb0622071429086df23760b9a039c05b076609bc03d808b008a033c18a826f0766016c03d808b019201cc022809b060a1d3c09c810708260d4c12f40c986560f3406440cf80e6016c04285750016033c18a874f04360bac09c870b025e50fc17881a10fe20b9c3fe944321450506273917682630bf4176407b80b61a4c03e407380b604ac030c74f021900261d9800880b750740498073054600341988391280a026c14983d10766002c0e0814300f6018402d85cd0261016e02d879680c3011405086691e6a422c11d819f025e067202dc05b00c20ab2098c0d3028101ee90085a904ed01ce00683310722501404d826f05c60a4c1e883cf008a0e7433583b30262045c39e869f072e070403981f3202a173435b84e905ce0c144b288a9111e218403d840722964edc040407b8766365403d8df105360be2039d4050b5200341d9807285270a4c1ca874287470b8ca024395874609641c88045073a175400683310d3e19c445488ad10f20e940a8816b072a003c1d488850e9e14840e243a9833e54ec0ce439582720614a9c8394874b0ecc78e83a6872b53341ca43a3876626221cec07525310e5e2738350872b041c15182ec87230ecc34c8008871f) (ReplayFast.packedGroup 6 0x2aa034d513015e544c034816e810b000c977835901090236001801b237d022e2bd8002810b0ca47f540838af2000a007cbad001d020613f824080ff0db476d407d84523a5c1b2807b95be588203cc47d000501de43a800280e702bc7d8406980c250c2033c66700050196a788cfe80431e440104063a02647948354061811a05ba02ed3f30005016e9bf800280a301444ff405980a6014411b405380de03045ca405196862cd45ba8b7311822aaa024c1330a1d011685585891f1100ee846909f06da4252017c3b107660832007c00d03f210bc08e8ea48017086ca3840098cca000e0058009053a000a004c00d00120724005800f008a0614211802f04da429a017c009008a0614017800f0546002417683a30a4201140c281af0076002c875929918220eec02c82e70e0e0d6435085d723e20bc4a0e8138808b12340014009a80a0024171402f8016003c21181248013000c017874f0322003c15181c50a420024005823f214e1744a0e814e8077003c0058643018e440c173402f8016003c00186970b5605d446b83ba8017003c151800b05ce00bc1ac8130805f000c0178093001e0a8c0988049008a0034001802f066200ec005800f0cd2028404282a30b561a6c25082e700a21d3c0bd800d280a014c17140518e0e0bcc2e98099280a0b8c290815723e23e3c34f931902ed012601d8194805f00ec0ca80df00160284173800d008a00bc15f82c3098500be06f800b05ce011403082f3010a3972005c05b005e002c049800280175014022803b001e0a8c001808f2532175406f802f0e2a0b8c04d8521001603f403b8317009204dc13c9308809304340cd8115018500be38a800d0076003c00180450546002c0428051013a00bc1988049280a000c17182ab048e03ec1f0838512b201e406c4049801a000c19881c9280a012403c81c0805f021400683bb280a017406f800d077602141718063001e000c2d5802f0329018e04280830336057c13383e080a3003401d8045237601441dd9299010a1c5402e81950e9e0cc409b812a80bb003c00185ab001a43ac086802f038501468dd800d00060cc402481c104a25a5403c9404809346ec042800b001a003c00182a3280a0b8c1558247039a03ec05f805d00f203641f081388077000c01d86930092593ca028103058d012600680030012003c2d582a305ce19a4050804902620214028403b810a000c004800f0b560034151803b05ce19a4050804900b601461ac80512125016e00782a3026100ee00782a30262003c151803b08ea011494c85d5001600340018009280a0b8c290805905560cc403f80fb017e08e40a740599d1a00ec00180090d4a0f3c39a800d0006003c11882a30b060b8c3f780e100b2206416840598006003402e837080771c5400782a303820c0411e83cd2ca607ac642934f13a20ad2007c00d001e0cc2017c00302ea0b1434b803a801301ec004400f8b0a06dc001800f00b208cc098400f801a00bc2c281b7000604c420f800f24ee0112017c0030b0a024c01782e3001604840ca92d5060500ee0fb8044805f0a5c03e4003833e016c006803b02fe064407782e300060a8c04082c3022e025a001c06300760714032812b01de0b8c006819102fe016c03380f7035e0b0c00580f901fe000c94c802f04b201a40568de50ffe1fcc7d08045024a57040a486b304f501a602d803b00ca04ac12e825b035e03bc171852102fe00340c881e503d2100405380a9017207cc03987f12262202c034910b02a206a40668b0a80d30f041c5818a805f00ec0d78065025603bc006819100b607a401780ad080207cc03987f70fe21f644058f23203a05441ef806880e700ec00682c300ca04ac07782e30a4206440bf81e900b646cc15f8045034201ca017d05f1bc9000e0808081035e03dc0e2852105e607942358261000600bc0d38045015a0b9c085850080cf00ec0e28065025603bc171805b001a0644179817f058646dc3fb87f11156202c033929908d60984aa494230ce5019e033803b038a003401d819100b60b0c8db87f10ffa06bc005808b1bca02b204bc0a32159022e01d81e900b64fac006819105860bcc0058f6701020694092406780760714032812b01de0b8c290805b001a0644179817f008a026c0d887f70ff622ac36f816d05cd019601d80ef05c6148402d800d03220bcc0bf82c300c60b840d19299008a11ac2ea8065236e1fdc3f888ab0eb62e0c37f94dc80cb00ec077806305c24a640d180450baa34a40d782e30a42016c006819105e605fc0f480f700ce002c08a80ad09ea0b9c05087070115018e01d800d058606bc07782e300b606440bd8053847e0f8201dc063007650140328045060a1d3c04b805305d9025e02d929900ca011400683050e9e43ac17981c905c611ac2ea8521012e54e43378139115222bc38c87410fea227c40a873d0e0e0b9c0678a310131033e1de805b077234a404d842901ae1e5a04bd2990d3e060a033c1f317b1019618281a3253206ec02d82e308d64c4445788150bae1a84006874f0662026416f8a31077a3e4c098406380765014030805b00c60bcc94c82610016021403283031ece04040988b6b0415019694c805b00c60e1c171830508d6021413082f3054604c429081a705ce1c543f790cd026e0d4402290510cc6070422092530686)))) (q (q (ReplayFast.packedGroup 6 0xc92007c0cb0001000e1b1800180b6019c00b80010006006c00782410afa03341fc82d2802f000400780c301ae3564011835d2726005a011c24d00b5005e001801b0af9001e07e834b01f2584a001c007001e00341518002800f000400d8017004601dc21882a30065000600082a32d22006c007800d01b2001a009c75102e50006023801b0afa016c0079691006e004c00091c3049a15ac02b835707f607bc202805d046d000602d82532426003c0438035049a000201ac01b006e004c021836d0069010e00d80370026003c0438043201a41940be8048806b003c043832f20ce403c01a8e68808f006c2be805b001e003401b8013008e018408f824d04950186007808700fe3b62023c05b04a6484c0078087001a0264023405780b6015c31080ce808f0934023800080bf0bb413495e90839017600680610a1e0494009810100c9012615892130ab2003c043832f27361f1c3b492091cd2399c1b69157002605847384047801e021c1978ecd000a00d475b40438546003c043800d023a017c0858ed88067003c0069691000d003e007835f001a025c90995f501060cdc0d4805f0066004c08783611c120432019c43f21b2006409e401d86c201bc659400f80ee006c0078033003a00ee3a782a302110076007801b003a00ec021874f0ea2011a01dc57d0026143c07c8084803b02f4727801b0afa003c02480930026010c039800d00b602f402e82530102007402b80c9007611c44664057a386113a01dc05b049a000490982530026006c0648471009e037c16a82cd003202c401d805705420d2c30a81a9041a3f4206fc3d7028a0212064c21106da045a00ec0bd003a0b5c298804f041e029c91d4093803602f40a640858e9e017a039c05d003615f405e800d068203340678573235e0ffc140831b06920c1c0cb4047801a05bc6278d8d05e201a45484043801a043a019c033008e003c00d800d00861d440c9403782c2033a019c0470ab2016c32180bd0092017400d81210066021495d81f901be03e491d4033803615642be80470242123429d804906b201740388f2d03ae00cc76d80dd054a484c7344033803615642be804702420174038804906b2003c2a5800d00b600cc2d580bd04a6484c4bd812d007a084401b80a7014a0f5c80d80f905b5011e02e855900e201241ac805b0c86003c00d800d05923cb40238129025e023c042814703ce3b6c0b78c4f189600cc459824d04a6421410e82170002419c1b481348093003c02e801b0ea2084a007c05d00360124176812704e20a8c2b8800d237e041c05785d300b6190c00682c90202032403983eb16ca003c0498cb28093012408a412799c61d3467a4115803609c2024c01b0092088c6104049801a0b242ac805d003604bc05e80711e5a0d646718bbf022a23040098aef087e0994024923a80bf0034151800f80be003a092c00d0a1e061c00941218a1e08dc009411785ee41941ee8fce822b33d41b08ce280a7014ca738b7481e71a8c05980e681e303cc07881ca82230b9403783611609043e164805f00860d840c9410d8e9e2baa085c361039d00860338020821308d41764103885603e418e40ff820e02bc0518cae808b011485840038356000a07ec14b000503e619e800281df14ac00140ed84d6000a073c1110005037e15b800281b33ad400140d78d82000a06ad4bf0005033e9378002819b3bdc00140cb8702000a061c713000502fe3878002817b1c3400140b98e52000a055c01301563b5405c8ef904923b0c75d82b10406484c00280bd051a02b48878ded2cc23bec778860b018e46bc9268ee7190102e6001801306c60422056c031051a1f1c8d187bd0fd208841a9918a8037006c00140ab849e004a04ec3ff0501026e0b48002806f1cd4a2b4013800600dc006805f0026010c00d874d0325018e1588154806f000c19f80030036026c01b8edf001a018c0e78013044a010a04dc0031faa018c01b800d0026010c0be809b080e484c01f8e6d03524134a79815120d6190c333818120260e0c41d88e1237206fa04dc063006e4224001801324263abca7986670665018e001805d013642442bd801300c60d640fe40638546004c1908a76806f000c01b8063013a4bf404d409d8006018c00693ff25fa0272050c5a31346039c065409d8006018c01b935b08a1026e00182a325dd018e001800d0e4e00dc332928d00c5026600188cd0cca02a4031c071089e0a8c9ff4037801a4244025805b2426466c04b82531cda09347ea8f31202641ac00081b905624be41b783e711b900ce2d189a300061c9c2ff82548027000c00d8003001a0b24047806306f23b7c01e904d20d6484c73688cd0172004c798857d0aa64224019805b0cca093403880012026424410192f9056213241f6836f024e08aa009c003054615e4a798003001a0b24047806306f23b7c01e904d20d6484c73688cd017202a4151811f01ce14cc06d93ff0af23cc4023824d0026074c00090132112424410192f9056200c41f6836f024e00da031c003001a0b240478fd5012e3b7c04c82a30e2215e4030921303c2079c736872b049a094c03180008133000c04c801b0af902660019547001a025c164808f1faa15ecb4892132bea06f40d4866702ca10bc19280c72139025e071811f0546465405288cc811f0cfc001406d80da) (q (ReplayFast.packedGroup 6 0xb40009103008200449de80bf001216ac14a9213006600340188231079607ec01294b1039617949e280a704fa009c00c801501de3f241b58fc48017008c01680012206010400893bd017e00242d58295242600cc006803104620f2c0fd80252962072c2f293c5014e09f4013848d01de0e1c005876b0faa272c0e38e2e80170064011802d0002440c0208011277a02fc00485ab052a484c01982a3001a00c411883cb03f60094a5881cb0bca4f14053827d004e03bc00a800b001e050c1be817101c207b401a860b1066468cb308446803f0024020801100020f2c0168023017e00340188231277a52c40fd8025220616ac14a92130066072c2f293c5014e09f401380350c1603bc03b400b80820044000800b27790066020801100024ef41518e45001702a49e24001805a0104008800b0aae0a8c00087ef1c89000600c802d0546000200cc0410022002c2ab960315b200b405f8041007e00bc0ef400b802a00c401680bf0546003404580ef008200243998737068e153c1038033003e484c02b802f0396179c2f485e5069a002c00c804f001e029c13e8027006e01440298198806f008c90980ef0112054c1b2836b1fc500be011802d006a4fb200fc3470e6e1ccc018802d017e010400482a321fa484c02b801f2c2603345d7802f1d72090a017c031068e007cb0982a3005a003c909805721fa00cc2a78733040e0054008800d011603bc01381b5046e04440bc805901f60d6a013c0310046022c1bb8060803f0a8c00c802703c50056008808b0082143c90093bc802300c40068011007a5022008c2a3005a003405f8031066a007c1aa85530aa203dc0088735040e00ec122897b006600d414f85d1007200c40458009151600bc01b837700b9004601d8009008200b405f804d061209542f282430fc60a8c006803100460d542a88011069a022c28783ab02ea0a6412c85dd01c6036c07b8245006a18ec34f80150073019402540158062008c016800d0116182c54589f506ee1f7c09d8c39064e2ff4454803906d2080c3fa808d002a011c8a8822e809b0034018811880771fbc0164031801200ec0b38399006100ee00483b30b5a03bc0d6865f058100c6016800d017e00241d9808b1ba616b407780410226154c90581de805b022c016803b006600c201dc04112f6034c90093bd0a2100c690982a3005a114c0318023001200c402f83250e0e01341ac90171cee41dc146820d005e027c15089f504b210bc35080ea8063484c151802d08a603bc01d80311f463f247f48e3d006a019a018d213054600b422980ef00120e1c1b58e391f3e3f148368031051a1b3401a8fab045a0ac410181c71bfa443c7dd8fe727ca3fb201dd213054600b422980ef00463fac7e58fa51c7e00d47d992f906b200ec1764065a42603bc0328fa31f923fa471e80679f5e0ac410180ad2d65019690980ef06ce0dac71c8fe11f3e3f14018828d0aa61b3401a8e9700d60ac47d5404ba42603bc01182a31fee3fac7e58fa51c7e3d8c025836d099a03147f28553001e00d403d95f51f66482415887691e160632016c06301de01040118009070e0a8c29d80a90166013c9e288cd242601c40f88019005a0f2c091813f2c2601f4287811102ba02ac7cc8f4f1fee051c068406380c600241d985ad01de484c0d9406380120ecc78f80410b5a0a8cb1980bd064600f416080e501520334073839f05950136063842e80830024379808b0a96151c02081f9296a058cafb404180461bac2a3854b0116152437782a3001e4ba40329213006a00cc302863d00ce209c02691490152035403e804f02ba00b403c804102223d3c7fb9045216e3a0483d8ef900da42e406e81b901760c94113806280cf008c37786eb00ca003c01a863d0a921814019921305464ba42a5808b0de600240588c0d01fa0f4403e83a702ba4f64088843f1e9e411403683392151013601186ef0dd6019401a863d2d22002406683cf01ce02dc1cd804d2181019637586f3054601c43f7828280130a8c004800100ca00249f5806e80cb019c004401d803a32b40608ce6806f00340464017801e02d405983d7019900260348017001a003c004808f0c16006c05e82a30066484cb4880351cca01941ba8113023601fc01b807280ff0a840a9820d00ef38fc7d98fcb25f23e92039c0bd002e00340078009006a39941ba811b2d220a8c0328113242600cc047860b003601dc1bb83671f5e38f47e48fa300e63efa03bc2a3017a00340078017001200d40328e652d22484c019808f0c16006c089811b06ee3ea47dc8f9d1f8638dc039d191055e081405640658de25a0ca474017801e02f400b808f2426019421a88cc80cb16b400780bd0209005e00b806500d3003c05e837a80cb01949098068802f0a8c007801b017a005c2a9854b0aa201ca00bc023002e003c05e86a3014a03f49e2801b0a1e07e4909822902220574859401780460a8c038800f003602f42038065011e484c03486a3014a03f404888cd00fa04440ae8ff7216e005c02f4073886a0c8a037c0bd001e03ca034c00f017a16ac263869301e50196007809280c3054c106400181360002001c00300d10176001838880b70254000405580aa000202bc4ed000101261a78000808f000c9734043800650c201ac249000100ce1278000804702e4000401786b2) (ReplayFast.packedGroup 4 0x1a440a485df21f20aa2005c001017a076c2ef80f0800b006c07e800f017a001400080fd0006003c00d80bd0856444c1a5847724c214640e8400582661a8a001c001003615f4001925d01a6145a001c001001a006c2be9213011e000c00581a90022003c01a8033002605bc0e780ab000a006405783671d8a3af476b80a3057100660d4822900860bc456940138002003400d857d2426023c001800b0352006405582e900250066000801b0afa484c0478003001606a40068361085e2eb475483671d610046000821e8017000400680bd023e00441ff934880070004001801b0afa484c019808f001e02f41af8bdd01fa003c05e81cb002207fc078834104ae001c1a580cd019e04141d081410e660a9c346800a8007000400d857d0de61bc40018015817a033402a85728023000400680bd03e9002e05e81a904e603c41a540038002003400d857d0de2181417786f3242600240058349097e004402280ff00060cca008c0010036003411b801d00071d4400185708017470c1fd91af23761faa004c0cd001e02f41cf9048800300040168e8d00110006b488023005a02fc020801100024ef49e280a7242600cc00c9103001216ac14a83cb001a00c4118801501de07eca5880250396179413e8027003e00bc0058f9f06d63e8a017c01f0046))) (q (ReplayFast.packedGroup 3 0x33c073838d1525001e000800d000a0474001800f01da002c34b800701ea180a005c001001a003c05e80810005001e000800d001e02f413f8021084e4742002c001003615f40018005011e561400780bd0206008400580070b5e444c131927f00924e4a005c01b001a14c429980e9275600aa003c001001e02f40018005003615f404795850206001c06780cd001a008400581ad0e6a0ecc748801702925754073400b8002554c9ff80a1250e4d22003c001003615f400680bd233a03541fa92b5005206a2002c00501fa003c05e816b0d45001600080fd0006006c2be80bd000a1f040058007069610ac13d906300ea) (q (ReplayFast.packedGroup 2 0x12400d857d007e098c93f9392800b0004002801b0afa03f412b800f06be02f4004809d0ae5001e0008003000e48f4000801b0afa002c001800d07ee0052006c001000e0904001400b8002001c001801b017a076c024857d0dde15ca003c00324021a5c00280072baa0a7405e805b0dde1bc42ef82430e6e) (ReplayFast.packedGroup 0 0x118001017a000c00280072226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38844 : (runProg 6 (evenMask 217) (s38844,get4 s38844 0) p38844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h64 h68 h76 h82 h84 h96 h100 h108 h111 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7506 u82 82),(R u1 Z3 1)⟩,⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5404,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z6899,Z2607,Z2607⟩⟩,⟨⟨Z293,Z3753,Z7735,Z293⟩,⟨Z1074,(R Z4876 u76 76),Z1074,Z1074⟩,⟨Z1914,Z5549,Z1914,Z1914⟩,⟨Z2758,Z7029,Z2758,Z2758⟩⟩,⟨⟨Z456,(R Z4044 u76 76),Z456,Z456⟩,⟨(R u121 Z1274 121),Z5003,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,(R Z5655 u100 100),Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z7178,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R (R Z4460 u96 96) u120 120),Z654,Z654⟩,⟨(R u84 Z1429 84),Z5275,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5821,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3413,Z7357,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7568,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z4797 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5436 u96 96),Z1746,Z1746⟩,⟨Z2645,Z6924,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3799,Z7770,(R u7 Z317 7)⟩,⟨(R Z1123 u82 82),(R (R Z4898 u76 76) u120 120),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z1952,(R (R Z5593 u96 96) u100 100),Z1952,Z1952⟩,⟨Z2826,Z7070,Z2826,Z2826⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨Z1320,Z5038,Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R Z5691 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z7228,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4539,Z692,Z692⟩,⟨Z1487,(R Z5314 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R Z5869 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R Z7405 u82 82),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7620 u111 111),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),(R (R Z4830 u76 76) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1787,(R Z5478 u120 120),Z1787,Z1787⟩,⟨Z2665,(R Z6949 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z4942,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1973,(R Z5613 u96 96),Z1973,Z1973⟩,⟨Z2885,Z7101,Z2885,Z2885⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4319 u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1366,(R Z5209 u96 96),Z1366,Z1366⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5725,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7270,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R Z5348 u96 96),Z1556,Z1556⟩,⟨Z2454,(R Z6354 u82 82),Z2454,Z2454⟩,⟨Z3493,Z7434,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3710,(R Z7675 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z4854 u76 76),Z1032,Z1032⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5513 u96 96),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2694,Z6985,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1204 u20 20),(R (R Z4979 u96 96) u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5632 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),Z7135,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,(R (R Z4424 u96 96) u100 100),Z625,Z625⟩,⟨Z1393,(R Z5242 u96 96),Z1393,Z1393⟩,⟨(R Z2213 u44 44),Z5777,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,Z7302,Z3335,Z3335⟩⟩,⟨⟨Z771,(R Z4734 u76 76),Z771,Z771⟩,⟨(R u64 Z1616 64),Z5377,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z6682,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7461,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7516 u82 82),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z4782 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1715,Z5410,Z1715,Z1715⟩,⟨(R Z2612 u82 82),Z6906,(R Z2612 u82 82),(R Z2612 u82 82)⟩⟩,⟨⟨Z297,Z3763,Z7743,Z297⟩,⟨Z1079,(R Z4881 u76 76),Z1079,Z1079⟩,⟨Z1922,Z5564,Z1922,Z1922⟩,⟨(R Z2767 u125 125),Z7051,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z465,Z4083,Z465,Z465⟩,⟨(R u121 Z1280 121),Z5014,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5664 u100 100),Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z7196,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4471 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1459,(R Z5282 u120 120),Z1459,Z1459⟩,⟨Z2310,(R Z5832 u120 120),Z2310,Z2310⟩,⟨Z3422,Z7372,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7588,(R u65 Z33 65)⟩,⟨Z935,(R Z4808 u76 76),Z935,Z935⟩,⟨Z1758,(R (R Z5440 u96 96) u120 120),Z1758,Z1758⟩,⟨Z2651,Z6930,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3805,Z7789,(R u71 Z322 71)⟩,⟨(R Z1127 u82 82),(R Z4924 u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z1956,(R Z5598 u96 96),Z1956,Z1956⟩,⟨(R Z2850 u63 63),Z7074,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z497,Z4239,Z497,Z497⟩,⟨(R Z1338 u82 82),(R Z5044 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u121 Z2115 121),(R Z5696 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3117 108),Z7246,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z699,Z4547,Z699,Z699⟩,⟨(R Z1497 u125 125),(R Z5327 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2390 126),Z6058,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3455,Z7415,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,Z7633,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R (R Z4834 u76 76) u96 96),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1805,Z5486,Z1805,Z1805⟩,⟨Z2669,Z6959,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z4947,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z5618 u96 96),Z1977,Z1977⟩,⟨(R u64 Z2895 64),Z7108,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z549,(R Z4359 u120 120),Z549,Z549⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u108 Z2164 108),Z5741,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7278,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4664 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u63 63),(R Z5358 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2491 108),Z6450,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z267,Z3716,Z7691,Z267⟩,⟨Z1047,(R Z4861 u76 76),Z1047,Z1047⟩,⟨Z1876,(R (R Z5518 u96 96) u120 120),Z1876,Z1876⟩,⟨(R (R Z2713 u100 100) u120 120),Z6994,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R Z4983 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),(R Z5636 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R Z4435 u96 96),Z632,Z632⟩,⟨Z1398,(R Z5247 u100 100),Z1398,Z1398⟩,⟨(R u108 Z2223 108),Z5784,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3373,(R Z7314 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z779,(R (R Z4739 u76 76) u100 100),Z779,Z779⟩,⟨(R Z1627 u30 30),Z5384,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7469,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7525 u82 82),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4787 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5424,Z1726,Z1726⟩,⟨Z2623,Z6912,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),Z3780,Z7749,(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4886 u76 76) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨(R u126 Z2803 126),Z7058,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z483,(R Z4111 u120 120),Z483,Z483⟩,⟨Z1302,Z5019,Z1302,Z1302⟩,⟨(R Z2078 u100 100),(R Z5672 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3047 121),(R Z7204 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z679,(R Z4491 u100 100),Z679,Z679⟩,⟨(R (R Z1470 u30 30) u61 61),Z5292,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,(R Z5847 u120 120),Z2339,Z2339⟩,⟨Z3428,Z7383,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7592,(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z4819 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u100 100),Z5457,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,Z6935,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z3818,(R Z7809 u111 111),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z4930,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,(R Z5603 u96 96),Z1962,Z1962⟩,⟨Z2864,Z7080,Z2864,Z2864⟩⟩,⟨⟨Z514,(R Z4263 u96 96),Z514,Z514⟩,⟨Z1346,(R Z5051 u120 120),Z1346,Z1346⟩,⟨(R u121 Z2123 121),(R Z5703 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),Z7252,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z4563,Z703,Z703⟩,⟨(R u126 Z1535 126),(R (R Z5340 u96 96) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z6130,Z2402,Z2402⟩,⟨Z3470,(R Z7420 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z194,Z3677,Z7646,Z194⟩,⟨(R u84 Z1014 84),(R (R Z4839 u76 76) u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5496 u120 120),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2677,Z6972,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3858,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1172 71),Z4956,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R (R Z5622 u96 96) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2901 u54 54),Z7121,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨Z1385,(R Z5232 u120 120),Z1385,Z1385⟩,⟨(R u108 Z2175 108),(R Z5758 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7294,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1595 127),Z5366,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,Z6542,Z2507,Z2507⟩,⟨Z3517,Z7446,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z271,Z3722,Z7698,Z271⟩,⟨Z1054,(R (R Z4865 u76 76) u120 120),Z1054,Z1054⟩,⟨Z1897,(R Z5524 u100 100),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z7000,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3999 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z4987 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R Z5641 u96 96),Z2033,Z2033⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4444 u96 96),Z644,Z644⟩,⟨Z1406,Z5258,Z1406,Z1406⟩,⟨Z2235,Z5798,Z2235,Z2235⟩,⟨Z3380,Z7332,Z3380,Z3380⟩⟩,⟨⟨Z788,(R Z4745 u76 76),Z788,Z788⟩,⟨(R u1 Z1672 1),Z5392,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z3563,(R Z7476 u111 111),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R Z7552 u82 82),(R u65 Z21 65)⟩,⟨Z881,(R Z4793 u76 76),Z881,Z881⟩,⟨Z1736,(R Z5432 u96 96),Z1736,Z1736⟩,⟨Z2637,Z6920,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z310 7),Z3786,Z7757,(R u7 Z310 7)⟩,⟨Z1106,(R Z4892 u76 76),Z1106,Z1106⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5589 u96 96) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7062,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4203 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5029,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5682 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7217,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z683,(R Z4507 u100 100),Z683,Z683⟩,⟨Z1479,Z5303,Z1479,Z1479⟩,⟨(R Z2346 u125 125),(R Z5857 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,Z7390,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7599,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z5466,Z1773,Z1773⟩,⟨Z2661,Z6939,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3824,Z7835,Z334⟩,⟨(R u7 Z1143 7),Z4937,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,(R Z5609 u96 96),Z1968,Z1968⟩,⟨(R u127 Z2869 127),(R Z7089 u82 82),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z535,Z4283,Z535,Z535⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨Z2131,Z5715,Z2131,Z2131⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7263,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4595,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5344 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,Z6210,Z2423,Z2423⟩,⟨Z3475,Z7426,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,Z7661,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z4847 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1821,(R Z5506 u120 120),Z1821,Z1821⟩,⟨(R Z2688 u20 20),Z6977,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z370 71),Z3863,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1186,(R Z4966 u96 96),Z1186,Z1186⟩,⟨(R u7 Z1995 7),(R Z5627 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7129,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R Z4412 u120 120),Z615,Z615⟩,⟨Z1389,(R Z5237 u96 96),Z1389,Z1389⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨Z3323,Z7298,Z3323,Z3323⟩⟩,⟨⟨Z759,Z4716,Z759,Z759⟩,⟨Z1611,Z5371,Z1611,Z1611⟩,⟨(R u57 Z2521 57),Z6578,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7451,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z289,Z3739,Z7718,Z289⟩,⟨Z1067,(R Z4870 u76 76),Z1067,Z1067⟩,⟨Z1903,(R Z5530 u100 100),Z1903,Z1903⟩,⟨Z2748,Z7022,Z2748,Z2748⟩⟩,⟨⟨Z443,(R Z4023 u76 76),Z443,Z443⟩,⟨(R u121 Z1265 121),(R Z4996 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,(R (R Z5647 u96 96) u120 120),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7165,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z650,(R Z4455 u96 96),Z650,Z650⟩,⟨(R Z1415 u20 20),Z5266,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 Z2274 108),Z5817,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3386,Z7345,Z3386,Z3386⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4749 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1695 65),Z5399,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6894,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3569,(R Z7491 u82 82),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7510 u82 82),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4777 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5405 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u82 82),Z6900,(R Z2608 u82 82),(R Z2608 u82 82)⟩⟩,⟨⟨Z294,Z3754,Z7739,Z294⟩,⟨Z1075,(R Z4877 u76 76),Z1075,Z1075⟩,⟨Z1919,(R Z5556 u120 120),Z1919,Z1919⟩,⟨Z2761,Z7037,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,⟨(R u121 Z1276 121),Z5005,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5656 u100 100),Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7182,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,(R Z4461 u96 96),Z657,Z657⟩,⟨(R u84 Z1435 84),Z5277,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5825 u120 120),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3415,(R Z7359 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7572,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R Z4799 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,(R Z5437 u96 96),Z1755,Z1755⟩,⟨Z2646,Z6925,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3800,Z7774,(R u71 Z318 71)⟩,⟨(R Z1124 u82 82),(R Z4899 u76 76),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z1953,(R (R Z5594 u96 96) u100 100),Z1953,Z1953⟩,⟨Z2837,Z7071,Z2837,Z2837⟩⟩,⟨⟨(R Z492 u76 76),Z4220,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1326,(R Z5039 u120 120),Z1326,Z1326⟩,⟨(R u57 Z2097 57),(R Z5693 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3089 64),Z7232,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z693,(R Z4541 u120 120),Z693,Z693⟩,⟨Z1490,Z5317,Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,(R Z7406 u82 82),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,Z7621,(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R (R Z4831 u76 76) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨Z2666,(R Z6952 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z4943,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,(R (R Z5614 u96 96) u120 120),Z1974,Z1974⟩,⟨(R u64 Z2886 64),Z7102,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4331,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R (R Z2161 u46 46) u58 58),Z5730,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7272,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,(R (R Z5349 u96 96) u120 120),Z1564,Z1564⟩,⟨Z2463,(R Z6358 u82 82),Z2463,Z2463⟩,⟨Z3495,Z7436,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3712,Z7676,Z247⟩,⟨Z1038,(R (R Z4856 u76 76) u120 120),Z1038,Z1038⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5514 u96 96),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u84 Z2696 84),Z6986,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R Z4980 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5633 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z7139,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,(R Z4427 u96 96),Z628,Z628⟩,⟨Z1394,(R Z5243 u96 96),Z1394,Z1394⟩,⟨(R Z2214 u44 44),(R Z5780 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,Z7305,Z3337,Z3337⟩⟩,⟨⟨Z773,(R Z4735 u76 76),Z773,Z773⟩,⟨Z1623,(R Z5379 u120 120),Z1623,Z1623⟩,⟨(R u121 Z2542 121),(R Z6702 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7463,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7520 u82 82),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4784 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,(R Z5412 u120 120),Z1720,Z1720⟩,⟨Z2613,Z6907,Z2613,Z2613⟩⟩,⟨⟨Z298,Z3775,Z7746,Z298⟩,⟨Z1082,(R Z4883 u76 76),Z1082,Z1082⟩,⟨Z1923,(R Z5569 u120 120),Z1923,Z1923⟩,⟨(R Z2769 u125 125),Z7053,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z472,Z4091,Z472,Z472⟩,⟨Z1282,Z5015,Z1282,Z1282⟩,⟨Z2058,(R Z5665 u100 100),Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R Z7199 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4475 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z5285,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5835 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z7375,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3635,Z7589,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z938 u20 20),(R (R Z4810 u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5441 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,Z6931,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3806,Z7803,(R u71 Z324 71)⟩,⟨(R Z1128 u82 82),Z4926,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z1957,(R Z5600 u96 96),Z1957,Z1957⟩,⟨(R Z2851 u63 63),Z7075,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z499,(R Z4243 u120 120),Z499,Z499⟩,⟨(R Z1339 u82 82),Z5045,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u121 Z2117 121),(R (R Z5699 u100 100) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u128 128),Z7249,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z700,Z4548,Z700,Z700⟩,⟨(R Z1498 u125 125),Z5330,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2391 126),Z6062,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,Z7416,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3672,Z7636,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1005 84),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1808,Z5488,Z1808,Z1808⟩,⟨Z2671,Z6961,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z4949 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z5619 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2896 64),Z7112,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z552,Z4364,Z552,Z552⟩,⟨Z1379,(R Z5219 u120 120),Z1379,Z1379⟩,⟨(R u108 Z2166 108),Z5748,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7281,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4667,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),(R (R Z5360 u100 100) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2495,Z6470,Z2495,Z2495⟩,⟨Z3503,Z7442,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z268,Z3718,Z7692,Z268⟩,⟨Z1048,(R Z4862 u76 76),Z1048,Z1048⟩,⟨Z1879,(R Z5519 u96 96),Z1879,Z1879⟩,⟨Z2719,Z6995,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),(R Z3988 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z4984 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,(R Z5638 u96 96),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7149 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,(R Z4439 u96 96),Z635,Z635⟩,⟨Z1400,(R Z5250 u100 100),Z1400,Z1400⟩,⟨(R u108 Z2224 108),(R Z5786 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3375,Z7322,Z3375,Z3375⟩⟩,⟨⟨Z780,(R Z4742 u76 76),Z780,Z780⟩,⟨Z1659,(R Z5387 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6887 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z7472,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7526 u82 82),(R u1 Z17 1)⟩,⟨(R Z859 u82 82),(R Z4788 u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1729,(R Z5428 u120 120),Z1729,Z1729⟩,⟨Z2629,Z6915,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z3782,Z7752,(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4887 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,(R Z5584 u120 120),Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z7059,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5022,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5677 u100 100) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3048 121),(R Z7205 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,(R Z4499 u100 100),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),Z5294,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z5850 u120 120),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3430,(R Z7385 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7594 u111 111),(R u1 Z42 1)⟩,⟨Z943,(R Z4821 u76 76),Z943,Z943⟩,⟨(R Z1764 u100 100),Z5458,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,Z6936,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3821,Z7810,(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z4931,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R (R Z5605 u96 96) u120 120),Z1963,Z1963⟩,⟨(R u127 Z2865 127),(R Z7083 u82 82),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z515,(R Z4264 u96 96),Z515,Z515⟩,⟨Z1347,(R Z5054 u120 120),Z1347,Z1347⟩,⟨(R u121 Z2125 121),(R (R Z5705 u100 100) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),(R Z7254 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z704,Z4567,Z704,Z704⟩,⟨(R u126 Z1536 126),(R Z5341 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2405,Z6138,Z2405,Z2405⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3679,Z7647,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R (R Z4842 u76 76) u100 100),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5497,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2678,Z6974,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3859,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R Z5623 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7122,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,Z4391,Z602,Z602⟩,⟨Z1386,Z5233,Z1386,Z1386⟩,⟨(R u108 Z2177 108),Z5759,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),(R Z4699 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1597 127),Z5367,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),Z6546,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7447,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z272,Z3733,Z7699,Z272⟩,⟨Z1056,(R Z4866 u76 76),Z1056,Z1056⟩,⟨Z1899,(R Z5526 u100 100),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z7003,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4000 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z4988 u96 96) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,(R Z5643 u96 96),Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z7156,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R Z4447 u96 96),Z646,Z646⟩,⟨Z1407,Z5259,Z1407,Z1407⟩,⟨(R Z2241 u111 111),(R Z5799 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩,⟨⟨Z799,(R Z4746 u76 76),Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5394 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,Z6891,Z2563,Z2563⟩,⟨Z3564,Z7477,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R (R Z7554 u82 82) u111 111),(R u65 Z22 65)⟩,⟨Z882,(R Z4794 u76 76),Z882,Z882⟩,⟨Z1738,(R Z5433 u96 96),Z1738,Z1738⟩,⟨Z2640,Z6921,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z312 7),Z3787,(R Z7760 u111 111),(R u7 Z312 7)⟩,⟨Z1112,(R Z4894 u76 76),Z1112,Z1112⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5590 u96 96) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7063,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4204 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5034,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2083,(R (R Z5684 u100 100) u120 120),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z7221,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z686,Z4515,Z686,Z686⟩,⟨Z1481,(R Z5307 u120 120),Z1481,Z1481⟩,⟨(R (R Z2347 u111 111) u125 125),Z5858,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3443,(R Z7401 u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3653,Z7603,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z950 84),(R (R Z4827 u76 76) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1776,(R Z5470 u120 120),Z1776,Z1776⟩,⟨Z2662,Z6940,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z4939 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,(R Z5610 u96 96),Z1969,Z1969⟩,⟨(R Z2874 u120 120),(R Z7090 u82 82),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z538,Z4292,Z538,Z538⟩,⟨Z1362,Z5202,Z1362,Z1362⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R u127 Z3255 127),Z7265,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4623,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1547 u96 96),(R Z5345 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2425 u63 63),Z6270,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3488,Z7427,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3696,Z7665,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R Z4849 u76 76),Z1025,Z1025⟩,⟨Z1824,(R (R Z5509 u96 96) u100 100),Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z6980,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨Z1197,Z4972,Z1197,Z1197⟩,⟨(R u7 Z1996 7),(R Z5628 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7130,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨Z1390,(R Z5239 u96 96),Z1390,Z1390⟩,⟨Z2207,Z5770,Z2207,Z2207⟩,⟨Z3325,Z7299,Z3325,Z3325⟩⟩,⟨⟨Z761,(R Z4721 u120 120),Z761,Z761⟩,⟨Z1612,Z5373,Z1612,Z1612⟩,⟨(R u57 Z2524 57),Z6602,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,Z7453,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z290,Z3741,Z7725,Z290⟩,⟨Z1070,(R Z4871 u76 76),Z1070,Z1070⟩,⟨Z1905,Z5540,Z1905,Z1905⟩,⟨Z2749,(R Z7024 u111 111),Z2749,Z2749⟩⟩,⟨⟨Z452,(R Z4028 u76 76),Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z4997 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z5648 u96 96),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7166,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z651,(R Z4456 u96 96),Z651,Z651⟩,⟨(R Z1419 u20 20),Z5268,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u108 Z2280 108),Z5818,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3388,Z7347,Z3388,Z3388⟩⟩,⟨⟨(R Z808 u96 96),(R Z4768 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1698 65),(R Z5400 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6895,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,(R Z7495 u82 82),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,(R Z7512 u82 82),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4778 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨(R Z2610 u82 82),(R Z6903 u82 82),(R Z2610 u82 82),(R Z2610 u82 82)⟩⟩,⟨⟨Z295,Z3756,Z7741,Z295⟩,⟨Z1076,(R Z4878 u76 76),Z1076,Z1076⟩,⟨Z1920,Z5559,Z1920,Z1920⟩,⟨Z2764,Z7045,Z2764,Z2764⟩⟩,⟨⟨Z461,(R Z4071 u96 96),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5009 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,(R (R Z5660 u100 100) u120 120),Z2053,Z2053⟩,⟨(R u57 Z3022 57),Z7189,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R Z4463 u96 96),Z663,Z663⟩,⟨(R (R Z1443 u76 76) u96 96),Z5279,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5826,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3417,Z7364,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7578,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4800 u76 76) u96 96),Z917,Z917⟩,⟨Z1756,(R Z5438 u96 96),Z1756,Z1756⟩,⟨Z2647,Z6926,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z320 71),Z3801,Z7776,(R u71 Z320 71)⟩,⟨(R Z1125 u82 82),(R (R Z4901 u76 76) u120 120),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z1954,(R (R (R Z5595 u96 96) u100 100) u120 120),Z1954,Z1954⟩,⟨Z2848,Z7072,Z2848,Z2848⟩⟩,⟨⟨Z493,Z4227,Z493,Z493⟩,⟨(R Z1336 u82 82),Z5040,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u57 Z2100 57),(R Z5694 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7236,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z695,(R Z4543 u120 120),Z695,Z695⟩,⟨(R Z1495 u125 125),(R Z5324 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6046 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,(R Z7409 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,Z7625,(R u65 Z70 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R Z4832 u76 76) u96 96),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨Z2667,(R Z6953 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z4945,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,(R Z5615 u96 96),Z1975,Z1975⟩,⟨(R u64 Z2887 64),Z7105,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4339,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1372,Z5214,Z1372,Z1372⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5734,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7273,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4659,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R Z5350 u96 96),Z1574,Z1574⟩,⟨(R u64 Z2464 64),(R Z6362 u82 82),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3713,Z7689,Z263⟩,⟨Z1044,(R Z4857 u76 76),Z1044,Z1044⟩,⟨Z1871,(R Z5515 u96 96),Z1871,Z1871⟩,⟨(R u84 Z2701 84),Z6990,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3975 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z4981 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5634 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z7145,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,(R Z4428 u96 96),Z629,Z629⟩,⟨Z1395,(R (R Z5244 u96 96) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z5781,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,(R Z7308 u82 82),Z3339,Z3339⟩⟩,⟨⟨Z774,(R Z4736 u76 76),Z774,Z774⟩,⟨(R u64 Z1624 64),Z5380,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2544 121),Z6884,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7466,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7523 u82 82),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4785 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5413,Z1723,Z1723⟩,⟨Z2619,Z6909,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z3776,Z7747,(R u7 Z302 7)⟩,⟨Z1088,(R Z4884 u76 76),Z1088,Z1088⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R Z2770 u125 125),Z7055,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,⟨Z1288,Z5016,Z1288,Z1288⟩,⟨Z2071,(R (R Z5669 u100 100) u120 120),Z2071,Z2071⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7200,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4477 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,(R Z5289 u120 120),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5840 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z7377,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7590,Z35⟩,⟨(R Z940 u20 20),(R Z4811 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5448 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z6933,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3808,Z7806,(R u71 Z325 71)⟩,⟨Z1129,Z4927,Z1129,Z1129⟩,⟨Z1959,(R Z5601 u96 96),Z1959,Z1959⟩,⟨(R u127 Z2862 127),Z7076,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z500,Z4247,Z500,Z500⟩,⟨(R Z1340 u82 82),(R Z5048 u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u121 Z2119 121),(R Z5700 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7250,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z701,Z4555,Z701,Z701⟩,⟨(R Z1499 u125 125),Z5333,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2393 126),(R Z6114 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7417,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3674,Z7637,(R u84 (R u68 Z179 68) 84)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R (R Z4836 u76 76) u96 96),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5490,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2672,Z6965,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z364 71),Z3841,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z4950,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R Z5620 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z7118,Z2897,Z2897⟩⟩,⟨⟨Z558,(R Z4371 u96 96),Z558,Z558⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨Z2171,(R Z5750 u120 120),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7284 u111 111),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4679,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1592 127),(R Z5361 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 Z2498 108),Z6494,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3505,Z7443,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z269,Z3719,Z7696,Z269⟩,⟨Z1049,(R Z4863 u76 76),Z1049,Z1049⟩,⟨Z1893,(R Z5521 u100 100),Z1893,Z1893⟩,⟨Z2735,Z6996,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z3995 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4985 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2031,(R Z5639 u96 96),Z2031,Z2031⟩,⟨(R u121 Z2957 121),Z7151,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,(R Z4440 u96 96),Z638,Z638⟩,⟨Z1401,(R (R Z5255 u100 100) u120 120),Z1401,Z1401⟩,⟨(R u108 Z2225 108),(R Z5793 u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3376,Z7326,Z3376,Z3376⟩⟩,⟨⟨Z782,(R Z4743 u76 76),Z782,Z782⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7473,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7533 u82 82),(R u1 Z18 1)⟩,⟨Z869,(R Z4789 u76 76),Z869,Z869⟩,⟨Z1734,Z5429,Z1734,Z1734⟩,⟨Z2632,(R Z6918 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z3783,Z7753,(R u7 Z308 7)⟩,⟨Z1104,(R Z4889 u76 76),Z1104,Z1104⟩,⟨Z1937,(R (R Z5587 u96 96) u100 100),Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z7060,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z485,Z4196,Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5026 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z5680 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7209 u82 82),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z681,(R (R Z4503 u100 100) u120 120),Z681,Z681⟩,⟨Z1475,(R Z5295 u120 120),Z1475,Z1475⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5854 u120 120),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3433,Z7386,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7595,(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R Z4823 u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨Z2659,Z6937,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),Z3822,(R Z7815 u111 111),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z4934 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,(R Z5606 u96 96),Z1965,Z1965⟩,⟨(R u127 Z2866 127),(R Z7084 u82 82),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z518,Z4275,Z518,Z518⟩,⟨Z1349,Z5197,Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z7255,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,Z4575,Z705,Z705⟩,⟨(R u126 Z1544 126),(R Z5342 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2408,Z6162,Z2408,Z2408⟩,⟨Z3472,Z7423,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,Z7651,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R (R Z4843 u76 76) u100 100),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R Z1817 u67 67),(R Z5503 u120 120),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2680,Z6975,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z4963 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z5625 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7123,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z605,Z4408,Z605,Z605⟩,⟨Z1387,(R (R Z5235 u96 96) u100 100),Z1387,Z1387⟩,⟨Z2180,Z5761,Z2180,Z2180⟩,⟨Z3319,Z7296,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R Z4711 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1598 127),Z5368,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),Z6550,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7448,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z287,Z3737,Z7706,Z287⟩,⟨Z1058,(R Z4868 u76 76),Z1058,Z1058⟩,⟨Z1900,(R Z5527 u100 100),Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z7010,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,(R Z4011 u76 76),Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z4989 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2036,(R (R Z5644 u96 96) u120 120),Z2036,Z2036⟩,⟨(R (R u121 Z2964 121) u125 125),Z7158,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z647,(R Z4448 u96 96),Z647,Z647⟩,⟨Z1410,Z5261,Z1410,Z1410⟩,⟨(R u108 Z2269 108),(R Z5808 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4747 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1692 65),Z5395,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6892,Z2576,Z2576⟩,⟨Z3566,(R Z7480 u111 111),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R Z7555 u82 82),(R u65 Z23 65)⟩,⟨Z884,(R Z4795 u76 76),Z884,Z884⟩,⟨Z1743,(R Z5434 u96 96),Z1743,Z1743⟩,⟨Z2642,Z6922,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3789,Z7761,(R u7 Z314 7)⟩,⟨Z1116,(R (R Z4895 u76 76) u120 120),Z1116,Z1116⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5591 u96 96) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2821 u120 120),Z7066,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4207 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1315,Z5036,Z1315,Z1315⟩,⟨(R u57 Z2086 57),(R Z5685 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7225,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,Z4527,Z687,Z687⟩,⟨Z1484,Z5308,Z1484,Z1484⟩,⟨(R u126 Z2377 126),(R Z5860 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R Z7403 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3656,Z7606,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 Z952 84),(R (R Z4828 u76 76) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,Z5471,Z1779,Z1779⟩,⟨Z2663,Z6941,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z4940 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,(R Z5611 u96 96),Z1971,Z1971⟩,⟨(R u64 Z2883 64),(R Z7093 u82 82),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4303 u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1364,(R Z5205 u120 120),Z1364,Z1364⟩,⟨Z2145,(R Z5722 u120 120),Z2145,Z2145⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7266,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4624,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5346 u96 96),Z1553,Z1553⟩,⟨(R Z2426 u63 63),Z6286,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3707,Z7667,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R Z4852 u76 76),Z1028,Z1028⟩,⟨Z1830,(R Z5511 u96 96),Z1830,Z1830⟩,⟨(R Z2690 u20 20),Z6981,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R Z4976 u120 120),Z1198,Z1198⟩,⟨(R u7 Z1997 7),(R (R Z5629 u96 96) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z7131,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R (R Z4421 u96 96) u100 100),Z620,Z620⟩,⟨Z1391,(R Z5240 u96 96),Z1391,Z1391⟩,⟨(R Z2210 u44 44),(R Z5771 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨Z769,(R Z4723 u120 120),Z769,Z769⟩,⟨Z1614,Z5375,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6622,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7454,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z291,Z3750,Z7733,Z291⟩,⟨Z1072,(R (R Z4873 u76 76) u120 120),Z1072,Z1072⟩,⟨Z1909,Z5544,Z1909,Z1909⟩,⟨Z2755,Z7025,Z2755,Z2755⟩⟩,⟨⟨Z453,(R Z4035 u76 76),Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R Z4999 u100 100) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R (R Z5650 u96 96) u120 120),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7170 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z652,(R (R Z4457 u96 96) u120 120),Z652,Z652⟩,⟨(R u84 Z1422 84),Z5270,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5819,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3390,Z7355,Z3390,Z3390⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4771 u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6896,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3572,(R Z7502 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,(R Z7515 u82 82),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4781 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5409 u120 120),Z1712,Z1712⟩,⟨(R Z2611 u82 82),Z6905,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨Z296,Z3757,Z7742,Z296⟩,⟨Z1077,(R (R Z4880 u76 76) u120 120),Z1077,Z1077⟩,⟨Z1921,(R Z5563 u120 120),Z1921,Z1921⟩,⟨(R Z2766 u125 125),Z7047,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z462,(R Z4072 u96 96),Z462,Z462⟩,⟨(R u121 Z1279 121),Z5010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,(R Z5661 u100 100),Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z7192,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4464 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3418,Z7371,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7582,(R u65 Z32 65)⟩,⟨Z932,(R Z4803 u76 76),Z932,Z932⟩,⟨Z1757,(R Z5439 u96 96),Z1757,Z1757⟩,⟨Z2649,Z6927,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3803,Z7782,(R u71 Z321 71)⟩,⟨Z1126,Z4921,Z1126,Z1126⟩,⟨Z1955,(R (R Z5596 u96 96) u100 100),Z1955,Z1955⟩,⟨(R Z2849 u63 63),Z7073,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z496,Z4231,Z496,Z496⟩,⟨Z1337,Z5042,Z1337,Z1337⟩,⟨(R u121 Z2112 121),(R (R Z5695 u100 100) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3105 108),Z7242,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z696,(R Z4544 u120 120),Z696,Z696⟩,⟨(R Z1496 u125 125),Z5325,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2388 126),Z6054,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z7413,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R Z7630 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4833 u76 76) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1791,(R Z5485 u120 120),Z1791,Z1791⟩,⟨Z2668,(R Z6957 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3837,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1163 71),Z4946,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1976,(R Z5617 u96 96),Z1976,Z1976⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨Z547,Z4343,Z547,Z547⟩,⟨Z1373,Z5215,Z1373,Z1373⟩,⟨(R u108 Z2163 108),(R Z5735 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7276,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4663 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1576 u63 63),(R Z5352 u100 100),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u64 Z2474 64),Z6410,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3500,Z7438,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z266,Z3715,Z7690,Z266⟩,⟨Z1046,(R Z4860 u76 76),Z1046,Z1046⟩,⟨Z1873,(R Z5516 u96 96),Z1873,Z1873⟩,⟨(R u84 Z2707 84),Z6993,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3983 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u20 20),(R Z4982 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5635 u96 96) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7146,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,(R Z4431 u96 96),Z631,Z631⟩,⟨Z1397,(R Z5245 u96 96),Z1397,Z1397⟩,⟨(R u108 Z2219 108),(R Z5783 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3372,(R Z7309 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z777,(R (R Z4738 u76 76) u96 96),Z777,Z777⟩,⟨(R u64 Z1626 64),Z5383,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7468,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7524 u82 82),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4786 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5415 u120 120),Z1724,Z1724⟩,⟨Z2620,Z6911,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z3778,Z7748,(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4885 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z5575,Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z7056,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z476,Z4107,Z476,Z476⟩,⟨Z1290,(R Z5018 u120 120),Z1290,Z1290⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5670 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),(R Z7203 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4487 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5290,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5844 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z7381,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7591,(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z4813 u76 76) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1761 u100 100),(R (R Z5451 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,Z6934,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3809,Z7807,(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z4928,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,(R Z5602 u96 96),Z1960,Z1960⟩,⟨Z2863,Z7077,Z2863,Z2863⟩⟩,⟨⟨Z503,Z4248,Z503,Z503⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R (R Z5702 u100 100) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),Z7251,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z702,Z4559,Z702,Z702⟩,⟨(R u126 Z1533 126),Z5338,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6126,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z7418,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),Z3675,Z7641,(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R (R Z4838 u76 76) u100 100),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5491 u120 120),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2674,Z6971,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3854,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1171 71),(R Z4953 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5621 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2898 64),Z7120,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z569 u44 44),(R Z4372 u96 96),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1384,Z5229,Z1384,Z1384⟩,⟨(R u108 Z2173 108),Z5757,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7285,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4683 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1594 127),Z5363,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6538,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3506,Z7445,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z270,Z3721,Z7697,Z270⟩,⟨Z1053,(R Z4864 u76 76),Z1053,Z1053⟩,⟨Z1894,(R Z5522 u100 100),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z6999,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3997 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z4986 u96 96),Z1235,Z1235⟩,⟨Z2032,(R (R Z5640 u96 96) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2961 121),Z7152,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4443 u96 96),Z641,Z641⟩,⟨Z1404,(R Z5256 u100 100),Z1404,Z1404⟩,⟨Z2230,Z5794,Z2230,Z2230⟩,⟨Z3378,Z7330,Z3378,Z3378⟩⟩,⟨⟨Z783,(R Z4744 u76 76),Z783,Z783⟩,⟨(R u1 Z1666 1),Z5390,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,⟨Z3551,Z7474,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,(R Z7550 u82 82),(R u65 Z20 65)⟩,⟨Z873,(R Z4792 u76 76),Z873,Z873⟩,⟨Z1735,(R (R Z5431 u96 96) u100 100),Z1735,Z1735⟩,⟨Z2634,Z6919,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),Z3784,Z7754,(R u7 Z309 7)⟩,⟨Z1105,(R (R Z4891 u76 76) u120 120),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5588 u96 96) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7061,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z486,(R Z4201 u96 96),Z486,Z486⟩,⟨(R Z1312 u58 58),Z5027,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5681 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7213 u82 82),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z682,(R (R Z4504 u100 100) u120 120),Z682,Z682⟩,⟨Z1476,Z5301,Z1476,Z1476⟩,⟨(R (R Z2345 u111 111) u125 125),Z5855,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3439,Z7387,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7596,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z4824 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,Z5462,Z1771,Z1771⟩,⟨Z2660,Z6938,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3823,Z7825,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,(R Z5608 u96 96),Z1966,Z1966⟩,⟨(R u127 Z2868 127),(R Z7085 u82 82),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,Z4279,Z519,Z519⟩,⟨Z1350,Z5198,Z1350,Z1350⟩,⟨(R u121 Z2128 121),(R Z5714 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),Z7259,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4579 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R Z5343 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2412,Z6194,Z2412,Z2412⟩,⟨Z3473,Z7424,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,Z7654,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R Z1018 u82 82) 84),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1819,Z5504,Z1819,Z1819⟩,⟨Z2683,Z6976,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z369 71),Z3862,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z5626 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z7126,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4411 u120 120),Z609,Z609⟩,⟨Z1388,(R Z5236 u96 96),Z1388,Z1388⟩,⟨Z2187,(R Z5765 u120 120),Z2187,Z2187⟩,⟨Z3321,Z7297,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4715,Z758,Z758⟩,⟨(R Z1600 u96 96),(R Z5370 u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2518 57),Z6562,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z7450 u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z288,Z3738,Z7716,Z288⟩,⟨Z1060,(R Z4869 u76 76),Z1060,Z1060⟩,⟨Z1902,(R (R Z5529 u100 100) u120 120),Z1902,Z1902⟩,⟨Z2746,Z7020,Z2746,Z2746⟩⟩,⟨⟨Z440,(R Z4015 u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z4995 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,(R Z5645 u96 96),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7162,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z649,(R Z4451 u96 96),Z649,Z649⟩,⟨Z1413,(R Z5265 u120 120),Z1413,Z1413⟩,⟨(R u108 Z2271 108),(R Z5814 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3385,(R Z7340 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4748 u76 76) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1694 65),Z5398,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6893,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,Z7481,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3611,(R Z7559 u82 82),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R (R Z4796 u76 76) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,(R Z5435 u96 96),Z1744,Z1744⟩,⟨Z2644,Z6923,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z316 7),Z3795,Z7762,(R u7 Z316 7)⟩,⟨Z1118,(R Z4896 u76 76),Z1118,Z1118⟩,⟨Z1951,(R (R Z5592 u96 96) u100 100),Z1951,Z1951⟩,⟨Z2825,Z7069,Z2825,Z2825⟩⟩,⟨⟨(R Z490 u76 76),Z4211,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,Z5037,Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R (R Z5690 u100 100) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z7227,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,Z4531,Z689,Z689⟩,⟨Z1485,(R Z5310 u120 120),Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z5866 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R Z7404 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3658,Z7618,(R u68 (R u65 Z65 65) 68)⟩,⟨Z958,(R (R Z4829 u76 76) u96 96),Z958,Z958⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨Z2664,Z6944,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z338 7),Z3829,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z4941,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1972,(R Z5612 u96 96),Z1972,Z1972⟩,⟨Z2884,Z7097,Z2884,Z2884⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4308,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1365,Z5206,Z1365,Z1365⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5723,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7267,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4639 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5347 u96 96),Z1554,Z1554⟩,⟨(R Z2427 u63 63),Z6310,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3708,Z7673,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R Z4853 u76 76),Z1030,Z1030⟩,⟨(R Z1839 u44 44),(R Z5512 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2691 u20 20),Z6982,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z4977,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5630 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7132,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,(R (R Z4423 u96 96) u100 100),Z621,Z621⟩,⟨Z1392,(R Z5241 u96 96),Z1392,Z1392⟩,⟨(R Z2212 u44 44),(R Z5776 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,Z7301,Z3328,Z3328⟩⟩,⟨⟨Z770,(R Z4724 u120 120),Z770,Z770⟩,⟨(R u64 Z1615 64),Z5376,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2538 121),Z6666,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7455,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z292,Z3752,Z7734,Z292⟩,⟨Z1073,(R Z4874 u76 76),Z1073,Z1073⟩,⟨Z1911,(R Z5548 u120 120),Z1911,Z1911⟩,⟨Z2757,(R Z7028 u111 111),Z2757,Z2757⟩⟩,⟨⟨Z454,(R (R Z4039 u76 76) u120 120),Z454,Z454⟩,⟨(R u121 Z1271 121),(R Z5000 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5653 u100 100),Z2047,Z2047⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨Z653,(R (R Z4459 u96 96) u120 120),Z653,Z653⟩,⟨Z1424,(R Z5274 u120 120),Z1424,Z1424⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5820 u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3412,Z7356,Z3412,Z3412⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4773 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1701 65),Z5403,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z6898 u111 111),Z2589,Z2589⟩,⟨Z3574,(R Z7505 u82 82),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38844 ok38844)
