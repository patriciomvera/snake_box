import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712130791) (lf 7010528441314304147476) (lf 90117)) (node (lf 10478164982626875768844) (lf 327691) (lf 8191327260602071187536) (lf 10478164982626875768844)) (node (lf 12819325083) (lf 16643981352) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348761) (lf 8855473095452583051340) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 684626317392527492) (lf 3227927) (lf 7674701301061115166742) (lf 684626317392527492)) (node (lf 12013887651) (lf 16644137080) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 8633995055385167888428) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587343) (lf 999873891919446024) (lf 17114587343) (lf 17114587343))) (node (node (lf 9731940489) (lf 3277119) (lf 8191291202118238208026) (lf 9731940489)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 9150620987438333214772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143526567) (lf 7674566185375712411656) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 100615985504407) (lf 3162479) (lf 7969885243834116915238) (lf 100615985504407)) (node (lf 3959840803) (lf 131951865233436) (lf 3959840803) (lf 3959840803)) (node (lf 14430150867) (lf 9371999934020294885434) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 7969687071156861091852) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1204359) (lf 1007675) (lf 5903651740395191353366) (lf 1204359)) (node (lf 2080595991) (lf 139646432772107) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 1026938369496236072) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564384921) (lf 9150593983432754987092) (lf 14564384921) (lf 14564384921))) (node (node (lf 112710479126669) (lf 3178785) (lf 8781587010278994346006) (lf 112710479126669)) (node (lf 125906229436549) (lf 1035945571099918422) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 8634103141776224976940) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179345) (lf 936845487368699952) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 8191147090228696973344) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 136349643374616) (lf 11611234469) (lf 11611234469)) (node (lf 7449747535) (lf 125356540198966) (lf 7449747535) (lf 7449747535)) (node (lf 2040049) (lf 6494019600652427411464) (lf 2040049) (lf 2040049))) (node (node (lf 1677910025) (lf 3473779) (lf 8781532978078582079530) (lf 1677910025)) (node (lf 11363716796102272647188) (lf 9150539909450900865052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632852) (lf 131955623329876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7969741114352389636108) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483134469) (lf 140203706269886) (lf 7969714098252183502870) (lf 2483134469)) (node (lf 1318945) (lf 963870384875814966) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 1080992560946429992) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14161633435) (lf 8855446079352376918102) (lf 14161633435) (lf 14161633435))) (node (node (lf 647179) (lf 3195179) (lf 7453223280784909303834) (lf 647179)) (node (lf 88859811120685952352403462) (lf 85772107743256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777863) (lf 102266661453876) (lf 1777863) (lf 1777863)) (node (lf 15772475619) (lf 1071978764957499486) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 8781587015776552484896) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 9372062965723380514840) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 9150539923744552026166) (lf 16040845519) (lf 16040845519)) (node (lf 130857656139946) (lf 5534689831825006821388) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 119307280507017) (lf 3539325) (lf 8781541988576371720240) (lf 119307280507017)) (node (lf 105015642742935) (lf 1053936877918584872) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 126459138850916) (lf 47834326425623) (lf 47834326425623)) (node (lf 974947) (lf 8191246158425383026700) (lf 974947) (lf 974947)))) (node (node (node (lf 188423) (lf 3293449) (lf 8781397859094644441110) (lf 188423)) (node (lf 1008894837821505688) (lf 14362435670) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15235342531) (lf 102266124582956) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357932668993614) (lf 9150639026026098540640) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1695879) (lf 3391797) (lf 7453277323980437848090) (lf 1695879)) (node (lf 26940786647049) (lf 1116976278524985368) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 8855355988668131672116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808365639) (lf 6051207670890045292552) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230220957885309074) (lf 3490145) (lf 8781623046772594769956) (lf 7822230220957885309074)) (node (lf 62125695639569) (lf 8855247889082935050268) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101206733) (lf 128655343566906) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574827) (lf 6272568601973985820684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102814874558611) (lf 963853892201398296) (lf 8781623061066245931070) (lf 102814874558611)) (node (lf 3557105689) (lf 1144014369366392872) (lf 3557105689) (lf 3557105689)) (node (lf 118211661586583) (lf 8412670172889455689804) (lf 118211661586583) (lf 118211661586583)) (node (lf 991349) (lf 8781325800401094754324) (lf 991349) (lf 991349))))) (node (node (node (node (lf 155659) (lf 17114783959) (lf 7305766418486741418004) (lf 155659)) (node (lf 86322065875085) (lf 116557292929064) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1008918473160097832) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 9371999943915899535436) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 352267) (lf 3522841) (lf 7305793441184017317910) (lf 352267)) (node (lf 29139809902627) (lf 1053954472319729740) (lf 29139809902627) (lf 29139809902627)) (node (lf 15369674949) (lf 8412670155297269645356) (lf 15369674949) (lf 15369674949)) (node (lf 1843297) (lf 792710508485935116) (lf 1843297) (lf 1843297))) (node (node (lf 10805715081) (lf 3178821) (lf 7969732118148251156512) (lf 10805715081)) (node (lf 1417261) (lf 8855256894083166552088) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9372062981116543303732) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 6272631650169745866760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118209782145171) (lf 3309935) (lf 8781623047872106397734) (lf 118209782145171)) (node (lf 12148170915) (lf 8265060165114212745244) (lf 12148170915) (lf 12148170915)) (node (lf 1761491) (lf 123158993305676) (lf 1761491) (lf 1761491)) (node (lf 131407411994831) (lf 6125039685380314759180) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1335435) (lf 1711434936395595868) (lf 7231817313704694988822) (lf 1335435)) (node (lf 6375596055) (lf 1080958477897957420) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070832541726) (lf 1144031961552699432) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709622493337) (lf 9371972926716181774420) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 112711552966797) (lf 3326241) (lf 6051252716781923729434) (lf 112711552966797)) (node (lf 1026919682161262724) (lf 1117010364661170262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036163) (lf 9150620983040286703660) (lf 14430036163) (lf 14430036163)) (node (lf 123709958062240) (lf 1071953476190060592) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 14161191059) (lf 3440973) (lf 8191210140623480274976) (lf 14161191059)) (node (lf 11879686285) (lf 7896161310237346398232) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 136351656640566) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 7674638242969750470664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677893641) (lf 3424633) (lf 8781623050071129653290) (lf 1677893641)) (node (lf 1499191) (lf 8634085118581622439964) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 125358687682646) (lf 118761551708356) (lf 118761551708356)) (node (lf 1657386792662171728) (lf 7969759128750899150860) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 6272631657866327261206) (lf 9463472261)) (node (lf 53328528777233) (lf 1035927978913873974) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 1144046255204073512) (lf 4765294659) (lf 4765294659)) (node (lf 14094516378) (lf 9150611998930776129622) (lf 14094516378) (lf 14094516378))) (node (node (lf 647215) (lf 3326251) (lf 7010510430214329516058) (lf 647215)) (node (lf 819750800901554310) (lf 8855139800492854706200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712325) (lf 117659824472116) (lf 1712325) (lf 1712325)) (node (lf 15772442787) (lf 6051162634893771505672) (lf 15772442787) (lf 15772442787))) (node (node (lf 99516339626131) (lf 3424599) (lf 6494001601647080685604) (lf 99516339626131)) (node (lf 12819243183) (lf 954848888546983964) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 8412724203990356328502) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194667) (lf 6124985642184786214924) (lf 7584194667) (lf 7584194667))) (node (node (lf 119307817394313) (lf 3441023) (lf 8781623053369664536624) (lf 119307817394313)) (node (lf 855784546461073558) (lf 954862082686615592) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103366625961301253300994070) (lf 139653278580836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007667) (lf 8781587004781436207116) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1237127) (lf 3260685) (lf 7674611229068567592982) (lf 1237127)) (node (lf 1335331) (lf 15301927012) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 12913288357382309134366) (lf 9150621013826612281444) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 7600842271574581133446) (lf 3424567) (lf 8781442897289941483546) (lf 7600842271574581133446)) (node (lf 1400875) (lf 7527046284777389129752) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8486457135990288580660) (lf 13758980291) (lf 13758980291)) (node (lf 13208400242012121219142) (lf 7010438362724686807048) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1237015) (lf 3391845) (lf 7453277330577507614758) (lf 1237015)) (node (lf 11216124826914795094032) (lf 8264961085922410414108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556881) (lf 9150503897146556252218) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438324327) (lf 7453160222693544607756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12550660251) (lf 819740903148535836) (lf 7969930296323065118788) (lf 12550660251)) (node (lf 1405189058061565976) (lf 963872580610506792) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 135804116066455) (lf 9150539935839179931724) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7231817312605183361044) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548883) (lf 16577650871) (lf 7674737328758622568468) (lf 548883)) (node (lf 10805813389) (lf 125353386082344) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 963886874261880872) (lf 1532061) (lf 1532061)) (node (lf 123709622509781) (lf 8412679184486756958292) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1400971) (lf 3293467) (lf 8781532967083465801750) (lf 1400971)) (node (lf 55528894341157) (lf 1008922873824018516) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 9150539918246993887276) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018337) (lf 936831193717538838) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14027071633) (lf 3162439) (lf 7010528447911373914144) (lf 14027071633)) (node (lf 26941055082509) (lf 112160387203096) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 8264979114614571089974) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16711999717) (lf 6272640657369000624136) (lf 16711999717) (lf 16711999717))) (node (node (lf 7896026205551489900678) (lf 3441009) (lf 7674638261661448142890) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 8855355975473992138780) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 131955086458956) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 7305631306099873546252) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1597603) (lf 14093884496544902529086) (lf 6125039690877872898070) (lf 1597603)) (node (lf 12819112095) (lf 12080734260) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 1144037459110920232) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711950553) (lf 9371981933915436531796) (lf 16711950553) (lf 16711950553))) (node (node (lf 7527046286980976582794) (lf 3211559) (lf 7010483408616565243930) (lf 7527046286980976582794)) (node (lf 56627600613411) (lf 1080987063388209163) (lf 56627600613411) (lf 56627600613411)) (node (lf 15503909063) (lf 9150666019036560490540) (lf 15503909063) (lf 15503909063)) (node (lf 1859683) (lf 936857581996605510) (lf 1859683) (lf 1859683))) (node (node (lf 12013756563) (lf 3211601) (lf 7969876233336327274528) (lf 12013756563)) (node (lf 3288719403) (lf 8265105198911463276568) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8265060179407863906358) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176133265261412394) (lf 7674701293364533772296) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5972959257) (lf 3187075) (lf 7969849220534656024624) (lf 5972959257)) (node (lf 4228309015) (lf 9150638988642703196188) (lf 4228309015) (lf 4228309015)) (node (lf 118761551593620) (lf 136353804124246) (lf 118761551593620) (lf 118761551593620)) (node (lf 16175194321) (lf 7969786150348663422988) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 6494001593950499291158) (lf 10000375941)) (node (lf 123705863954589) (lf 1053944576715079738) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 8412526040109193527340) (lf 6644359235) (lf 6644359235)) (node (lf 6510321693) (lf 9371981935014948159574) (lf 6510321693) (lf 6510321693))) (node (node (lf 1302673) (lf 3457325) (lf 8191102050933888303130) (lf 1302673)) (node (lf 8486322024707295297670) (lf 837753097467265048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613961) (lf 128654940913716) (lf 1613961) (lf 1613961)) (node (lf 13134604257418382426148) (lf 5534689829625983565832) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 117108525703317) (lf 3211615) (lf 7010528450110397169700) (lf 117108525703317)) (node (lf 16040452267) (lf 1116978477548240924) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 8855473083357955145782) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584194661) (lf 7231790286609372577804) (lf 7584194661) (lf 7584194661))) (node (node (lf 972861642219094152) (lf 9060024331) (lf 7674737351848366751806) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 1144013269854748712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748167) (lf 139653412798566) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 22541666164741) (lf 3244303) (lf 7305703369191469744150) (lf 22541666164741)) (node (lf 3422904355) (lf 15435874315) (lf 3422904355) (lf 3422904355)) (node (lf 11953940561512599404548) (lf 126455380754476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321375) (lf 9372063007504822370404) (lf 15101321375) (lf 15101321375))) (node (node (lf 3288473613) (lf 3359035) (lf 7674728324857902694426) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 8633850929201975492632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 8265105214304626065460) (lf 15772246211) (lf 15772246211)) (node (lf 15504007335) (lf 7674521149379438624776) (lf 15504007335) (lf 15504007335))) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 8781442903887011250214) (lf 84022336846697872777953286)) (node (lf 131953275027628) (lf 9150422815860589019164) (lf 131953275027628) (lf 131953275027628)) (node (lf 16174948497) (lf 8634031091878768312378) (lf 16174948497) (lf 16174948497)) (node (lf 110620845065368920025317422) (lf 6051225687487578062860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236565) (lf 1008892087766876188) (lf 8781560015069509140550) (lf 18143888236565)) (node (lf 34638576115755) (lf 13690830888) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076770979996205891734) (lf 8634085144969901506636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 6051252713483388846100) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1138821) (lf 1693419988264583256) (lf 7969930269934786052116) (lf 1138821)) (node (lf 2214846491) (lf 128652189450280) (lf 2214846491) (lf 2214846491)) (node (lf 102266662387868) (lf 1080980466318344232) (lf 102266662387868) (lf 102266662387868)) (node (lf 15101272279) (lf 8412724220483030745172) (lf 15101272279) (lf 15101272279))) (node (node (lf 42334217805837) (lf 3440925) (lf 8781541974282720559126) (lf 42334217805837)) (node (lf 125905692565667) (lf 1144030862645379156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 999887086058979360) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1543675923) (lf 3293511) (lf 7010555469509138186272) (lf 1543675923)) (node (lf 11068532857727317475340) (lf 125354526933016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 112162400469046) (lf 1695823) (lf 1695823)) (node (lf 2040039) (lf 7674593206973476683784) (lf 2040039) (lf 2040039))) (node (node (lf 1677910037) (lf 3539313) (lf 7969849217236121141290) (lf 1677910037)) (node (lf 1482805) (lf 8412670146501176623132) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 123159530176596) (lf 51133264076869) (lf 51133264076869)) (node (lf 8855513644349823500462) (lf 8781370831999322030092) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1409359877) (lf 140203773386943) (lf 7231844335302459260950) (lf 1409359877)) (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833759) (lf 1144039658134208552) (lf 140200551833759) (lf 140200551833759)) (node (lf 9150593986187843240088) (lf 9150666041026793046100) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 385041) (lf 3326247) (lf 7674566195271317061658) (lf 385041)) (node (lf 88858040197222780681601030) (lf 1144039658134208523) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 8486322028001467220020) (lf 13356277897) (lf 13356277897)) (node (lf 15504023779) (lf 999910175803162698) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004497941) (lf 3375445) (lf 8781541979780278698016) (lf 29139004497941)) (node (lf 3154468903) (lf 9150620972045170425880) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8855355989767643299894) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 8191246156226359771144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84122774184073) (lf 3416479) (lf 8781532981377116962864) (lf 84122774184073)) (node (lf 34638307581975) (lf 918828887084204072) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 128657893703776) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507124760752) (lf 7674701295563557027852) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 7453232285785140805654) (lf 13221666949)) (node (lf 123705863938193) (lf 14227767307) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 7527091331768779194412) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 9372026971011221946454) (lf 1826911) (lf 1826911))) (node (node (lf 1433739) (lf 3211569) (lf 7674611231267590848538) (lf 1433739)) (node (lf 3288670247) (lf 1008889885857480728) (lf 3288670247) (lf 3288670247)) (node (lf 1777801) (lf 7822338320538517733428) (lf 1777801) (lf 1777801)) (node (lf 15369789605) (lf 7674512142180183867400) (lf 15369789605) (lf 15369789605))) (node (node (lf 117110136348821) (lf 3342687) (lf 7969786163542802956324) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 7527082315773431414812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 117660227125306) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613))) (node (node (lf 85231410240267290920763402) (lf 819738704125280280) (lf 7674755366246876266558) (lf 85231410240267290920763402)) (node (lf 8120623157) (lf 954863182198259752) (lf 8120623157) (lf 8120623157)) (node (lf 135804250415303) (lf 136355548954736) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 7305586274501646270484) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9740061028098481635332) (lf 3424531) (lf 8781442895090918227990) (lf 9740061028098481635332)) (node (lf 15235063971) (lf 16107044875) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 139649520484396) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862815) (lf 9372063008604333998182) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5435957257) (lf 3506491) (lf 8781541976481743814682) (lf 5435957257)) (node (lf 102816082649251) (lf 8486313005409049673752) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132727140427) (lf 8634103146174271488052) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781959) (lf 5903651732698609958920) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546408279781031942) (lf 3359083) (lf 8191210143922015158310) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9150593969139103825978) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090855) (lf 7231817308207136849932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10477894764999764770828) (lf 1116978478555529244) (lf 8191327255104513048646) (lf 10477894764999764770828)) (node (lf 11585104751532957909034) (lf 15301640232) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287348821) (lf 8855464088253328293964) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7305631310497920057364) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 155653) (lf 16712130775) (lf 7010555462912068419604) (lf 155653)) (node (lf 88521223397525) (lf 1138728) (lf 8781623070961850581072) (lf 88521223397525)) (node (lf 12550824091) (lf 17046683688) (lf 12550824091) (lf 12550824091)) (node (lf 66526426882073) (lf 9150621000632472748108) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1138699) (lf 3277079) (lf 7969849206241004863510) (lf 1138699)) (node (lf 15235113123) (lf 17046757502) (lf 15235113123) (lf 15235113123)) (node (lf 14295867589) (lf 8855355984270085161004) (lf 14295867589) (lf 14295867589)) (node (lf 17114587295) (lf 666609718516678668) (lf 17114587295) (lf 17114587295))) (node (node (lf 10805715085) (lf 3309887) (lf 8191327230915257237530) (lf 10805715085)) (node (lf 8633913991695816810634) (lf 8412535036313332006936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 100344827939109294114947084) (lf 8855491096656953032756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 127008828350631) (lf 7969714090555602108424) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 118208171548823) (lf 3244399) (lf 8191246172719034187814) (lf 118208171548823)) (node (lf 3959840787) (lf 136349911810076) (lf 3959840787) (lf 3959840787)) (node (lf 1745107) (lf 9372062984415078187066) (lf 1745107) (lf 1745107)) (node (lf 140203907735759) (lf 8191048000041778364428) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1335431) (lf 1007725) (lf 6125012669280108625942) (lf 1335431)) (node (lf 4228112411) (lf 11543085067) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 1035945568885194792) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762043033) (lf 8486529211176512684116) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 112711552868493) (lf 3244321) (lf 8191327228716233981974) (lf 112711552868493)) (node (lf 810742502000967812) (lf 1080981567373705302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504854511622) (lf 8855464070661142249516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179297) (lf 936845487771353136) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10134659219) (lf 3260747) (lf 8781442900588476366880) (lf 10134659219)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 126456051843126) (lf 5302214727) (lf 5302214727)) (node (lf 136355549855972) (lf 7969759126551875895304) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 48929945346057) (lf 3252619) (lf 7674737340853250474026) (lf 48929945346057)) (node (lf 99517816152213) (lf 9371900838335818137628) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 136353669906516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946257) (lf 8191102043237306908684) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630618117) (lf 1148553160883421374) (lf 8191075027137100775446) (lf 4630618117)) (node (lf 53328528793629) (lf 1008906378532012043) (lf 53328528793629) (lf 53328528793629)) (node (lf 1144019320927797406) (lf 1117021358502264872) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14899888330) (lf 9150593984532266614870) (lf 14899888330) (lf 14899888330))) (node (node (lf 385031) (lf 3244331) (lf 8781388854094412939290) (lf 385031)) (node (lf 100617059360931) (lf 7822122132363240767512) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564253833) (lf 8264979113515059462196) (lf 14564253833) (lf 14564253833)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363))) (node (node (lf 86321931657363) (lf 3539285) (lf 8191327234213792120864) (lf 86321931657363)) (node (lf 7449600047) (lf 810733698323644444) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 130857655943338) (lf 5682263784414951669772) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 88520954912905) (lf 3359103) (lf 7969930285327948841008) (lf 88520954912905)) (node (lf 135802505322663) (lf 1080958476085461032) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 128658162139236) (lf 65427317907527) (lf 65427317907527)) (node (lf 974931) (lf 8781541968785162420236) (lf 974931) (lf 974931)))) (node (node (node (lf 319495) (lf 3326217) (lf 6494019608349008805910) (lf 319495)) (node (lf 1008894837821505680) (lf 15033171975) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 8633913990591875072044) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 9371999954911015813216) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1433759) (lf 3424565) (lf 7674638252865355120666) (lf 1433759)) (node (lf 2751766537) (lf 1143997876691861528) (lf 2751766537) (lf 2751766537)) (node (lf 12175328513094792527882) (lf 7896161325630509187124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 56631493189671) (lf 6124994647185017716744) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 6494019617145101828134) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 100066027552796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948557) (lf 131953878499386) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574823) (lf 6493929530858903093260) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537361555) (lf 1116976279532273688) (lf 8781650082664010203198) (lf 10537361555)) (node (lf 8120606761) (lf 12482723880) (lf 8120606761) (lf 8120606761)) (node (lf 135804653068487) (lf 8486457149184428113996) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 6051225691885624573972) (lf 958565) (lf 958565))))) (node (node (node (node (lf 286731) (lf 17114783927) (lf 7969849205141493235732) (lf 286731)) (node (lf 10537361557) (lf 116557561364520) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 1053954470104891432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769369) (lf 9150666036628746534988) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 614411) (lf 3195163) (lf 7453367393773962166294) (lf 614411)) (node (lf 29140078370853) (lf 1117004865827602443) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 8486457131592242069548) (lf 14295801989) (lf 14295801989)) (node (lf 53332690051161) (lf 999876090942701580) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 11879456905) (lf 3195205) (lf 7010510433512864399392) (lf 11879456905)) (node (lf 26941055131685) (lf 9150404799263056248856) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 102266795671606) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805189808295) (lf 6493992579054663139336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 8781650069469870669862) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 8412634117704157593628) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 125358016593996) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994799) (lf 6493974566855176880140) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1597579) (lf 2089087) (lf 7305604289999667413014) (lf 1597579)) (node (lf 6375858207) (lf 837768496066019380) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070564040734) (lf 1026943867054456872) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711885013) (lf 8634112170965712289876) (lf 16711885013) (lf 16711885013))) (node (node (lf 6346382602072256233604) (lf 3195173) (lf 6125039693076896153626) (lf 6346382602072256233604)) (node (lf 8412526040113556504708) (lf 1144031962157006934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777987) (lf 8855491092258906521644) (lf 15503777987) (lf 15503777987)) (node (lf 123709957996704) (lf 936853183950094398) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 10403111059) (lf 3457357) (lf 8781505950983259668512) (lf 10403111059)) (node (lf 11611185293) (lf 8265096191712208519192) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 139650191573046) (lf 7449731143) (lf 7449731143)) (node (lf 58830516477995) (lf 7969786148149640167432) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5972893717) (lf 3449251) (lf 7231979457584931782704) (lf 5972893717)) (node (lf 3691405351) (lf 9150593952646429409308) (lf 3691405351) (lf 3691405351)) (node (lf 118761551708308) (lf 126458199326806) (lf 118761551708308) (lf 118761551708308)) (node (lf 1657386792662171696) (lf 8781415867995595816972) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 6493992586751244533782) (lf 10000343173)) (node (lf 10625473221738958618640) (lf 1116992772206690358) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033730115) (lf 1144050653250650152) (lf 5033730115) (lf 5033730115)) (node (lf 122059885199514) (lf 8634112172065223917654) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 81605370723245044590002182) (lf 3375405) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 1035923583015338118) (lf 9150287705672744402968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027366537) (lf 123157382692916) (lf 14027366537) (lf 14027366537)) (node (lf 8634112179769926238370) (lf 6272523563778688778248) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 117110136283283) (lf 3490135) (lf 7010510435711887654948) (lf 117110136283283)) (node (lf 16040468655) (lf 1008892084880736284) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 8486529194683838267446) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821))) (node (node (lf 720660063086346376) (lf 3473791) (lf 7305793463174249873470) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 1026919677798285352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038939215151126) (lf 128658296356966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 8191327223218675843084) (lf 811091) (lf 811091)))) (node (node (node (lf 1368199) (lf 3293453) (lf 8781415873493153955862) (lf 1368199)) (node (lf 2617548835) (lf 15301640203) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 8855491123045232099428) (lf 15101321431) (lf 15101321431))) (node (node (lf 1187857) (lf 3178809) (lf 7305766421785276301338) (lf 1187857)) (node (lf 58827831877675) (lf 7822194189957278826520) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 8855392017465150701620) (lf 129206375243971) (lf 129206375243971)) (node (lf 13208400242012121219110) (lf 7231799291609604079624) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 30238650343447) (lf 3424613) (lf 7674638259462424887334) (lf 30238650343447)) (node (lf 132503030849709) (lf 8412535038512355262492) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 7896161328929044070458) (lf 132505178579089) (lf 132505178579089)) (node (lf 61030076833839) (lf 7674521151578461880332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12550627475) (lf 819740903416971292) (lf 8781587035567761784900) (lf 12550627475)) (node (lf 11511308763640348606488) (lf 1053944574500093992) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 9076798002144061571270) (lf 9371900864724097204300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 548899) (lf 9372063017957162926262) (lf 8191246162823429537812) (lf 548899)) (node (lf 10537312397) (lf 126452897726504) (lf 10537312397) (lf 10537312397)) (node (lf 1482925) (lf 1008922871206674472) (lf 1482925) (lf 1482925)) (node (lf 14564384981) (lf 8486466160781729382484) (lf 14564384981) (lf 14564384981))) (node (node (lf 1663115) (lf 3326235) (lf 7674737329858134196246) (lf 1663115)) (node (lf 88253503491431971867082756) (lf 1008922874092453972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 9371900847131911159852) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332689952801) (lf 765696606900404250) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14027202705) (lf 3211591) (lf 7674611234566125731872) (lf 14027202705)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362968260748) (lf 8412553067204515938358) (lf 114362968260748) (lf 114362968260748)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581))) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 7969786166841337839658) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 9150503880653881835548) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 136353133035596) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 7453205258689818394636) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 6272613643467817746454) (lf 7158066364012550996100)) (node (lf 14966595743) (lf 1116991672695062580) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 1053967664244621352) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272217) (lf 8855491114249139077204) (lf 15101272217) (lf 15101272217))) (node (node (lf 7527046286980775231620) (lf 3227943) (lf 7231844337501482516506) (lf 7527046286980775231620)) (node (lf 56628003282983) (lf 1117015861950873696) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 999907976779907142) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161240211) (lf 3244369) (lf 8781532972581023940640) (lf 14161240211)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 8412634131997808754742) (lf 14966989007) (lf 14966989007)) (node (lf 109412288167125515646877738) (lf 7969849198544423469064) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5972893705) (lf 3219847) (lf 8781505959779352690736) (lf 5972893705)) (node (lf 3691307031) (lf 9150666010240467468316) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 8191147079233580695564) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7010510428015306260502) (lf 11074117765)) (node (lf 123705863954585) (lf 1144016568994218042) (lf 123705863954585) (lf 123705863954585)) (node (lf 5570650179) (lf 8633886968994110799916) (lf 5570650179) (lf 5570650179)) (node (lf 6241820749) (lf 9150639020528540401750) (lf 6241820749) (lf 6241820749))) (node (node (lf 1433745) (lf 3506477) (lf 8781397861293667696666) (lf 1433745)) (node (lf 26940786663461) (lf 10200875032) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777873) (lf 131953475846196) (lf 1777873) (lf 1777873)) (node (lf 107598678076771388835266596) (lf 5682263782215928414216) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 99516071190661) (lf 3244383) (lf 7969759141945038684196) (lf 99516071190661)) (node (lf 12819226791) (lf 94568469331996) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 9150639002936354357302) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194637) (lf 7305577262904345001996) (lf 7584194637) (lf 7584194637))) (node (node (lf 972865490711134344) (lf 702645114081869848) (lf 7969885257028256448574) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 837769590141796392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 131957099724906) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 6493929535256949604372) (lf 2023651) (lf 2023651)))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 7674638250666331865110) (lf 79790579942186610048679940)) (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 128654404042796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202833862871) (lf 8855491124144743727206) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5435957261) (lf 3391803) (lf 7453376403172240179226) (lf 5435957261)) (node (lf 129204361732267) (lf 8855211858086892765208) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 9150548929844295155764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 7231979452087373643814) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 112160655638556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 9150539925943575281722) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332567638062) (lf 6125012663782550487052) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143888236557) (lf 1035913685262712860) (lf 7969930297422576746566) (lf 18143888236557)) (node (lf 34638576115739) (lf 14227767336) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 9150593979034708475980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 6125039689778361270292) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204357) (lf 16712122584) (lf 8781587009179482718228) (lf 1204357)) (node (lf 2214846487) (lf 131950455947304) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1117009263874179112) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 8486511196778003169364) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 80999653353768227677749252) (lf 3473693) (lf 7674755344256643710998) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 1008923973335646294) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 8634085127377715462188) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738600517664) (lf 792723702625468452) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1812127763) (lf 3342663) (lf 7231916398394055458848) (lf 1812127763)) (node (lf 11068532859376786243596) (lf 126454038577176) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 116560447045686) (lf 5436465227) (lf 5436465227)) (node (lf 16712081637) (lf 7969741112153366380552) (lf 16712081637) (lf 16712081637))) (node (node (lf 18143619768329) (lf 3359091) (lf 8191210146121038413866) (lf 18143619768329)) (node (lf 3557187621) (lf 8486457122796149047324) (lf 3557187621) (lf 3557187621)) (node (lf 48933972254741) (lf 125358553464916) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762365821102) (lf 7010501415318493364236) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 2483101701) (lf 140204243271902) (lf 7305631311597431685142) (lf 2483101701)) (node (lf 12819095703) (lf 12214255627) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1053968763756265512) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967005387) (lf 9372026969911710318676) (lf 14967005387) (lf 14967005387))) (node (node (lf 647185) (lf 3408169) (lf 7969714100451206758426) (lf 647185)) (node (lf 88859811084653856798556166) (lf 1080992562758418538) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335815) (lf 8855256909476329340980) (lf 14564335815) (lf 14564335815)) (node (lf 15772459235) (lf 972891876976427088) (lf 15772459235) (lf 15772459235))) (node (node (lf 46731190542357) (lf 3391829) (lf 7674755349754201849888) (lf 46731190542357)) (node (lf 4228243499) (lf 8855491081263790243864) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9150503894947532996662) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 7969930263337716285448) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119307280507029) (lf 3441021) (lf 7674737344151785357360) (lf 119307280507029)) (node (lf 93696104730988573316399126) (lf 963864884028997672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 131956428636256) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 7969849200743446724620) (lf 974965) (lf 974965)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 7674593214670058078230) (lf 13221798021)) (node (lf 123705863905425) (lf 14228217940) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 8412535047308448284716) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701911) (lf 9372062999808240975958) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1695883) (lf 3244337) (lf 8191120065332397817882) (lf 1695883)) (node (lf 26940786663433) (lf 1035911484024356888) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882010476680) (lf 8265060178308352278580) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15369543845) (lf 7969660047360073564168) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3408225) (lf 8781442902787499622436) (lf 117110136283269)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 123157785346106) (lf 15101206735) (lf 15101206735)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404098780955983101962) (lf 10201653272) (lf 7969930293024530235454) (lf 10404098780955983101962)) (node (lf 3691323417) (lf 963870381587218472) (lf 3691323417) (lf 3691323417)) (node (lf 119311441649815) (lf 139654083887216) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9740061028098951421958) (lf 3195157) (lf 7231979443291280621590) (lf 9740061028098951421958)) (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 7822338316140471222316) (lf 15369543875) (lf 15369543875)) (node (lf 14967038159) (lf 9150666053121420951658) (lf 14967038159) (lf 14967038159))) (node (node (lf 3288604689) (lf 3522875) (lf 7674755346455666966554) (lf 3288604689)) (node (lf 129204361715875) (lf 100065759117336) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 8855464075059188760628) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 7969687068957837836296) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 3391851) (lf 8781505954281794551846) (lf 87421443301523)) (node (lf 3691421747) (lf 125354795368476) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 8634103149472806371386) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735787) (lf 7305604284502109274124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164982626875818004) (lf 1116978478823964700) (lf 8781623065464292442182) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 15435874344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 286725) (lf 16712130743) (lf 7305703368091958116372) (lf 286725)) (node (lf 88521223397517) (lf 112159246352424) (lf 8781650092559614853200) (lf 88521223397517)) (node (lf 105015911276699) (lf 954875276826345512) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 8855491109851092566092) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 106507) (lf 3293463) (lf 8191210135125922136086) (lf 106507)) (node (lf 8338730055520019054755) (lf 17046683659) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 9150503889449974857772) (lf 15369609413) (lf 15369609413)) (node (lf 140202699579599) (lf 666609718919331852) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11879456909) (lf 3350935) (lf 8781623041275036631066) (lf 11879456909)) (node (lf 8633913990596238000266) (lf 8486322012608304431128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939107644646129676) (lf 9371999930721760002100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726941383) (lf 8191075019440519381000) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 118209782161559) (lf 3260783) (lf 7969930279830390702118) (lf 118209782161559)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 116561923440716) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 8781343810401557757964) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1597575) (lf 1007709) (lf 6493947550754970746902) (lf 1597575)) (node (lf 6375596059) (lf 1026915282369413164) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1080981565829988392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101272277) (lf 8634103163766457532500) (lf 15101272277) (lf 15101272277))) (node (node (lf 112710479093893) (lf 3277089) (lf 8781623039076013375510) (lf 112710479093893)) (node (lf 1026919682631049378) (lf 1080981565829988363) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768159698950) (lf 9150611975841031946284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 972874284790382640) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403094675) (lf 3342667) (lf 7674701306558673305632) (lf 10403094675)) (node (lf 11879686309) (lf 8633995044390051610648) (lf 11879686309) (lf 11879686309)) (node (lf 6375989323) (lf 128655075131446) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 7010555456314998652936) (lf 1925227) (lf 1925227))) (node (node (lf 5972893719) (lf 3375481) (lf 8781541985277836836906) (lf 5972893719)) (node (lf 12148056213) (lf 8412724189696705167388) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400518164) (lf 139652204838996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856716849) (lf 7010528436916257636364) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8781370837496880168982) (lf 4630683653)) (node (lf 53328528793625) (lf 1008906381418037302) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371806279240076607646) (lf 1144042956669141032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14899888282) (lf 8486529212276024311894) (lf 14899888282) (lf 14899888282))) (node (node (lf 385055) (lf 3260715) (lf 6272640667264605274138) (lf 385055)) (node (lf 127005875298467) (lf 8412417942723020161048) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630345) (lf 112162266251316) (lf 1630345) (lf 1630345)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516071190675) (lf 3359063) (lf 8781623044573571514400) (lf 99516071190675)) (node (lf 11879702699) (lf 10469310492) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 8486466144289054965814) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207784521898) (lf 5903624713299868942348) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 119307817394325) (lf 3383707) (lf 8781587024572645507120) (lf 119307817394325)) (node (lf 135802505322647) (lf 1116987273641295912) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 131956697071716) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007715) (lf 7969930265536739541004) (lf 1007715) (lf 1007715)))) (node (node (node (lf 581639) (lf 3195149) (lf 7010528442413815775254) (lf 581639)) (node (lf 1008894837821472912) (lf 15033491552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235375299) (lf 9150422824656682041388) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357932668928030) (lf 9150666047623862812768) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1695903) (lf 3506485) (lf 7969786158045244817434) (lf 1695903)) (node (lf 3288670217) (lf 6715389545532692463640) (lf 3288670217) (lf 3288670217)) (node (lf 13893214411) (lf 8265096207105371308084) (lf 13893214411) (lf 13893214411)) (node (lf 61029808136231) (lf 6272568599774962565128) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 7969759143044550311974) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 7527091322972686172188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 136351925076026) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574799) (lf 7010438364923710062604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12550643867) (lf 1143997877296545816) (lf 7674737355146901635140) (lf 12550643867)) (node (lf 8120606745) (lf 918836583665713192) (lf 8120606745) (lf 8120606745)) (node (lf 122609976533143) (lf 8634031101774372962380) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 6125012668180596998164) (lf 958549) (lf 958549))))) (node (node (node (node (lf 548875) (lf 16577781975) (lf 8781505944386189901844) (lf 548875)) (node (lf 10537361549) (lf 117656804573224) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 1080976068271767592) (lf 1532085) (lf 1532085)) (node (lf 12691792317210438565912) (lf 9372062994310682837068) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 1155211) (lf 3244315) (lf 7674728322658879438870) (lf 1155211)) (node (lf 55528357437477) (lf 963886877550231636) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369543813) (lf 8634031084182186917932) (lf 15369543813) (lf 15369543813)) (node (lf 53332690051105) (lf 792714906532446228) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14026940553) (lf 3227973) (lf 7674593220167616217120) (lf 14026940553)) (node (lf 26941055131661) (lf 102264782405656) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7527109351664846848054) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 7674584199774221926408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7895918115861830975622) (lf 3375473) (lf 7010555475006696325162) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 8486421093999130017820) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 126457528238156) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485263) (lf 7010483400919983849484) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1335443) (lf 69826438225983) (lf 7674539171474529533974) (lf 1335443)) (node (lf 10805829787) (lf 12080701492) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 1035951066443415592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14564368537) (lf 8855473099850629562452) (lf 14564368537) (lf 14564368537))) (node (node (lf 7526974222789667537028) (lf 3309861) (lf 6272613645666841002010) (lf 7526974222789667537028)) (node (lf 1026919682631049348) (lf 1144031961552699403) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430101703) (lf 9150638997438796218412) (lf 14430101703) (lf 14430101703)) (node (lf 1013431976446263456) (lf 972881980969123902) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12013723795) (lf 3490125) (lf 7453367399271520305184) (lf 12013723795)) (node (lf 792728653582860428) (lf 8486457120597125791768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 7822338321638029361206) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 8191147077034557440008) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214797321) (lf 3473785) (lf 7305766433879904206896) (lf 2214797321)) (node (lf 3691405335) (lf 9150611967044938924060) (lf 3691405335) (lf 3691405335)) (node (lf 972894631594852500) (lf 128657222615126) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510795824) (lf 7010555458514021908492) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7010501420816051503126) (lf 11074084997)) (node (lf 87046200935750735069642768) (lf 1144014369970962486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 98967589650476) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 8855473100950141190230) (lf 6510321749) (lf 6510321749))) (node (node (lf 1187979) (lf 3391789) (lf 7674593216869081333786) (lf 1187979)) (node (lf 1035927981061849222) (lf 774702701744554008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777861) (lf 125356405981236) (lf 1777861) (lf 1777861)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657349) (lf 3342681) (lf 7674593222366639472676) (lf 86321931657349)) (node (lf 11745452199) (lf 1026906483658653724) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771788) (lf 8634103147273783115830) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7315742797) (lf 6493920523659648335884) (lf 7315742797) (lf 7315742797))) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 8781532989073698357310) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 1080962874132037672) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038389123694614) (lf 131956831289446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811059) (lf 8781623033578455236620) (lf 811059) (lf 811059)))) (node (node (node (lf 1630343) (lf 3162383) (lf 7010555464011580047382) (lf 1630343)) (node (lf 2885984291) (lf 15301959780) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565911115702338) (lf 123156845821996) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15101321423) (lf 9150639028225121796196) (lf 15101321423) (lf 15101321423))) (node (node (lf 1140957193) (lf 3227961) (lf 7674701303260138422298) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 7895981166252251250712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 9150539922645040398388) (lf 15772262603) (lf 15772262603)) (node (lf 16040911075) (lf 7305586267904576503816) (lf 16040911075) (lf 16040911075))) (node (node (lf 47832447000599) (lf 3457381) (lf 7969786164642314584102) (lf 47832447000599)) (node (lf 132503030833297) (lf 102265050841116) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079633) (lf 8265096210403906191418) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324303) (lf 8781325796003048243212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6862900449933387776138) (lf 10469212171) (lf 8781623064364780814404) (lf 6862900449933387776138)) (node (lf 1405189058061467672) (lf 1116994970222805032) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 8191327264458147414166) (lf 8412679180088710447180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 7969687075554907602964) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2039929) (lf 8781541973183208931348) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 126453166161960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482909) (lf 1026937269984591912) (lf 1482909) (lf 1482909)) (node (lf 136903762043093) (lf 8855401042256591503444) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1155085) (lf 3375389) (lf 7969885235038023893014) (lf 1155085)) (node (lf 88255274414891845003001860) (lf 1117009264881107028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 8486466138791496826924) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332555735073) (lf 936833392740794394) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7674638256168252833928) (lf 3227975) (lf 7969759139746015428640) (lf 7674638256168252833928)) (node (lf 11068532859376786292772) (lf 117657945423896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713499443340) (lf 8633913996089433210934) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712081639) (lf 7010510420318724866056) (lf 16712081639) (lf 16712081639))) (node (node (lf 1253401) (lf 3482023) (lf 8781442906086034505770) (lf 1253401)) (node (lf 12550824083) (lf 9371864809538799108124) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 139651667968076) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017742) (lf 7674566187574735667212) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1089541) (lf 140204310388959) (lf 6493974572352735019030) (lf 1089541)) (node (lf 10671579287) (lf 1144013270459334708) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 1080989262411497512) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904298930329) (lf 9150639019429028773972) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 139275) (lf 3260711) (lf 7305631313796454940698) (lf 139275)) (node (lf 56628540153895) (lf 1117015862219309152) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253893) (lf 100067638165556) (lf 14564253893) (lf 14564253893)) (node (lf 7181475939) (lf 1071965570817966150) (lf 7181475939) (lf 7181475939))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7674737335355692335136) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 9150593950447406153752) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8486421108292781178934) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176132714901618730) (lf 8781505937789120135176) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 84628054144109948558278664) (lf 3375485) (lf 7305793455477668479024) (lf 84628054144109948558278664)) (node (lf 7986405415) (lf 9372062967922403770396) (lf 7986405415) (lf 7986405415)) (node (lf 52232775721043) (lf 125359358771296) (lf 52232775721043) (lf 52232775721043)) (node (lf 132507191877809) (lf 8781442889593360089100) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7231871356900223533078) (lf 13221601413)) (node (lf 88521223381137) (lf 13690830859) (lf 88521223381137) (lf 88521223381137)) (node (lf 13356277955) (lf 8855247897879028072492) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 9371999949413457674326) (lf 6241820701) (lf 6241820701))) (node (node (lf 1695889) (lf 3522861) (lf 7305676349792728727578) (lf 1695889)) (node (lf 2751782949) (lf 954846689523728408) (lf 2751782949) (lf 2751782949)) (node (lf 14564335753) (lf 136351522422836) (lf 14564335753) (lf 14564335753)) (node (lf 13134604257418382180388) (lf 5903624711100845686792) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 117108257235077) (lf 3277151) (lf 7010555471708161441828) (lf 117108257235077)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 112162668904506) (lf 14027448525) (lf 14027448525)) (node (lf 7584194605) (lf 7453151215494289850380) (lf 7584194605) (lf 7584194605))) (node (node (lf 972865490711117960) (lf 83565568262155) (lf 8191246185913173721150) (lf 972865490711117960)) (node (lf 3691421737) (lf 12214255656) (lf 3691421737) (lf 3691421737)) (node (lf 122610110881991) (lf 136355146301546) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 7010438369321756573716) (lf 2023635) (lf 2023635)))) (node (node (node (lf 9739988966106397196292) (lf 3293455) (lf 7969786155846221561878) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 15704342539) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 131952938975276) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025162911) (lf 9150639029324633423974) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731785) (lf 3440955) (lf 7674737332057157451802) (lf 2214731785)) (node (lf 129204227498147) (lf 9371720692151699734552) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 8486511179185817124916) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 8191029983444245594120) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 3424615) (lf 7305766428382346068006) (lf 84023517546404981246148614)) (node (lf 131953275027600) (lf 116558702215196) (lf 131953275027600) (lf 131953275027600)) (node (lf 8855446076609906966672) (lf 8265105217603160948794) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 110621361578709332299202606) (lf 6272586616372495335436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 15944730714125) (lf 1035913685531148316) (lf 8191291226307494019142) (lf 15944730714125)) (node (lf 34638576050203) (lf 14362001448) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 8486529206778466173004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 8191327227616722354196) (lf 1335429)) (node (lf 4228128799) (lf 136348770959400) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1144030862041055272) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622509721) (lf 8634085149367948017748) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 81000833945388945089052676) (lf 3490077) (lf 7969930271034297679894) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 1008923970718318603) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 9150593961442522431532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738600452128) (lf 792724801734443046) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3422740499) (lf 3162443) (lf 7305703374689027883040) (lf 3422740499)) (node (lf 97318390292645) (lf 128653061865496) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 117659958689846) (lf 5436465223) (lf 5436465223)) (node (lf 1974501) (lf 8191102041038283653128) (lf 1974501) (lf 1974501))) (node (node (lf 2214797335) (lf 3391859) (lf 8781505956480817807402) (lf 2214797335)) (node (lf 3557187605) (lf 8634031075386093895708) (lf 3557187605) (lf 3557187605)) (node (lf 51132995510293) (lf 126458065109076) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762097385646) (lf 7969732107153134878732) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 4630585349) (lf 140204243271870) (lf 7453205264187376533526) (lf 4630585349)) (node (lf 14966579351) (lf 12214951990) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196298414) (lf 1080990361923141672) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14967005339) (lf 9372062998708729348180) (lf 14967005339) (lf 14967005339))) (node (node (lf 253963) (lf 3457321) (lf 8191075029336124031002) (lf 253963)) (node (lf 88859811120682653817520134) (lf 1144042956669141003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712327) (lf 9150404814656219037748) (lf 1712327) (lf 1712327)) (node (lf 15369789635) (lf 999913474338046032) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801155093) (lf 3424597) (lf 7969930276531855818784) (lf 46732801155093)) (node (lf 7449468971) (lf 9150638986443679940632) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 8265096208204882935862) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 8191291192222633558024) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 88520954929289) (lf 3473789) (lf 7969885249331675054128) (lf 88520954929289)) (node (lf 105015642841255) (lf 1008900880973791272) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 136354475212896) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 8781505939988143390732) (lf 958563) (lf 958563)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 7969741119849947774998) (lf 7231862348606289805445)) (node (lf 725166411895472272) (lf 14362402902) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13624729795) (lf 8633895976193365557292) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 9150612004428334268512) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1302663) (lf 3260721) (lf 8781415875692177211418) (lf 1302663)) (node (lf 2751782921) (lf 1053925882802274328) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 8412634130898297126964) (lf 1663051) (lf 1663051)) (node (lf 125909249589412) (lf 5682272789415183171592) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 6641530511650192507012) (lf 3440993) (lf 7969849213937586257956) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 8264952078723155656732) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948559) (lf 125356808634426) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845061103626) (lf 10200743947) (lf 8191291221909447508030) (lf 10404224882845061103626)) (node (lf 8120623145) (lf 1008906378532012072) (lf 8120623145) (lf 8120623145)) (node (lf 122609976631495) (lf 139654620758136) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 7969669061156398088212) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10268778629) (lf 3162391) (lf 7305766419586253045782) (lf 10268778629)) (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8412634126500250615852) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587351) (lf 9372063010803357253738) (lf 17114587351) (lf 17114587351))) (node (node (lf 5436088337) (lf 3162431) (lf 8191264180520473935898) (lf 5436088337)) (node (lf 129205167022243) (lf 7527091320773662916632) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 8634112153373526245428) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8191047997842755108872) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 3441003) (lf 7674728331454972461094) (lf 100615582834835)) (node (lf 3959857203) (lf 126454307012636) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 9371972912422530613306) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090831) (lf 7453178237092054122508) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10478164982626875817996) (lf 94567328481320) (lf 8781650087062056714310) (lf 10478164982626875817996)) (node (lf 11585104749883086422042) (lf 15704342568) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 48934106603545) (lf 9371972922318135263308) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 8781370836397368541204) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 548869) (lf 17114783975) (lf 7969786154746709934100) (lf 548869)) (node (lf 10805813403) (lf 112155286634507) (lf 8781650096957661364312) (lf 10805813403)) (node (lf 105015911211163) (lf 963882476215304232) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 9150639015030982262860) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 221195) (lf 3326231) (lf 8781505945485701529622) (lf 221195)) (node (lf 1351717) (lf 1026932874555457612) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 9371864818334892130348) (lf 13758931077) (lf 13758931077)) (node (lf 9371954918370892693662) (lf 792710508083281932) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 14026940557) (lf 3547567) (lf 8781650062872800903194) (lf 14026940557)) (node (lf 8633913991695749628042) (lf 8633895965198249279512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114897932) (lf 9150666023434607001652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805726941351) (lf 6125057697579801018376) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 100615985488019) (lf 3285391) (lf 8191327237512327004198) (lf 100615985488019)) (node (lf 12550840499) (lf 7822338307344378200092) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 117661435084876) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 6051252709085342334988) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 1204363) (lf 893021) (lf 7010456384819777716246) (lf 1204363)) (node (lf 4228112407) (lf 1053936880133685292) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832541742) (lf 1117010363385823272) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 136904298930389) (lf 9150611997831264501844) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 112711552835717) (lf 3293473) (lf 8781650060673777647638) (lf 112711552835717)) (node (lf 1026915284114751620) (lf 1117010364392734806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165251) (lf 9371972904725949218860) (lf 13893165251) (lf 13893165251)) (node (lf 123709958062288) (lf 999895882152001584) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12013707411) (lf 3391821) (lf 7969849211738563002400) (lf 12013707411)) (node (lf 97318390243469) (lf 9150503878454858579992) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 131953610063926) (lf 7449731147) (lf 7449731147)) (node (lf 59930564976683) (lf 7453277314084833198088) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214797333) (lf 3408249) (lf 7969930282029413957674) (lf 2214797333)) (node (lf 99517749035156) (lf 8486511165991677591580) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307530389) (lf 123159664394326) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722499121) (lf 7453250294686092181516) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 53328528777241) (lf 1026920779659116598) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 14899822746) (lf 8634103164865969160278) (lf 14899822746) (lf 14899822746))) (node (node (lf 647199) (lf 3309867) (lf 6494001596149522546714) (lf 647199)) (node (lf 127005875364007) (lf 8486204919017992585240) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335813) (lf 116560312827956) (lf 14564335813) (lf 14564335813)) (node (lf 15772442819) (lf 5903588682303826657288) (lf 15772442819) (lf 15772442819))) (node (node (lf 117108257235091) (lf 3408215) (lf 8781650066171335786528) (lf 117108257235091)) (node (lf 11879702695) (lf 918820090991149084) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 9150548930943806783542) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071985919098699946) (lf 6051198665889813790732) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 119307280490633) (lf 3408255) (lf 8191327243009885143088) (lf 119307280490633)) (node (lf 135801968320663) (lf 12080021544) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 136354743648356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007699) (lf 8191291194421656813580) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1122439) (lf 3244301) (lf 7305676347593705472022) (lf 1122439)) (node (lf 1008894837687255184) (lf 15033171979) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8338874188302428700867) (lf 112161729380396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 8634112179761805312100) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695919) (lf 3522869) (lf 8191147086930162090010) (lf 1695919)) (node (lf 10920688686960707141640) (lf 94568200896536) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129206509478091) (lf 8412670159695316156468) (lf 129206509478091) (lf 129206509478091)) (node (lf 65427854647335) (lf 6493929528659879837704) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7822230220957885309060) (lf 3375461) (lf 7010555472807673069606) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 7822239228152575868956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 139650460008506) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 7231799293808627335180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671579283) (lf 774704907143184412) (lf 8781541999571487998020) (lf 10671579283)) (node (lf 8120508441) (lf 954865381221548072) (lf 8120508441) (lf 8120508441)) (node (lf 135804653068439) (lf 8855392030659290234956) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 7010456383720266088468) (lf 958517) (lf 958517))))) (node (node (node (node (lf 286739) (lf 16577781943) (lf 7305793440084505690132) (lf 286739)) (node (lf 88521223348365) (lf 123154362794024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532077) (lf 1117004865827602472) (lf 1532077) (lf 1532077)) (node (lf 12691900407449987498008) (lf 8265105231896812109908) (lf 12691900407449987498008) (lf 12691900407449987498008))) (node (node (lf 1269899) (lf 3277083) (lf 7969876227838769135638) (lf 1269899)) (node (lf 55528894308389) (lf 963886877818667092) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377247941) (lf 8855392013067104190508) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018385) (lf 747680009770287126) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879587985) (lf 3293509) (lf 7969741125347505913888) (lf 11879587985)) (node (lf 24741897609229) (lf 8633913979596758794264) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968260804) (lf 7822257256844736544822) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175128805) (lf 7969732104954111623176) (lf 16175128805) (lf 16175128805))) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 7305703380186586021930) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 8633995046589074866204) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 128656551526476) (lf 1728707) (lf 1728707)) (node (lf 140203773485231) (lf 7231844329804901122060) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 8781343815899115896854) (lf 1597587)) (node (lf 10805829783) (lf 12080021515) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 1117015860944044072) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762026649) (lf 9150621005030519259220) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 7527046280383705464964) (lf 3162407) (lf 6493974574551758274586) (lf 7527046280383705464964)) (node (lf 1368103) (lf 1053965465221333003) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 9371999926323713490988) (lf 15503843527) (lf 15503843527)) (node (lf 123709555343520) (lf 1071964471306338372) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 14161207443) (lf 3178833) (lf 7674728328156437577760) (lf 14161207443)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 7896125297933001785398) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176133265261609002) (lf 8781442887394336833544) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 48930482233353) (lf 3506553) (lf 7674701315354766327856) (lf 48930482233353)) (node (lf 4228309031) (lf 9150620974244193681436) (lf 4228309031) (lf 4228309031)) (node (lf 117112082825364) (lf 131955757547606) (lf 117112082825364) (lf 117112082825364)) (node (lf 1657386792527724592) (lf 7305703363693911605260) (lf 1657386792527724592) (lf 1657386792527724592)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 6272640665065582018582) (lf 13221568645)) (node (lf 10625756950164884619280) (lf 12482723851) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570617411) (lf 7527082324569524437036) (lf 5570617411) (lf 5570617411)) (node (lf 6510321741) (lf 9150621006130030886998) (lf 6510321741) (lf 6510321741))) (node (node (lf 1187975) (lf 3440941) (lf 7969741122048971030554) (lf 1187975)) (node (lf 1035927981531652230) (lf 819738698689347608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564237449) (lf 126455917625396) (lf 14564237449) (lf 14564237449)) (node (lf 13134604257418382426180) (lf 7969624018563054534664) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 99516339658901) (lf 3162463) (lf 7969741127546529169444) (lf 99516339658901)) (node (lf 12819226795) (lf 1053928081825529884) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 8855464076158700388406) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315742765) (lf 7010429357724455305228) (lf 7315742765) (lf 7315742765))) (node (node (lf 972865490711134356) (lf 3539327) (lf 7453376422963449479230) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 1116991671687872552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110882003) (lf 136354877866086) (lf 122610110882003) (lf 122610110882003)) (node (lf 679987) (lf 8781650055176219508748) (lf 679987) (lf 679987)))) (node (node (node (lf 1122313) (lf 3211535) (lf 7231916392896497319958) (lf 1122313)) (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 125355869110316) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114603743) (lf 9150666049822886068324) (lf 17114603743) (lf 17114603743))) (node (node (lf 2214731789) (lf 3277113) (lf 7969849208440028119066) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 8264916047727113371672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 9371900851529957670964) (lf 15772278987) (lf 15772278987)) (node (lf 15504007367) (lf 7453160220494521352200) (lf 15504007367) (lf 15504007367))) (node (node (lf 47830836371475) (lf 3506533) (lf 8191147093527231856678) (lf 47830836371475)) (node (lf 97318457409680) (lf 8633913981795782049820) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101206673) (lf 8486457139288823463994) (lf 15101206673) (lf 15101206673)) (node (lf 69826438291535) (lf 5903651734897633214476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1286173) (lf 954848892238331932) (lf 7674755370644922777670) (lf 1286173)) (node (lf 1531963) (lf 1144016568389681192) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 8412724216084984234060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8781343814799604269076) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1106053) (lf 8121147481) (lf 7674755343157132083220) (lf 1106053)) (node (lf 1302559) (lf 128649974317067) (lf 1302559) (lf 1302559)) (node (lf 1417373) (lf 1035944469373550632) (lf 1417373) (lf 1417373)) (node (lf 119311441764505) (lf 9150548947436481200212) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42333143932933) (lf 3391773) (lf 8191246163922941165590) (lf 42333143932933)) (node (lf 99517413499043) (lf 1117009265149542484) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 8634040091381441675308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 936836691275677728) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1204243) (lf 3260743) (lf 8781415878990712094752) (lf 1204243)) (node (lf 11068532859376786292748) (lf 123155503644696) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114362968211596) (lf 9150422830154240180278) (lf 114362968211596) (lf 114362968211596)) (node (lf 1974503) (lf 7453232278088559411208) (lf 1974503) (lf 1974503))) (node (node (lf 18143619768341) (lf 3506545) (lf 7305766430581369323562) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 8265096193911231774748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 117661971955796) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017710) (lf 7969714092754625363980) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 872488965) (lf 140204310388927) (lf 7010483406417541988374) (lf 872488965)) (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 1117018059967332392) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711884953) (lf 9371999948313946046548) (lf 16711884953) (lf 16711884953))) (node (node (lf 253969) (lf 3309863) (lf 7453205266386399789082) (lf 253969)) (node (lf 56628540203047) (lf 1144037459110920203) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630405) (lf 8412535051706494795828) (lf 1630405) (lf 1630405)) (node (lf 7181492323) (lf 936859781019861066) (lf 7181492323) (lf 7181492323))) (node (node (lf 1220629) (lf 3342673) (lf 7969885240535582031904) (lf 1220629)) (node (lf 7449485359) (lf 9150611964845915668504) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8633995060882726027318) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 7674737322161552801800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954929301) (lf 3391869) (lf 7969876242132420296752) (lf 88520954929301)) (node (lf 7986405399) (lf 11543085096) (lf 7986405399) (lf 7986405399)) (node (lf 48934106587207) (lf 126458870415456) (lf 48934106587207) (lf 48934106587207)) (node (lf 16174948529) (lf 7305766414088694906892) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 123705863938201) (lf 14228185172) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 100067101294636) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 9150666042126304673878) (lf 6241755165) (lf 6241755165))) (node (node (lf 1302667) (lf 3178801) (lf 7453250302382673575962) (lf 1302667)) (node (lf 22542605918217) (lf 963853888912687128) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712265) (lf 139650057355316) (lf 1712265) (lf 1712265)) (node (lf 15369789637) (lf 7010429355525432049672) (lf 15369789637) (lf 15369789637))) (node (node (lf 117110136316053) (lf 3318163) (lf 7231916400593078714404) (lf 117110136316053)) (node (lf 16040583343) (lf 98966515908636) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 116560715481146) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269787) (lf 83572212170776) (lf 8781541996272953114686) (lf 1269787)) (node (lf 3691421721) (lf 918834384642424872) (lf 3691421721) (lf 3691421721)) (node (lf 122610110881943) (lf 139653681234026) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7231799298206673846292) (lf 2023603) (lf 2023603)))) (node (node (node (lf 9740061023700435124228) (lf 3326223) (lf 8191147084731138834454) (lf 9740061023700435124228)) (node (lf 12013838499) (lf 16107233392) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 136350985551916) (lf 13758931139) (lf 13758931139)) (node (lf 140202833862863) (lf 9150666050922397696102) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 3288473609) (lf 3473723) (lf 8191246166121964421146) (lf 3288473609)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 9371954894725486215220) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 8781325793804024987656) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181766) (lf 3457383) (lf 7969849215037097885734) (lf 84023517546408279848181766)) (node (lf 131953275011216) (lf 117658213859356) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728595) (lf 9150548933142830039098) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 7010456379322219577356) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143888187405) (lf 1053928084040663068) (lf 8781587036667273412678) (lf 18143888187405)) (node (lf 32439015923739) (lf 15033172008) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 8634103159368411021388) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 7231844334202947633172) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1597573) (lf 1007723) (lf 8781623037976501747732) (lf 1597573)) (node (lf 6375612447) (lf 139647037456424) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 1008923970718318632) (lf 69823216705583) (lf 69823216705583)) (node (lf 16711885015) (lf 8855446078252865290324) (lf 16711885015) (lf 16711885015))) (node (node (lf 112709673787525) (lf 3522845) (lf 8191291199919214952470) (lf 112709673787525)) (node (lf 125905692565637) (lf 1008923973604081750) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 8486529189186280128556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 1071950178057830442) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 5570224147) (lf 3195211) (lf 7969786161343779700768) (lf 5570224147)) (node (lf 11879686315) (lf 131951596797976) (lf 11879686315) (lf 11879686315)) (node (lf 6376005711) (lf 123157516910646) (lf 6376005711) (lf 6376005711)) (node (lf 2040037) (lf 8781397851398063046664) (lf 2040037) (lf 2040037))) (node (node (lf 48930482233367) (lf 3424627) (lf 7305793452179133595690) (lf 48930482233367)) (node (lf 3557072917) (lf 8855392004271011168284) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 128657088397396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372022478413690945710) (lf 7010510422517748121612) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1409392645) (lf 140204243140798) (lf 7674566193072293806102) (lf 1409392645)) (node (lf 14966841503) (lf 918834388602028086) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196298398) (lf 1117019159478976552) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14966939803) (lf 8412724221582542372950) (lf 14966939803) (lf 14966939803))) (node (node (lf 385035) (lf 3162411) (lf 8781370839695903424538) (lf 385035)) (node (lf 88859811120685952419553286) (lf 1144046255204073483) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027382921) (lf 9371765743541136310324) (lf 14027382921) (lf 14027382921)) (node (lf 15369789603) (lf 1071971068376105040) (lf 15369789603) (lf 15369789603))) (node (node (lf 46732801187861) (lf 3473749) (lf 8191291205416773091360) (lf 46732801187861)) (node (lf 4228243495) (lf 9150666008041444212760) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 8486457137089800208438) (lf 16040714439) (lf 16040714439)) (node (lf 130857656139978) (lf 8191327221019652587528) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 119307817394327) (lf 3506557) (lf 8191246178216592326704) (lf 119307817394327)) (node (lf 100617327796375) (lf 1026915279751708712) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 139653010145376) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735)))) (node (node (node (lf 73735) (lf 3260681) (lf 8191102048734865047574) (lf 73735)) (node (lf 8264866511433774596240) (lf 14362001419) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161600707) (lf 9150404810258172526636) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 9150621011627589025888) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1433735) (lf 3309873) (lf 7305703371390492999706) (lf 1433735)) (node (lf 3288670245) (lf 1080947480969150488) (lf 3288670245) (lf 3288670245)) (node (lf 12175202411205714526218) (lf 8633995059783214399540) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3473761) (lf 7969930278730879074340) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 8486313007608072929308) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 126456320278586) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856929895) (lf 6051207673089068548108) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671595675) (lf 10201686040) (lf 8191327250706466537534) (lf 10671595675)) (node (lf 8120623129) (lf 1035927976698888232) (lf 8120623129) (lf 8120623129)) (node (lf 122609976631447) (lf 8265096220299510841420) (lf 122609976631447) (lf 122609976631447)) (node (lf 135255098540210) (lf 8191029990041315360788) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 10268844169) (lf 3211543) (lf 7453340372176197894166) (lf 10268844169)) (node (lf 15235080355) (lf 16643981323) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 8486421102795223040044) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 9372063014101892137072) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219409) (lf 3244351) (lf 7969930273233320935450) (lf 5436219409)) (node (lf 6862972516324592599178) (lf 7896026202248525037592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8855473082258443518004) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526599) (lf 7010483398720960593928) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 118207768879251) (lf 3457387) (lf 7674737338654227218470) (lf 118207768879251)) (node (lf 3959873587) (lf 128653330300956) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 9150639005135377612858) (lf 5839151123) (lf 5839151123)) (node (lf 132507192090799) (lf 7674539165976971395084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478164980977407000588) (lf 1105960) (lf 8781587038866296668234) (lf 10478164980977407000588)) (node (lf 12819325099) (lf 16107044904) (lf 12819325099) (lf 12819325099)) (node (lf 66526963769431) (lf 8634112166567665778764) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 7010510426915794632724) (lf 17114800375) (lf 17114800375)))))))
set_option maxRecDepth 524288 in
private def p41822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec0b94075819621b443889b11346216448a8075000e1272624d2230aa530f661e8c410ed231229b2c06b068e03a203dc07b25da093a9afc223010e4d7a9b1c6890aa54d861dc88b6a6bf046c9aec3b925d14d6e2b280e8a6b303541ba52d18a36017c968535780be127a9aac0cb10da26c44978550a6a71e841b4528da51a032a9a8c05f000e01d243bc87701954d3e02f819b02e54d3638b8374a6971ca427152218d2648829a4c85d1265212e02f884aa68f2134251530983364c229a2c86d01954d0e02f807aa683032c43689b110b201da99fc4c10bdd4cf694282baa677068445b499d937226743e853398f6e0dd299bc05f05ae00ec039533587ea1092999c85d11b54cc693f807aa65f066c07a82db066622da996c05f00e94cae02f803d00e94ca63498552a64f0344071882d0eea4a5e3d08374916f017c9648957116e0ae40078005252d4b2602f8861110a4b22959d2b3057d4c96416842a9203261c48053238f6e0dca94dc0cb2536093a990c30906dd4c7e95f888ca547005406592a3108d231e4ab88c6a63b01a411e85d7031924364d1890c9237241448d531b8f660dd2437c86f019548860658553244221b298cc10506dd4c5e976824aa62b015c989c27305454c46068836ea61f217443342ed87ea0bb293cc06b24f14c3604482eca617271c479c9b911e54c2602f80f50436092c0b89307a57e228a982c55b0d5d21ae463895710d54b4e09f8d9e864f0234082832725a54c0e1a382c8a60320a44d389b9136d22f64ca88bca58b034406e92c490ab21544a05279868e49e24d4c9ab135121d643a80ca9277252c4b189cc91af26e449d48bf91ae22fa419c7f50cb620ca97fc35708814bf61bf841d07f549f6081927c938727144e19264a5f704240de8080a5f314d4074484f8202213a97bc2ef25eb032c95188c0a5e726c445f52f184de1b9416052ef934622ca976c8a310bb268c42e52eb8336092a974c06101964aec0bc48f1938a23c2973c8c111b20d92432c9b310c948763e88829243a266a972d2e110654b8e3f0926525c320a490e89c2a5bf387c4b352dd8da24a463e8929112cd4b4e02980aaa57326cc46052b3a57222ca457c06325a5213e04680490155213648d80cb109e21da422c8af116e2114426885912324aca96dc8710195212e065886d10e221144258859122a4ace9598076a5b3032c24f887125af268c48a52d5916e255c48c52d384de0aea968c44d093d4b3e22685c509494b360d092aea597046c95b488180c203dc17281a1019621b443888451096216444092c980e6000c0b852b5a56a032a46cc9b311b14b1e1188440a58b012c04052c3812614bc07452c1a576032a95bd2b701954afe4d18880a57b376c6e987691b994aee44092b9934621c295bc873246e05c295ac87506ce237e42688dea567001c24f527d811a083c93e487d936221f2958c061007603d40cd92af80e649fe065927f10b1223e4c3888ea55b08dc22052ab869e1102949d293115d4aa61108170a54f26c445752a580ce0202445c9b3111549de0689276922326c448852a3936621ba950c34908814a7e044833101f64a72946d28d10e94a7612580cb253749fc45052998246062a441c883130e22d294bc17100e64a5643e92939362216243dc9b310f54a464e2899a855b0244156528f8fe64912946c2b92517213445b528986a60f3a943c9c712f726e44bd5285916e032c4268874855b0d3c18142a5854a0074156528384de0ae246bc84511ae0d8a940c3630196235c93fc9b110d949f602880aaa4f701ac1a9927984e60b224c9c06b06a609cc165485390a6264a93bc0d3088149d63f5883124e7390440c4857803e00c415148519386272442b8851131a25d43d582d90dd510fe29e86a6887b10fc071843ca4e31e0441e526f890616a2936c615103549ae13e827f0fbd215642a89aea4d31944123869aa4cf06141e752658fd648b2470c9b911c1497607386868d3b20a434e925d136d498e402881aa4c3014c153525f8fee20ca92ec9b912b5496e2c0861724b305442d5522d903a20ca471c829245a238a4cfc99f0fa1495e2b587b8927b26ac49e52558ffe20f2929c10f06dd25164e28944a4a326ac471524f805a00bc365524d85060d4418047fd8ffa18040b685caa4970d3c17f5249869a0c02923c4ed0a1d491640e882f0f52490e4e189c51319490634c923f935226ac4ae432184ea0c8417f523d8bca177409a523b80ce042c04048fd936223f212fc0d501ca097a91cc917246f261c44146f98dde1be43ef523581b6038401952338ea248c63f186d5245f20a44b5922d935626ea13bc27704f21f7a80ec54101d1404e3e987d90bdd3f7e80e8fdf0b7a404a4a7c9b1129d099e06780dd04c5098613380d104c148ae63b840f1ac948a63ff881aa44f0dd4912c0e304c5488e4889221936224ba2f9c34b0f3917b62f987d50bd9487e150829b0065173e2ef85cf039d48764e289b4a4370d44181521984f60bfa90bc9a712d326e44b45215862a484e41488d1132a26f2908c7092415483e2ad856f01d139064d28e1f938a270a70ace151c3e17ec7204e158bfe181470a520d8b0a161c01951e3a3c647543729178a41709ec1a682d08a031d4c3278500a41348241ee8d1d0bfe347a904cbf50bfe2fda40cc7e11031) (q (ReplayFast.packedGroup 6 0x1d0a9ffc3af26d94e36034938c8497092c451885d26594ff6076803726594fee19e92daa7f31a9413153f7847e10ea9fac3f504460762434c09b10d2229412553f3869208fc9bf501d847e40729f8c6c10e894fbe309858124dd4fb634b854ea7d7112424e53e98efa03a29f3c90511714f960918192a75708ec03493aaa7c7004c24f53dd8a824f7280ec35720394f8635d8744a7bf4d242a752eda5da09329eec839279d4f6e1d992a8a7b30df41fc53d789fe02729e9c96310ee216448d93d2a7ab09dc15353d380ee001c24e53078d2216ec126930702e54f462e28178a79f0d5c3ce41418b3605029e6c3a908754f169e2843aa797115425953b184de4a9c97982b927620bc29e4c5b30dbe12ca155c27705554f1e945886126854f161ab883aa787112424f53c1901220ea9dfc12303154b9e19892e705dd4ef63a88980a7774bbc49953b980a6040c19593b7842202aa9dac83906ae110a9d9d22f0da54ec61d493a787de10ea9c0c85d268522fe044830b117d4dc60d48072917f09b445f445b88b611643ef536f844a258a9afc073252a4aa29abc8090ce620ea9a7c1090386012c952534b936e258434c5345925a26da99ec19b25514cbe15c928b10c201da994c20f274d4c9e0ca934287a3063440883ca87930f243eb83d0a5ab4b5424f52fd918a240421252f190ba01da972c52d264d01ee02f807a917f0cc445f52e380c64cf2959c06325654b3e40e92e4a56303d49b7484d8a462132422c065108949d610d92b085db0224176525f81f2153a913c51f2651271619a83689383022c9a549bf81164dc2334c52d0cd126f619f935e9377019497849b98a4a4b3a4dac81d25c526ce0879226832f086c0cb49b180da4e024d5c21b269d268e10d932e933f14749ab499590424bf24c5c81d24e9262640e925e80ef017c03b407380be01ca03cc05f00f11cd640f87348e63207c3984733903e1cca397c81f0e5d1cb640f872c8da71f8c36941d9810e076215cc06305710bbe04482ee83b7021c0ed41dd810e0772250c0650941127e032849e8137021404d44e18116138224ec0650939129603284a48947019425142bd80c60af2160c06305810aee03182ba857f018c15f417980c205e20b9c06102e505d6030817482ef01840bb417180c205c226fc08b09bd0276042809c8a03151c28043a18fce0e822d2c7e50b49168e3f285a28b431f942d042f181120bc2271c08b09c520be40e882e87f320841fc43fd90420ff21fdc82107f5167e3f2859e9063207441846d58fc61b52367c7e30d9d1b463f186d0810301a404049879356267a090c9ab024125d64d58974929326ac4a448e9935623a24b5c9ab12d526064dc89b4924f26e449348cd9372233244bc9b9112d00564d1801491db268c476496393624d1248ec9b11301241e4d8891c91f7241c47d48e7920e239a46ac90711a9227e483889e9113241c444496192c625824a5c963129525064b18940925b258c496489d92c622724bfc99512fd25de4ca897692572654495496d932a25b2424c9c5109125e64e2897892e327144b84905920a262a4acc90512b12536482894c926f241449b495792ae2622456c957115925564c3895491df261c47748a5930e2292423c9b3108d242e4d9890a915726cc4554829938220a24dbc9bf105126d64db8828934326d4414499b937a20a243cc9bb10511f464d087d09093266c3e8412190f2048200ac8490029211e4238014a62f03d402f9316a75f0fd4111833b08494db6031936ca553046c03092a8a75b040402492a4a60701ac9814833903a20ca97dc06725f549b6401926ca49b0244926524981224922925c09124950c8604883208167023405940af811a02ba908c06b24210b2603582c889e7024c27942d180d60b42166c06b05990b2e03582ca859f01ac167430781220c1a17fc09105fd0c06048830086070244181521981224862182c0910609062e034818a832301a40c8419380d2064a056c08d015902ae04680aa81630234058418f80d2063a0c6c069031907b604781eca41701ac90553ab86ae4be245fc8bf05dd4c5e98b8072a53308bc03481b7253101ee34b807aa7531b1c01948d1932a23429d3c10304b94e96034822f037a062a46cc33501f60d8a460c8d911814e8e3518260896701b4259528385b64a0a9d0d2bf11fd4e7e343933b8b12192299ac77b1081240e4ab8902a50703dc99d48b3867e018c111933511664a0a793c2d91e4d4e76110939b876622da459c8b3134623fa793c2dd1e4d24964828924a477013491d4081809602029ccc5630a1d4e5e1d982d917a94e5626c81ce832f04640cb8170a727023c11c937ea7230494019538f80d60d5437b82cea71b08bc074538b84e60a9a9c4c4b10be14e1e0859385868e0dd297ad2f505e1486e048921aa4474d8c132487380c6488a065c87301954e0e31986aea703044c29880e8a6ff044c9bec53301d14dee2b686ae810306e4040537986964c6a9bbc7a50aa14dd64888858909b017c045884d25a14dce983824ea6e311349a5536f80be06b416e8073000a0ae2959d2b301954db619c9282a6d7195c90e536982264aea9b3c913123f26cc48f52bb81220d140745223875e0b0248ac2dd10db017c065886d1362216403b800526790db61b680e88cd320b433448718196) (ReplayFast.packedGroup 6 0x25a436747818f0256b6403883aab571fb440c55a98b02569e40887deab4b18ac93755a38d6a1b3aad0c23129c1567e3f58818a97f1934a5f54b58d764f84a5a873eab3b13b428a559b925a25baaccc6bb05e61d029a2c8110bd5140632793450a01565e3af86b70e5956560d681b30d3d564e23d848d0065564631494a2ab1f015405953f1812602449f8558d92d62642ac5c62f1035505ea0b8076a2e31ca48b855898762452aac3d087075e4182ac2c6550276555aac1c7fb0d6e4872938c80724e1560614686d4aaff1acc3f1921caafb18dc40d557baaf63dac27b8f66aaf713ec27e908ca2f342141d99178aaf3113495155778a8e4d2aabad4e30d3555ce30f94a4aae318c440d461b8c365292ab7c5610d5d55b64a0859e950f1d6c543556b8cb226d2ab4c62d0b55289e3ae8830944b024c04887570e9a28949f08a26aacf1844a4755659fe207cc7a355639052227c0ff5561861e0c2c7d6555f9f360c348aa555d812602342b38512aab71ad436855598126023c3378646950f024c048874f0eb22a1aaa9c093011e554aaabc5790bfa1682aaac821294d250e4738942aaa7160c3245551806e01caaa7c6ed0fbd55364cd88530f51551e31194a4aa5b266ca38c96d0d9d4b86a38872e9fcf4b844184a89904254b2543ca8927c22a1a55dc09301225002514ca2915761d545134a298e921d3c5144f8d9f1a3f9aa9dc0d7004e551c0c94f8daa763fd40fa8f8c9fcf3f9c858554b8ea626daaa4d0ef224e07cc7dd55478126023c99d485590aa1682aa2c853133551e6a3c8878aa87529c2cf55418ef61ee2a9fc7e11032269ca9ec96913021f143684fe79fce07dc7bb553b83e207cc7a7553983ea3e5aa9bc34d04f60b2aa9ad29502e154ce1a39528aa630154057552f8f821f2c2e3552d8e9e0bac4d088f107f10a0614082830fbd54ae044833110e954a613982caaa4f1a1c0688574aa4b148c22684a526cf4d9c27155238d461a1aa90c1130ae9547e293844d0dca1292a8ec6e50945546e045852512c5546619f822b25b5545e16b826b0525068e0d18176aa2b1a3c3335513846e101c0f655118fe620c2a87c10f2a1b08c4074550b821e542611980e8aa0f0d1418e950584ea0bfaa81c02f29b648340af5501821253fe02692a4a9fb1d44a6549c393862692a78c06929e153ee35a86d2a9f313ec27b8f50a9ef1eaca7ac853135944b6896849ca9e73d640d18f40a9e301b42f654ef8a7e20eaa76c11102063d5aa74c30d29d153ae48288c8a9d3026c435930ca9cf1c2416854e58e521382987d30f0135538e4b089b6828301140a054e181220d3c07454df8232046c7a1487180c221c2a6ec05b0065536e36194d9901e1f7aa6bc0d501a620e43cd48c186620d8c460930ca9ab0cc4136830b05dd534e3d28368a9a308d40958192a583086c960817686ef08dc203834f08750dc61bb80d306e1533e175876123393906720922ca99b0ec482e54cb8d661b42a64c5790bf21682a63c6eb12e2259aa5fc579297d4b7635992dca98b196c41994c38d3653064b089cca97f17e441985a1127a2722a5ec5890c89059e09281ec82c3059c00d8160a9771d844184897912e256aa5cc58324dd52de2c185a8a96b0d4419054b38c62528aa58c1070ae952be3ea881aa95b25ac4be54ab9336214c3d748cd919a263aa54c107015d529e4a089b6a94b200c40d54a38b0616aaa50c4ed284d51763a5945ca93f120c2d7549d91ae25a436787cb0b3d522e234948a8e631d24398549b8b0616baa4cc8110be9525e1c29484a92b20441e65493891216c2a48c99b12fe1ccaa47c5810b5552361c283a6a917158492354898c4a16a2a43c48f0db95216408818507991cc63b08730a9071aec39f548189da190aa3fc811030a18842f7547d88d216a2a3dc1e50c8951e649e85a0a8ef151c3a98502a8eb11a436754738d7e1af4019547192f22682a37c5830c8551b63ea864286db0dac1b6546b8f0a03a2128c25904a203a2a34c3570f31519e09f81fea8cb0bdc3a0546393420df447883fca8c34c0440c545f86fa0ff2a2cc08b010a5162a2ec08b01125152a2dc9a912f951662a38502a8af14cc2b980e8a8ab1ad439954538a761e62a28c06312324b5c94592db00160aeaa27c08d020603a2a26c01b0545512e37589770fa1512602a80aca88f0fd421653f982224fe29bac49f26ea01daa22c23302224df24dcc0610b8a26e491c8178a88707dc04d5441866a1092a1fc6c10e7d50f619a887512061092a1dc03d093e44b69ba932c9f273e4c27f912ca8730124056543786961ed4a1ac5350f3150ce09593a4a86308d409581eca85f0ec40b8542d8c661ab2a15c227077205c2a14c6db092e13342d554278b1219ac32154258316064c2eb81d4a8470494116820303d9508620a82a4a83f07b40998642a5cf0c2c13692e6a51b021c031833f04464a329d4c6c927511c1637f87050fbd50761dc93ae88c3118422f87dea837246c24e5419882a057a97ac08906760fd497a5417a5260aeaa0ac2dd26d9135626a81cea827012497d54118f0620eaa07c26b266e4a4c15c533982264ce29d8c3392761503629e84b291c7238c1d0540b80d208ec0745409901219cc41f409d806e13fc996930f0139501e43189370aa5501611e818aa807006c95254018ef6))) (q (ReplayFast.packedGroup 6 0x4f5e07993d6aa1f0d24a8755238466548a991c1132645510e01f9442a85f089ca1754598ea6516204ec0f301390bb619d82eca44f03f491349c581f627124e0c527138126fe29189be8cd308ac33449bb867a26eab1dc05b2c7558b628d962cad0b0d1cb1355bf845e56faa7dc74b29f5565e3a49596a9cf0d54a7353b5847e4ed2a64c64d29914fe611993f8832f01840cb56218de25882b0bc34f2c2d28963ad8a24a49b1ce49265219869a4862b41c4f30b065a0622b85ae84bf06fc12f567f8dca2112b3ec1e50c8d59eeb3d96730165517e043808928bd59ee028949aacf315041a880e8acef151c34c567585220c62b39c1e52c6d59c61c683caacdf04f4aab566d8c2616a2b35c625296d59a631085ecaccf0a343ac94caaccb0d1c1675663805a006c154407580ea0004006912cacc31624935560b868e0414b0553b782064edab2fc273059959763a886ce943f287c15e564f81ee21129b8c449007a0b741d9964f10b22444953849f01920afa949c3b303420b7408c803926e205c406280b7057e4a4c039537180720b7444292372516217c15f80b926e1596e94a932cacb31f741e75313809a4c4ab2bc19127ca0752b2ac1070161594e18588d8aca314ec1a8873b0f31211650f8844ac9f068403c564d84d60b5415c55bd84de56f2b25c67d297954e602b8164a17711aca7d4c8d991a1d547194f819f0254e485d4edb9fa23bcc0cc8edaac931fe43f787f51cf1591e7e881a51da306ac768564582160dd2987c037261d590e3a886d52b1b56343d556418d2e154ab1fc26b067e0ae2a1cc101287158f602581230372057ab1dc31d0db658e613a82a6ac6f160c32256358472059ab19c7df08b658c63628032a4e71fac939882eac5f1934302953eac5b112c27b84dea49309ec924562b867e0ebc959530f81da4c3c0395629835a03d403956278dee0b3a363c6c709d61cfab12c10f04ba105c1b755d7812601a41e383bf24d61f7c2328032ab87007c22b95c3070a575ab11c23b08851e5e13982d08f2b1e540738796a98f1acca7e8763298d58863e987d924d6587e1a382caa63f4c7c0ee561d80aa02aa7eecedb03423f7254dc5fd0c02180c7104a918eae1b3a546ca9b152217fc5464a9b8c0a17ec54d561b8aea136aaecc6e52bb11e9e3d38980ac330814056552f84d654baa71d4e30d3d585e1ff8320ac2b086c07d8870aa574c34463952aac270ea41bb486983ee03bc4344f8183ee07c47c056118c520972b07c2292c1b17140b9560b86520dbab04c08904de211ab03c0dd0042081c20081ecac0b1f642d756038772268ab00c7630dd157fe13792e2915f0ce4457540f85ae503aaf0c011094954be16995e0a66f54bc37452eda5da4cdaafcc91725ae48dc96d800902e557ae35a874b0da1560e3ec87d30be1560648f88b0a8771acc3675375867e4d828c5c21b2155460e00684a49f23460c85a81f51f21460e0fb81f11ef545be43e81709dab1fac4174ed389da1cfa054c0a90a2d3b1e22684de9d8b3b1476a8ec303e63b4a762cec51d8e07d477c4ec583ee07c47624f3f85221d6436a4a0f81ba033c0ca8265141d281650295f3140a03740678021002e06541328a0f1e7e3cb431581629e7f28e41ed89fe9e3b193434d4a1f802600149ba4a1b86f61d3cac14a138482072a508c7592b01283e03480672bf1283642c89110939281650295ff29e12816aff8a04941315e42cf4a059e3a287c036806b00d2019c79f90a3230e47e416e854300da019c5078a0d0b82136c390871f0e3211a450d8a111426151c3a886b3140a1b3c241896f14122504326859e9e3b287c2a1806d00d2019c78e8a0f2bfe17b450685f91412136c39084831436151c5024f2d900a57ba78ec0df019e01ac03395ff1e5a3c74172916e9e5b037c067806705ba0b64796872106e945be390837522dd3ce6224943a95570b4c16b8f2a9547038406e806d00d258043434aa180da01a40338f3f1dea16f479c4a1fabd601b4035806900ce57fc2f68a1f1e7e3bd478e8f39076616f49318a40943f57ac40d95eb2bfe1ffc400806900da17b407080df00d61c8450f879d05ba461c8c1905f231616f45508aab0ec62a8a50fc7ff10021fa4390871f143e286c5098a110ec61d4492256018b1217c2affc0e101ba206ca5287ff0d0d57f60d28edeabf33f44afc81a72bf7067476855f980d23f4403395f79dbe066476a4fd1835a06a40d08fd0abeb0b044418178abe718dc4ed55f1879e0e3422055eb8c6e134c06e80cf04ca57ac4ed55ef80d601a41c283ceabdb276c4ff83e1145957ae03480672bd63bc40ce8f00abd706b40d0903eabd301acaf482e505c64522af4c06b00ce3c4c16f8f06abcf0aa4af2c413054d578e09e94c8a6a3217c48b93510939510610e9440abc30ccc971539b83424e6a422c8450575577e3ec87dd05095776183840f0601576e13595d986820aeaaebc5a902c557562a792f1a5e224caae9c6c10e8d574637e9528a53b087494e55cf901620f2ae6c33701e24b6aae5d26b0591572620880aaa9d30cc4a7455c78442046c0bc55c5844e04640cc942eab87162cae0c4650fbd56fe0db818cab7b0ce416055bb825e17840c955b98a761cdc23284f2ab6f094435555b5933625fc39655b3858a0f2aad8c06b059600a407455af934e) (q (ReplayFast.packedGroup 6 0x137440f8b970e1e1c6c6d28ced0fce322c3a7899b12fe5db46ce4c8b903e31ec645874d194d33b640f976b19d25acc6534b9791ce103c5cb4c7f80a602ca5cbc4dd172e33b43f38c7f0fce1374bab881f133625fcbb68c9719221c546454ced99de339c67687e32b6a1da438a8ce8972f2e5c63487e1192f5dc46cd4c7f99265dc47144b978fc233bc67395b50ed21c5c67448e78822239c5bf840f0822239c5cb870f103e1f9426e8b530e9e266c4bf8b852eda2df25cbc40f11ce13742088c7f103e2dcc5cb8b7a98ff10445a94b9788d61d343f289b710f25244496896b0a0a0c3c85d48e7881e239c495cb97193d239e2078c7f1bfa5c8c26e95632eb204fc3f2972309ba325c69b80990f921c8473647c98fca0a4423588e70a0a0e8449587c9133534debac8df71c0e34dc1c688052e6613cc657c4632b81325ebac87e5190232846578cad08d620744db89410b4a168c2fb85770af25bc464b5563aeb21f94ab18d8f0132375c40e89b7125a14142358dc2aac75d6409f87e519023284657846b103a26dc1ec894118ba16942d185f70bf615dc9a28c969bfb1374681871d2e9931fe38e8c7e99bb32ccbb68ca8994f266c4bf976c98ff33742078c7e990f075c3224c7faede31fc40f9757190e0264ab181d70c8a118c64fd73309e5321e3f2881f2eae266c4bf84dd190e5db4bb88dfb0e2a37d2643d7711bf931fe3f2881f2eae266c4bf84dd18fe5d8c6538ca52eda1c5464f4c7f903e5d5c4cd897f09ba321c642976d0e2a31fabb4d7570fca5da2bb7d7572ede04fc3f2881f105226dc4a09773125a227c26e8d8b0132558c281820103ae150c1208645297a1aac2bb85a12eeb17ec3028e3eaee71f94bb8c2912e415da662d976918b15dbe3f2975718ce5da463757578e965d5abb4c46b2ed1337638e8cdc972f00c400f8b96ae67039c06a9732aedb1adc3b4872caed71d3c3a68c4eaed31ad440f9760aecf11ac5484cdd99ba5d966668cc52ec711ac35a881f0fca5d8643c975f92d62a42ba1c4112e855d764b590ba9a6f32047048d37052220741bd88e2aeb714ec0745759aeb21d643ab8c80aeb332843ad8df6aeaf1d3c3a68c7caeab10445bf575388222d5ab99c36f2e655d4644f8200ae9f484c18c574d8fca314c67c8cdf0eb611acba5c0991bbf26dc4968504972f119422b82a30db92e266cc865116e92e1e5c48ddf170e193c5cb4ddf8ca2195c6ef4b898ca6193432a8b88ae935d0cba257479742195c6f457459b0a195c5ba57438ca619545b956fd9b465bf46635741851e3002b9fc52f0d4d5cf61f18bf699bb1d343a58cdcad4f5a9c668573b92821692b9cc3d91a555cde2a186a69ffb32d41ee8bc69fdf3fbc7fe81f31eb95cd61f18bf0ae6714bc29d87b8ae6316440f58644ae5f14bc27948e791ca239c4a088290f8e168ab96c433101620fab95c56d0d4d529ea5385a4ae5339742fc8e48ae4f0e34a6d57258cb655d2b91c45d0a6e13cab90c81f0d6a1d2cb8fd22f0da15c761ab87b8ab6b207c35a874b2b695c6ea2f8a4eae3320b454245098a1252dab8bc4d30b515c5640487deae27134c054571187ca2c5aa2dd45b2b2d5c3ea608698ad03024c019815d2d015c360728442a47f1a6c91f8818a723024c2d485ab08ae4e42b85d4230d515c16b828125293d5c2653e83d914715c162419704ae0f1f843f38a32ae0b49bc2d7862d02b95c0e1a792acae030f8c60156ff87ca2c4ab7ec3d91a355bee1f28b22adf30f9458f54558e965152b7bc1852cd15bbe21996eeadeb0db43dc56f38d4e150c3d456f1900617aab77c80b10855bb616a86eaadd725044b756e9900e1c32b73c7cf0b415b966d685ed163a0f640c28d24adc75a3c66856e18fe61d8c41756d9a9fa1eac16986ea9c675b6471956df82260dd2b6ecdd32db71d8c6e556d98ec638aab6bcbff07aa349ab6ac33f273538b63b087691c5933fe3b0876919fd5b4e2c687deada31ffca0856cf899a1a9ab66c123079d5b2e07f9354ad930f745fe56c797c60f746855657acae074a718c75f1c611cd635b87690e693c7641994c11e395b1609f94c8ad8717ec2d096c1928226bcacf56bf82d2172ab5ec5610c621a9ab5dd40b039d5ae64d78818ad6f124cb5ac29f0db95ace3f087e519d95ac63b19510ad5f08b407456ad890a1b72960c06125815aae40e8981134e567aa2dd45b2b555aa61f18b44ad4f3754b52c3e317f95a8e3af9202ad43269c40c569f8fc65242b4ecdc72d370f64690569984f60d34183568b897a5a2ab4bc7ff107d2ca62ff8b28ad2b1594b49c4870a2d524640f874b29215a4638e8cd2a9231ad4a4854639042518aab1c7e5027e558ab47cdd507b23492b46d68d0e921d2c6e2568d9b861d446e9568b8e1a1c8ab44c3510f355806668874b1999341611682629a07207440f8d0499f7340c67c874919f5340e3a8874b1a05575607c95d4a853016ca145425847a5092983c21f260d4bd611192f4a73b0b749ce407b81f201eaa74c7f32c014d4607c9350a7370b749cd40f181e253a2aafd5612abd51fe2c4947eab9b0214ae654d381fe534aa8cc0632a31549e2999526aa2b147ca8a49b9845226e2a23c33b288d4a0e1999282909b03e442650bb8e9642eaaf1c64d2bc558260319608ad0f08940ee55178076545aa8ec52b2a39) (ReplayFast.packedGroup 6 0xdec3c085832ce619140eb8c970fce1c74bac85052e46326c2fb85ff0c165b9264dc4dd06f61e042c196730c8a075c64b87e70e3a5d642828c9b08ae563c27980d50a5e34145bf97590ca2363c6398dd701322074b7d8fc51f961a4c7cb4c9baeb216a46eb881d16fe1944b7d45059cc637c45d48c9b103a14123c0c7210f0156962c195a49cd31adc734574d901e5d1636287deae87014408280aaad031f643ea9680ae1b039cb86573b87b20f9457d5733a42e2062b40c2c50e1951863f09460ac230394b0845058cae1412b3dd7331b79325e64b837a8f030dec3c08c978b0659ccb40864498a70f8c4ff47818f0224ae207892a8f030dec2c1864503d25cc4b39878118a65a04012970098a70decb3985830c8a5a041bd96730f022e0c1bd85832ce65cc432281e9004a325c35a874b081e1e0466a84dd1b2636f463b80990522314c234967b0b5216bc31682611642057412396d11f0d325e6e3878186f6160c32281e92e6259cc3c09681192d558e1f28b18992f160c32280252de11e061bd85830c8a59ccb40878098a31d2c64b478186f659cc2078c510fc2160c40f97572ac621e44b58b7b16a60a44a7d878128f9558e2078c5109ba0dec40f85830c8a075cbab973b0fc221e44b587810b5211a4ad147818fc221e44d485f72b565bec3c0972d2ac55bee3f08879135217dc316959f2df55cee3f08d8b18de14164db8099113a24b42824c5198a20decb398b5698a3103c1bd96730b061914b408c50ae0b0f7c65a568189065c142b185af2723014428b4c5198a21f840eb881f09ba26dc44e892d198a5cec6264025ac2213cc0188025003e5a043149390ac23035429786ab2c221a9ab9dc0990a0b14140ff8469026e16bab99c65117055c06b808b930c9e2eaab80c6570ca237ca5d7d76d175d37be6f7864f0ca22e2ab78d6e31b125b9e32b8b78adc7193c3288b729bdf37bc32b8ba499b75b8c66d865716b95b8e327865116b15b462c1805b00ae16ba943c7692eda4a1ca88569b871a20143ef5241a482567ab4ac38d08155806bb692871c5157063ac8980ab6b5cb4b71556daada25baacdc291051e2edaab1c3d91a45550e1489230a9231d6463953458eae11ac66e4f1dae023772714c7690fe620ba6fec46b2939322e2358c8b127e167a1cec39d243933d608180aa992f1d3c6374a1b8ffe5a5cb68883b09e656e42318645080a1f7a4c3c99b10f225b4928897d87421f3436849298af221223e4d73b12dd165632d882e86f71c74494859506f637f43ae840f09ba366c6cf87c918d110d60f484350c8a23963ea883e8f931d3c35a82910e5a52b4af54595998e0dee38e837a880319345b4437b92521044207840116fe37f43ae84112e5a13745ab881f0fca1e045bd874b0d6a1cb44be896b16a62df45b182910ff60decada94fb0b2a261a200c9290f92103c64b84dd143604fc32a972d0f02370cb4787ff2d2e1004b258c731b9636b43ac82910d6633d4472894129925af46dc4a1b8caa1f946fe875d2e5a1e047149697080219142bb881f2b6a31bc6e08a1b1a4138a632a87e52b6a5a726fec84110761f542008644992f334432a87e509ba325c3ff883b0eba56d46664c518e961d3c6284c97ae5a1e0464b85670d4e335465a83df0c662bda64bc81f0caa1f9466a8ccb2c02333c3028981134e56aa494c929192e10445ba4c978e3a24a43e4840f192e5af42b386a70bee36946638c691b360a446cf95eb12da26b4acf8da2992f103c4948dfd192e19446cc4c9798d2367c3f38c969bfb331c494c71d125137de1c68d37901e0f3a684c65b1e39340e2c4934499f3038c12e4cdd8fca550a653c7e519ba26da494cca7125210443908b82994f24a4baa8ca712521f242078cf90ace1a9c20885f716f62d4c14895eb12da26b4acf8b8499f3329c494840f082233e43f28b5305225c8467ec64d16f133e62088b7a994f5d4c494c7c9081e24a46538cf90caa1f946e18c730eb237545fe8dd7103a21e44b587152cce372a67ccdc3027e195467c85670d4e0f943198b1c99f331cc14887590fca375c6dc881d0c0a21e4928893d2dce0e8267bc811030a17ba67ac3a10f9e206c2fb85a12dd61b42677c3e115cd33764a0966e994f103c3e48929194e3372676c5670d55337626e8ced103e1f9432a874b133625fcbb887210e961c5c66e4ced903e19543f284dd18de1d3c4cd897f0e9e37246e3976d0e2a3702653c4dd081e1f2449486550fca329cada977318f21da438b8c70994f1f244948b9787c62fe2494ccd11a06333432a87e509ba24a45cb95b4925319543a587e509ba56d443c89a90e2e329c2fb86051252337e2b386a6994f56ac6674b978e2e1c8468487691a0124a667b876919e9027e04f969491cf1ffc41d47c9881e239c49587c912525cb468d83d517e524a6207892b198e1f2620784110f922dfc208975716f62dcc32997628f93239c2078929172e1f22629c5052b361b4a3e4d759027e195426e8d8f18e6370c04c87c8972f103c47389292e5a13745cb8c52991725b4ad14c53aeae19543f28c532ec656d43ae883b0ffe364a629c7211b8d2e5e32a83d92ed25dccb4d49298f0213745cb865519be314cbac8cf919fa11ac04c86b30a0a5d7c4944b97aeae1954bb248e791ce5d0c208974491cf239c6cf88e7081e)))) (q (q (ReplayFast.packedGroup 6 0x3e9418891509f53024cc2b4f9d9f3a464c7d8830f22b13e767ce830b06223ea27cecf9d061a454ac33d81f2b4d61962998686b0c70d1418155a78b12569a9cfd39f0c8d4f5e07393d6b0c30d141a58740b0bf0d1417f585d846a0632988c0e32621616e93b834906dd4f5e06a836e8087010c9eb585984ea0c127eecfdd03520664779544d805a5132c2bc4570065615639482eeb0a70f3c1e5823b03195e4ec2596d32f255ace3f396b2afcf5924bf354f1954653c2c28c18524ce5254c27c35305955cc6b988af707ce2f1ab7dd6fb0c9161361ab879eb05b60b465954838d76520c3a282753055612e1c295a6b0930fd4568539d83424e721e8c3d10791611e2c881e3308e5dc432458478c86191427981e3246961160ef8644b087203cc0f87deb08325e4397583fb03a2f52c1eccc930770f8c5fa5839ae56331ac1bd1b122ba0c2c8cc5835879e60ce09787deb063607c1e5582f8e9e3372c16ce7d05d6360ab69c8112da560ae3a2877f05fd60a61c4838b006539063f5959f08363902c0fc38f303d609e03580df2fe1609611e81d2b047034c06a879eb0431624321581f872200cac0ec41d17c5606e1aa82cab03320bc3f98dceb02f359420e8d28ae7b5cf466557e9afd65fa278ecf1d19ad6056408858d07221f7ac09c185079160463ee83cab01f2c8c6ee83e519ad518e3f39462b01b095c35657b39a3e5ecc58b407580ca01d2c05ccd518020f8459058099a5230041ed8b20b00f355c20e8d1ab00b23a44e45803ac222f1ac00c12702521f7a6a3c7eb1a8d5ffe06a80e504c95ff61198686aff70f8459157f99a3210746aa57f787ba28e2b98c3e52e615fd61f18bfeae7b5cf46de57f384de4bd2bf8c06901ba11041e457ef8ea65182ba9c7ed1ca15cee7fe975319a93ff6b9d8ffcafd75fac2fd97eb0c122c52bf6c58f09e55fae6cb860316255fa66d18db10bfa2c82a02c5f1280a17aabf3c7f31c9d5f9606980d108855f8e148828f17895f8635a872ca9ef1d84a7b959eafbf18cc9bd547b8cde51eabeec28d24615f6e3fa893b105d351e3fa87f71a8d5f6631a881aafaf2014ab857d5938e20c2be9d4fd1b9d5f463189228af9f15849c157218ebe5c822abc5690aae03a2930c27524c15f36ab18ccc9c2317fc708556982a255a2be5c80d0fbe58c63619630a733120c9cc57c9ae9a00cabe3c3e7162d5f1623e85ae927724ec2e557bd826e5ef2be1c9371151485e3a5828d242d5c16b828af6af8305a41e457bfab1e3352bdec4690b615eee3a59216af73184ca475739ae72335a494c92912cd499e4089266af6f1d84b90458b8b16536abacc7590e9632b2b90c7590fc626044d09721131e25e43d5830b2f5154ae198952aaab71f8c40f9758a42f206490b955a966318242fd8b30a1775bac85d57b58196255433157b387b62fdab72c5f92dc9530ea61922caf631c846e257af8e32348a201c4030e921d3c3a58ca2af5b0544bd5c62f0b555ea635a872eaf4f19346cd57a5903e48bcad157a38c6e48a2bd0c6b70ff61d7cbcfc2b50dd537c62418df0aebb1a1425685eca6b715549ad5759aeba21e2babd7572eb15e7623084b2af371f8cb9040f184de03c2bccc0d50d0d5e5e3a4874f18e95e563ae865911cd5e4e2c5921eaf230f9c588578f87ba2beabc6c35f17e55e2e3048b16af131c746ec57878ec25e161af87aaaf07162c3ef578189ba11a4287498d931a1ea2bbfc65b2dc1265e4b08996aefb1d8c3d5577b98da0d7c5fb5779890a143abbbc981138e20babb9c81d103e39f2bb8c53909e553d664d94f52b555dbe4d689770dd55dae2a186590d315da63898dceaecb1f0c66e54d98d725362646cc8d0e921d3c6474d3f8fe21fb469f576386be52aabafc35f06295d56b9d97539a520f54600573b87c60f645ea5647ac8e3b6ab98c3e315a55cb629984e50a1d5cae1f18bf2adf714e434356e58af2337217cc023050a0be4074568f8a7214ec47356738d6e1d7c3974105820a0dca8eed67323ba1a5c89456738d221a3c892566da24e476c34991de872b0e4c1ca8032ac2358441eb83e117a9584657d83d515a556d63f887ef1a39563eb9d8d2907ae2c82abbc64f2aed51f63b08ed4a5970e4c35f87de9cd71604b3645058a0a1d343a787491905398e03092ca94e729cc3a7874919613816702874d0e9e3212702ccad0eb6381a6f8c1511a0b18b42d84ca1994232ae3a6874f18cd3286639875b1b1d326e3b187a8992f36f41ec8d1e9903196c2ff927283d318bc0f445038a8e02642814a739cf61d546564a1b8cb649a23c0c6b329fa259c4b68e1f12e226b4b7094e90b7256aa282c5051c0a1d6c65545058ea61d54640440388061d543a88ca0880739ac3ac8caa86f7014405541e982a216c2012c37b0a0a0094313972a804b0dec28285830c8a07a4b9896730f02024cb0880250ace1aac3538a73080618a412e80d30206043c28b87b90922286cada879e94371bccb19492b848e07ea282c37b192e103c6828a1b2ce61e0426e892b19a21f9c2c1864503ae5d642828c9b16fd341664b95a506f5326e32887e71bae207443c89b724a225ac44e85831b86341463982911935341609b8139294618bc58e4c9b8ca207ec1d082470f9a2c74369862f28f9325e3c08cd10f02325cb96968e992f103c3c08dd509ba) (q (ReplayFast.packedGroup 6 0x57eab61c089010e3dd2b44c5210a563efa45fcf4d1e8e22fc7a5566d84364dcc0b8564f81120cc41859280abe30ebc8234a4d87662932af1c3d5199547768ee966ca74b4e9400d92faa9ef09ec1a682c8a963048c962818aa82b04acc2e53d18a6e1174259537da8a2127c9bbc00d00264b8a9a0c52d0a421a6297ec52d0eed4a4e3d4962d2fc149662768648a3f319bc32251878246063a8bac355059d450e11d81909fbf19b4b9f86429f9734641ec8cc49c832034258870c9bef06140e94c9b8a361542605c5792d85272e1c2987530a1254e3a889518fc654fc3e087bf2e3d21460ab862d0b591a2e3ec86450c921194bb845b585d21d0a27cc7dd0fae17ba229c97713950d76319980c84e31adc3b087eb103e1f844288c0b297651f413887ab131e26444bd89752b2e1ba411589810b721494345866312a64b5c4f242718fd61d8435b8851297651f41158c0b07ba207c3f0835f06ba0b64375897312ea25ec4c895970e5e326c292868f04e2512c2da84530cc6254448f84df09f22602138c3f104e24bf49864c0b8d6e1d843f594f710320b64bb74aa780b63ea2550c50b29612a66199964e951b1d4c6054a659806297666b83d51a55295e11681ec94a703fc9bb4a4b80be4d02524d26b0599291e048808d065a27f2520c2a3081a492a51ac273059128ce1d99414941f14a49f54a058a3a27e62de93ea93e70434033823f26f927a6048834d01d12796291844d0939278e18182ff05061cfa4f0c22927a123d639d9688912f1aec3a045c18ef61d0200bc017145a314c53e4017abda5e8c00b45018c5e48a2107c0f700ed058e42f932c802f005c4ec8a2d01be01ac03483d91472225cbf840e18d82519200bc20f01c22a9c2808021002e18ac31b81628a030384553820f141e18dc4f040e194ca03845198a350cb62812070c50107ae140410789d913c6038406e868714ca28145208a65140a196c2e088f5127a578c3158a9893c728cc4f183d71495278e06f80dd00d601a4af883c88b8301ac03483c9079e106c3ee838d0c8a294c0eb98b28a0314042e08a7c912f0e341e745c18c6e083a280c9e314c9083e07080dd0d0e29940348067041e074428085c1112e278e4f18a491409225e3008fdc8b8301a403381d1141e2782280c06900ce074428089e10c163f72280c06900ce0744036806b0bfe3f744f28a49154247e48c390a31fbe45d494942678ea61402107ca8301c203743438a650042005c133816502c6297432d8aa1140a2a3403490a300d6461c0ca806703a60b741d98203041e440c7e580ed006e4d7a133c0e101ba1a1c52b8a5d145a2a8450285830c8a299403485c104ce27e4c5c92590406428c4f1819b2285099e010801704cd170655087f50b0619140eb813700da01ac03480670042005c2ff91f9230e428c2e08a4713d207bc328815d03a609040fd88970d3527a6035918700da47e48ba85830c8a037403480211c8249640f689f31bee27a2720c0692146008400b815d040608248a18fcb0336086c01b83e3262d295eb848a6484cf07bc0ae806900ce099c0e949d993b22054c5b49d99c822994b8398b70bfe18145168a5d14ae2044406880913b162e62fb8a65151a180492c89e29c833904c5bca6514fa28143ff880315065c2632d8a5c9c8328b47208a65102a62dc52e865b1506202cb8458b790225c22720c06b00d228b41ec8a3910160f247208a82b16b14ac1359350acef193cb3b411f823e04642d058b386fa0feac58c62d294549962bc85c6a2eb1b949394a47948e49941d9893a949b0ec48ba424b81ea092a524c9e50cb62782520ca410cb62932523c06b00d228fe1d883af20bd276653283d907ca292452689d9103a185c92d89e90ca252dc23493ef091228fc52397618d661d5cbb058af8c5a2a52c56c06b00d21f6c3e983ce90ab215440c58ab8b8a44b2c54c8d714115b663598751138e27244e5896912ea214cb6c4ab3ac0a1b7254ac489296d2a362d98a8d152a17e455958a78e12606aa63c7f3298d534e19b94d2a88f088ca23528387664a0abf0c74b2fc15ea63a597a8ab471d2cad1544381de510aa2cc64f28b1360640e8d80ab7f048cadf58a5900a5f62a81c0312a05570e23195c2a5cb0d0c97252b780c24adaa1ec21d28794bb607a92ecabf30184afc53518dca4b54aec512d83364d4491b89ab0022000c89655c18fc65702916c699298248b2a9ec7e32a79628e3ff883b06ae5a5ac50c7ef0c062062c4fc8070f2620f2c4ec7ff2fb1626e08892f8b13318a42d558978ada1ee2a35c78328d562561a5950ab12719bc35549c39386567ac48c0e301ca1e6ac47c74124321c32c46c08d01261452c45c08f01261922c44c1892b05621e0c483ceaf7f607cb69570582fa0f3a67bc18519ee1f74a4a41018faa1f5c09a40af820202ba64bcc971995563ebdf958f2e0962163ed87d30799620e1e5818108815f9e3f597e6b1031c1c3ef587f8cb21aa2c3ec23f088161ee96381caaf0708c410a575390225e0ab24d6492ea5602eb98980aa697196c9a55879af1e2f541ef8ad2af1f0f9cbc75735ae6a3312c3bc2a330eb09cc9335873870a536ac38c77f30c21ee2c37c2eb062961b6335986b040e1aa2c35c66b297961a60a895909b03208440f8d80b0af1de43a05153aabe46327d8d55f231a) (ReplayFast.packedGroup 6 0x53ac3b8598383020f32cc0c44d08963d4c25c8f50abff0224aff591d857e4acc9538001323965fe16d8ec332fb236ca69c4d71ead236e16c95bb11b6534aaddc6e50a564b5c977849f00265762a97c0ff06820b6cb3f54298a4614747aa8f57012627caa0bc33325c654bc1378f472c2e3d2a9f3c0010016505a9b0d2831e814d569a18ec29bbf064cadd812d0e09260e7a094f326c1247628e93551306247496b892f093e294c2238013089213d46ef8f50a6ab0cdc3d2851d0eea20ac10b863f1e86088c1108f4f1e820d4c1e08442a5cf20ac3434ddf8a72024c19b87a50a3a5dc431f863b0e4a3d0ca148223043208847a38f4f1e8a3d046ef8f490dca0b4c3b893e70575377e03482170f4a03fc1a983c101d2042476182e525ce1dcea7b8f4a899f11347aa84491ea2001c0068447066e1e9407f851d00ca21dc43a9355126e241446384f50aa6377c3b887730dbe1b947a484cf1eb618eca148f4729aa65eea9b8f4a899f03fc3d28553066e1a3c4168f591e9e133c1a98ec32a52292c1708f469bbf193c22684491d063a143a68ddeb2f324bc07e923b03823d64b2087a12c894b562688f51098a135c7a996890dca112496a808906821b944dd852b07524e947a284d11ea2112403184d709b23d5c7ac849f01fa4b5c49992db27da087c10c901732ef3d6ccbac63f1e8565ce37284490a561292cb8c3ff082e492acb7c52101f20b943d294072685553e80e86a68de71bccaa7596d81d251aca0885330f7165ae5888cc507ca364acb4cdc732cf36d43028d9a8bb3348420e8d5c8ba317642e887deb2cb315c630841d18f117762ee85e324d557f6afe8f0303424102afec1b32bf9658ec0b8ddcb2c3605ccafd8070c0a4bae68f841d1ab5412e6d28dbf0c0a37727b1c0f525d53d7e7af830f06163d8a7afcf5f061a412acaecda3170604fc66a595b98d231b43028c76b2b3607ca4a5957902217bacaac16100b9405eca9901709fa3d5aca9c4ff09ee3d52ca8c33514954bc607c92f11935653e0cd8176b29b14fcc538709006212cab5cc5cb12965ae2ca5c5f91b45652610d85bd02ed590628e9640b28f046495b4ff381123fcaca2c6772821650e02d8496b28313dc64d8729327f24c448f84e0b27b0ea44dd593b80b2059264dc4f719354d2607c855326924cb2c9cc52d24e964de43895f922f3004424e4a3f947e45e2c9ac2530d592d7e12986a8958f2b1c5cd813d16bd64cec208ad2b26319343288b48b0832fdc1238b44abf704c40f655f7978e566c5fc4fd19fa257ecafb4de38caa195c6f155d384ae5f7a54fc09301221d12528c821103e2942549ca930bf6181454f4a93951e17fc54954e3903e538aabcc0d7019a098aab2c5470d3d3fb62bc85fb0b413e067c08feca6f718949bd539f891e6232735c4891cd52a1e3129492944b2a1c5128c66a153036c06b8093011e4e7a7f9c33b256d3fc604980912ba53f8ec3782eb3082232a7c3d5651fc507d67c390a903ea3fc27c8c5232af13e26242988c9d9b07d47c44ecb9f223fca764cecb32623b241858eccb2630c341878f0a9e3f024404784332d293c4678887291e3d3c2696b849e9d973b2c78483111e410e5e018802f072d58162479605290d64be40f874d0cae2602ba2c8072e8964b6017858f2e131924b848642ae672e045c296b116f92eaeb9995a297432e843268baab25719443268b9889cb13943368642b253024404993e0ad6b1254b5a53c18cfa4f02c93d5372c421d02c92c6511301648e23595a2b243186433586a6a6674ccca69583bb07636c2c8fc11902e90af613582d705794a4694886ceb23b2164039591b8d6654b2c8cc0f92655645e12986750d515e963a597a4b22b15ccc875913831600b416859118ade643e12d86aeb21b184c2f7590b8fee207420e8fe6b2131b043a0579f8ff65e7ac83c6c1320b1e1c3a0590386a6103421d5901851a57aac7fc439031963f6c008032b1f70f2c1e7823b306a56a40c658f98c9263deb1a8642b1eb5274b5040b380a202cac79c48f0b515efebdf8032b12b1504c4a58f18a8214e4a1f58ef98e2372c1758d5eb1d7017cc7558ed98f231c4b588c74b1d701840328eecb1d3088410c8edeb1cf147429091c0b1cb61d417098b6b1c71604c70c811030a17c249dc5790fea20cc32d85f91275637e31485b0815f012405758ddaace184402c85a8b1b710741bf83f8b0af1b04c2b58d98f665942c6bc12502521912947c763251d63562b3850eb1a71de4a1f589b81220d44c4d58d183ee07c47b958cf867e0afac08c7d5302163366e88d5f083a348ac65c27307820d4c164567f8a5659fac64c0ed00ed631e10e80fd10ed42ce3ca87990a8220fa7fdc351060d3fe635381110d513fde3f2865513013de67bc81f503e23e3a7bccf7903ee42ca7f9cff31ea53f967f28f489fdb3d647f681f31ff53fa67f481f31fed3fce7fc81f31fd53f967f281f31fe563167a88f491ea614ac135844926a1630e0748029059161d601d9874b18300ec9964ef3833a06b40d88ef2b17f62fc0d7819b20e962fe773819f1e5562f614082feb1771bdc16558b98502492ac5bd33306c54a6e19a929aa04f0874813587585c201cac2ec44d0a46127abf8c6250b555dbe0978192ae7f0dfc1fd5709847207b2b83c23d032157ee0d382411fa2))) (q (ReplayFast.packedGroup 6 0x3ac067934331824cb416e8f47006a3d241398fa8b33701bc08781d5032a044c7ab80eb332e12d47a992d11236218c9a198c1265a0b747a380351e92666636d891cb32f044c7ab80eb1ea24cac42c89072c59665610e833512c54f1e1e08f4f06aa0efc1e388ff02fa060403481950752024c29d80e901d64f1c7ac81bf1e8a664ccc88f4ab3270874044833b01964a7448081ef275e10947a183ef03d966461aa827b33131cecaee597581120cec96d53c781d614ec049806f06aa06542fb81d5021e3d3419a82e52eba218446f83690f421bdcb2887992a521c9445f48ff830201a40ca83a90a3222cc76188ff331265d47a985230a564f1c7aa8f5d1e92024c1aa80e8b2eb0614cba9831897a3d5a47fc8b31d8602ec0648185032a0ea447f8f570a3a146c2908f531eaa3d7425a93d11ea21b7c384932b1e92216416e92a7057d23fe4598ec30a3206140c0806909763d4cc1885290a4614ac7ad8f551eba1a8447f80930d0e3d24405863b077e0d543ef80e92b721cdc380856b216522ce0e088b2a56312f47a948ff80de031c06485190a8606140c08195075260c47a799911e8a07543508687105610ac47f885d25de4ac2cc8c06929da4f1a9b4c33306723d349b48f4ab2e714d441c86a10d0d60c60c2818100d2146429185290a563d547ad8f5d012620e480e86870d426622459c1bd30623d5c4598f4f097e3d4c295923b06ae3d72c18c18500d2147428d85211ea63d547ae809308ba4f44cb9880f0e1201f4c185989830a662403f81d4b31353b4cbac51d0a3614847a98f551eba1bd49e848b3916604340ea48b3916607529e3c0bb01921464291852b1eaa3d7404980e906a20d2c7a58f4d04de0b6c9e382b89167060403483a90a3212fc7a985230a5214ac7aa8f5b1eba024c074835506a20d2c7a48f4b1e9a0b644599974b2e7024c28f85211eb63d7403f901cb2a70b94b108f4cb2a306fc98e54dd88b65372baec06b30ea01cc7a3803504e600f4019845b1ea157860ca81b3263a3d623b5c0fd089a019428d808b00ce1dac7a698c32bc2248449992db043a087c10d82191e9e3d6c7a08f4302565d74b2099139eb2070498e575d811e146c3d087a51eba4074a6b93ed8e4a138a3b5c0fd089a146c033810b09a253e4bae8f5b32261dac10e821b04323d3c7a08f430382023c7ac901d27da3d7449992d713ca127c2d986e529a20f047a4476b89a23d4408580fd089a019428d808b0ed6127c96b893325b6326c19792968ed71344a7c810b330e03f422680650a36022c9f68931125e247c4b184e1065e1dac98d8f5cb2275d747ad84d129f23d4408580fd0a3613649528f5900364fb449992d713ca28142d98f41320708f40c6575d89a253e407e851b0d26153c49992d733122792af0c51b01fa019404598c32bc23d6c10f869312c624bcbae55e18a36113496b849f13ca16cc97780672bc2087410d82191e9e3d047a1808f29a20ea41e08f490dca0b649b68f5d1e9620e480e840724ed5786c6180650116146c07e8963125e136407e851b1eb257849f658c3865e0cc419983371e963d247ae827b31755d7628e854f2bc31344a7c542980ca3d3407f82e1007601dc42c8911254e50a47a4833304d654bc15c8f5d0752150429d8f5b1eaa546c4f28229044a16cc7a094d11e8550a67a680ff05c200ec03b8863126e218446f885912221464a1486df2b8e3d742a0853b1eb63d5404589e50b6617142dc8f411eb206fcc89941507823d0c7a7822332a1571e7a682e101fe0cdc3d2953706ca0c2c7a554298a3203fc9688f550a763d743d284cf899e154a97dc1931e8148ee29494291eb5488e4f98f4909b213447ac8f510666069416c83b309ae3d5c5028917123248dc9458175001e0ae24f9c35b03923d74084806709320d5437b953705960b3ca9484d91e960074014838f1e8e0cb47ac92a525f60c2c7a082df0b7a2eec2f6901d29090726cc5875d24463d0491d8f4d32e60654ae38f4903920cdc295810900ce13447a893eb1226245c96b92b9246e24cc4f983a9076253dc7a78f4b04620d4c93d98c305923d1c196826905be0c2c5dd930d2eba0fbc22249f380ce05d40bb94df042e089c114808f1e9e3d6c1a989f301d23d5c29c995314a5571e19b852b32fe1b941d982bf116a22e491b891b2bc205d291dd98b0a5613447a893eb122e246496b9237251624cc91d81952b8e3d241a086e507660b040078174ab8f13447a895c707520ec4b328f4f0e3208c4c81973aab8f0424ae381771e86085c05b8229011e4d947ad85390a664e1c7aa8f570f42326a91dc4d1021248ec9528f47003a66441a3934d0595664624c8f4905aa6312cc7c2312c4965ce08492a5021213447a8998b0a56019c00f804d1e8e65cc7a484d91eb2135c9f58f5712264b5c3d280ff257224cc2a8855309ea405c3478f5b046614e4bb889e9331b1c94a6a8f4ab2e70b4ccb986e512324a2caed5223a9a63d7408481bd045e488c7a692fb003266340739624b31b019c9b292bb1e924b547a552239eba14accc58109037a13447a88449093a4b5c499822f0f4a03fc911598b8b6666347a0822f331566362de9986b31704240de9403031966262dc998789b23d62cc2c0f900ed247613995e6899f14ac4cf92d10946133c7aa865d123a3d6aa75c33d05de) (q (ReplayFast.packedGroup 6 0x1cc94a8172b0933b0c13999ff04f63d2c13e841b34023d141168f4308166122d00c27b1e963b0c13999ff1e8e00ec07a807310c2237ccf0d65333c167fe7a382e133c367847a659fd82ee221c48d99eaac4f038ccfe81812c4d67f606880e3254a0074c5d59fb845e06c47a259f98b72283c33399f792aa245acfacf5929e606bc1178f44b3e706b47a2822f33e306847a059ef9e8208bc0d68f44b3db14ac29084bb1ea54b969728f4cb3d7171425144d5a88e3d2a011c75d0752034407182c929ee0b3c1398f4b1e8e022419e99eb09aa008c76159eb87623d3acf3cec32d766762cf0c0d101c64c6ac9cc217068614acc9c85c51eb608e47a194df010e4adac9cd5f9258202240068f4b094a1b7ca9b56bb9d8603d407182732ba254a47a986df0dee3d742958f391ea2016c36d95e6a68f4cf47a15275863a0dca426c24102d23d3c0e583b115f5173e08d8087042e0ec495b44d5846208fc7a299391eb5008e1a98029003a072495280231ea6130c25796ba804700740e48f45254a09ec7a58f5d067a0224162827306a600b436f852b0046128c26a8f4133c21bec26b926b1eae173c07e8f5b043e4d1a26ac19503923d140b4821b2bf203f426a8f56804700b42d999e11e82008c2e2823f1eb505be13d8f4b011209cc7a38f4133ce0d4c2e28f5b047e09a436f806f33d23d742958023109a3d540b78f5729da044c7a28f4d05c249d2426c2c504fa0d4c11f863b2e8a110a011cf471e8216f47ac85c51eb609a4014802301d214cc29c8f571eaa66cc0b7c44d00ca00ec968884d122605bc42359e98dee09ec7a582731e8e16cc0188029004667947a985c50b7a3d6c7ac8541203a20e411f93632a4665cc08a59e784f63d2c1398f470b6600c40148023067a3d74cf1901d1eb617147a9870933cb14fc25959e3867a3d741988f4d0dee4d8acf0c23b0325677e49b8886b3bb534c2688f51078e0efcb1087df03923d141e08f4f337a0ea407e99dd03923d1407e83c7077e58843ef812f07823d3c1d4810b068e54dc1658f4b003a1314cdb92a51ea606540c080653325677636f86fd0dee3d4c7ae80650a3a11241a1849f122e4b5c48092db0856021c4168f430c7a3d6acedd53333b30b8c7a359d7821e4e32ceacf4d06aa1e6439294d51e965944ce9cf55089a138ac62c51b089613829c3c1c91e8a03f424c84d909a23d647a898c533a259043d087a5270e3d32ce8c047089203f428e8065126624dc96b8a0527d6127c7a085b30b721b7c7ad9537047a3d2c044826d067a005443b8117337a064ace7c4d11ea211241d483532476042c0e48f453346067410d80670ed63d5424f8917246e05dc0b885c529be4e1c1b78f5b047214e41b6598b889a127ab26c76b1ea9488e1d88f4093e7130c7a941c9821213147a981c91eba27cc9bc8f4c93e727cc28e94d293e713447a889f31e92630ccc593eb244624647a0928b2c9967362688f50ac9b4e940de83a92a0259347a344bb89763d5ace5c5bd034a05dace4c4c31eb1671e07380e3105620b47ad86870d121a943508f451eb2067c12759c5869a3d2c04483471e9a0d547ae8061065e03fc29087a510ee21bc482888b0ee21dd4394882d1eaa3d6c31f8f4329be670e1fa81dcb383089c03083b92bea4b6c97492ef001e0b02afac009001657d2cdfd9bf01fe022419793478b661b7c2588f5300ca4d1ab65c7a52d9566fe7ae852b09623d4acdec21b043a66ee7a099b987823d3ac19c3c1032650ce0969832a65f09b419c82d70575377e0858ec30076044c7ab80eb01a2032428d851d0a3e14847aa8f531eb63d742f293d11bbe1c241d482e3265e3d229b1c10b1d86043c7a281131eae03ac06994331e924d8ccdb82caa6c703ac0858ec3021e3d14a198f4901a64d8c7a999b905954d8e0878f4502163b0c0cd821b0112017c0898f5701d60354068912d0b8a63042d98f5b10b2218c42e8963126e65d419e8f4f1eba4f7441c87a126c61a1acdcc0eb02163b0c0898f57021e3d14a198f4904fa09fc018819b0436017c06a84b30ba216cc2ee8f5931823d6c34b885910ba21f44a7997502ee199c7a783a910565f92cdbc51b0a3a147c7aa8f531eb617749e8543384360ce49cd53a7832a066c0c58f40a61b0cc418593a726194bee2d985c525f550a61148225043e3d047a18f45286650a476159b586a600b409899b50fbe5b4c40682d0b36b00b41a98701059566ce26c8ec2b363244443e99af07520f047a081a102ed66be908920b1ea666b636f84a2b35717947ad52218a3e4882cd4d39b1e91669e3928306b347024c7aa84d71eae6666262876b1ea5665636f87b30f394e06033810b01d110a641583a907de10cc2148f4e898f3d6c26385b91eb206fc7a2821f254e23fc1d4819500be03ac9c08f4f07823d2416e934310be2294cca896300160ae2ccac21f01d6035406880cf26d2668c7ab5381843e23f447f817d0752065402f80eb01a2092ccca89631e9a0cfc1a181131e923d747ab93c70d263d541279997114666649c0424b810e02fc0008f43084a092ccd2c3ef334307bc0f644c79eb6061447f891133423d1403781d5032a03ac24e800708924cb47a8885f114a66942638f56b34b087c0ca99a38d26093acd0d4ed04b606fc7ac868f333f16e46d3599985c63d1c02d9998b33b) (ReplayFast.packedGroup 6 0x3d04b6a8f4e8f6b03e407e92e4856f07247a2418389aa3d4c0c182b3898a3b0a0c1c7b500463d2419f82b705663d3cc7299e903051ed626a8f530f6a26f49b9c4b71ea126f6cfa80231e92018c10b803d26565aec42c82b510fa258c04380091e8605c411a8f408f6b13542608f5289ab061c7ab80231e92018c10b80e501c614743da8f41047608d411e822f1e9e3d0c7ad8f45067e021c34980fd25b6032c4b192d7120224bc9b98ec32442153c3d089bd0b723d64b298f5d33da1b7c3ce882b099a3d4401e90171496594415a84d4b3db127c22484cd1ea1594e0c38f5726e63b0c0118f4900c61ed47a0822f1e8a03f428e82351e86021c10b823b1e9e0cfc96d885d25ae67cc372932d000e127a9bac2dd108926f60118f490f6a3d0411d8f4f067e085c11a8f43010e061c7ab822f1e8a03f411e8f5b00c648843d0851d0196255496d92d70d26039407189bd0ccd4dce0c38f570a3a1ed47a082351e86021c10b80231e92018c1178f4501fa08ec7a7833f0196255496d92d7047a3d6c07280e324421e8426c8f590b7254544dec4a32a3a20ac36f879d1eb91ed60c38f570a3a008c7a482170f6a3d644de8f4501fa4dcc2e28f5b047e08e47a78f4329be0cfc1dc8087256e066ccd95373830e3d5c4de8f450a3a03f48968ec30f6a661a4dec1871eae14740118f49039208b411982311d863d0c7ad8f4f01f217144de47b5830e3d5c28e80231e9216f43da8f45039208b41188ec31e863d3c07c89bc8f6b061c7ab821701fa1a5c0cf9373033e008c7a499490f6a594a0c3c18709ae3b0a0c3c1871e9e08fc7ad98e504763d0411b94df04623d1407a84c9097a3d447a9803d2cb6583a0c3c0231e92085c19f81871e8208d411e822f1e863d6c7a2808701ea4dd4cf788a133d967be0118f4900c6085c4b18529256167b6127869109a63d629bad9ef030f67cc0118f4907720cfc10b9375030e3d1407a939aa6eb008c7a4888525160b740118f490772085c07193752c7e4db407b8f471e963d34c9cc31d26456396118823b1e8a066c7a056bbb3ea008c7a48063042e4abc0438f43046a08dc4c18f4eaca70ee47a75627860e58361f781dca68f03ec07b92e59e8a072476147b5842e08ec11b823f1e82537cb068f5a834703dcc3a4187845e08b47a092a91e85060e118823b046e3d149a38f4081bb03dc19a98e5084a0c241858f4b07de4862011d627004608bc7a280dd1d86060c0c09a0915a50376011822f1e8a06b406e8023045e3d1407a805f047a3d6c11a8f4304763d3cb13821701a2038c039885910c2217497988df030e0b24a7b826904e63d2c7a3965332ea0bb47a6852d0a3e0c241b98f5d0f6a3d5a0c3c0232c4e060456940dd8046038c06e80d7007600f47a38f5104e60b2c164880f077e061ca6e4023ac4e3d049728f5d2d76008c0d156bb9e8207247a29a0503060ea4cfe8f408b9f1bf416541a39e82589c10b8ec333e6173c07a96bb1eb264e40d199e9a46e217c9a159e7aba23d1a972d2e533fd67860d08ec2b09306747a252e59e82034400e92e53402060a972cf411d864b947618f410482066cb5d8f59039a6122972c1a10b9f3d141188f4f04663d6c1168f4301c6678416582c933fe1b7c1d48f5d255214b41a188850b9e255c07b92e4b3c33d141188f4f045a3d0cb13827d04f63d2c20583f517c55aee761962701ea066cb5d8f5d33fe09cc13d8f471e9600ec039885910c221f446f99e733c23d3acf3c217046e67a4a6f8172ad773b0c0cd99ed33ce00ecb5d8f46b3cf066cb13802301ea085ccf38073001254d2cf3d9f300be589c10b80f500464d7c9578f43068608dc7a759399d8616ccb1380e31eb267d42dd85bd1eb63d4c11c8233329a3d0c7a28f5d01ea5744011935f00763d1a0c1d62701a2038c16494f7003a09f426292a51ea6060c0e4939483073d2c11d8235047a060c0e08f4f1e86102c7ad8f5907ea16e45f45627842e034407199391e8208ec11e822f1e9e3d6c7a29a0333ce682c16782c9003a4a940e08f592c4e1a447ae852d105a134437e8f5133f23d4ad05da0333ce64e47a080d103024a940268f4705be67747a65a03b2723d041178f4534063b0cd04c1b1330d680ecf79939b40664e476181a133cd681e443891b0945680e06880e305920074d018195254a67cc7615a03b3ce131407182cf0dee3d4ccf394f71e96022410b8f5d0a560cf40e48f4509b2135c7ac8f570b7a03f4c9b5939b4061b7c0e48f450dee1bf47ae8f53327268160cf9986b27313447a883a903923d14a69852b089203f4c9c849f1e9e245c11b823f246e537c4f08f5ab407034407182cb059e0074d00c3a9254a0654cfec1c91e8a136426884c509ae3d647a88f531eae652491c8a04b3cf038c76199e72a526762cf3cec300be085c06880e30dbe1bdc37e86fb1eba3d4c29599e71e8208ec11a823d045e3d3c7a18f5b1e8a0d0c416808701ea3ce443788751ea24ae44ab87750f4267f416494f704d23d2c176830906be0dcc7a659fd81ba035c16282e3077e061ca6e8f46b3cf1bdc7ae86fd1ea614acd0099fd1eb608cccf35a019d86038c164827333b1679ecf38f44b3fb3d4c2e286df042e0ea4cfe59ff81c662eac24cec3042e09cc7a3803b33fe61247a78231047608dc11f8f451e82537c7ad80f50b76))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2a330c06d0d1e1ed41148225043e08ac7a08f431e8a3d3c047812b03664cac431893725ea117429b950f1e9a5ed42d984b10a6e00f4347851f0f6a4cac9a488590f421e944a78f5d279e20ac33057b5804612cc0c686f5032a65bc7ae45d180be01b434785f70a3e1ed401192db12c62174497932b25ea0654a79809308ba14dcbda85b3096617440c886ef00361644c2149319ea217dc3da85431ea6136c03285b903924fac7a292d7043e4b6a2e8c05f0d1e1ed401192db2f6a21742dd932b1e8206540c6427d926217747ad827d04fe17447ae827b1e960cf404485210f6a12dc2628f511d86017c2c4926b0bd23d04a79822924fe4caa92fc5210a863d5480b92f50e52112cc9f4931806212cc9e899e50a3214f47aa8f5d1eb624c47a4827b1e961ca426084c5096e3d647618f5129f21a3c225993f24bd24c629e8f5b0a3224c2aeac21f244124c626084c5096e3d647618f5129f21a3c225803d24be575449882d7123e3d1c27082752dab1ca47a556bb871e5a04ba6565b8a4214ac2938f571ea63d5404989b0aca73d140758f4d0336086c1d4802305ca4b2448184292ca667a40b856538336086c08b800329be668498b562586aa008c1e093b52fca3d6c41588370a3e087c34986670b6660cc13f870105a15826113885d00c21ed4cba8f4b10b200244b1833f1e921bdca9b55f9844e01843da819b2a2a546442c885d122221f4ca781710b660024008942b1eba65347a9851d133e65d436f997aaa331ed49965515844e01843da8001000e000c01d81711e8e221c95f953312361b7c4cf8f530e123d74a15c52106864b6a946c06304de02243da82dd075e4a349b68f4325de5464cba8f5b044e3d0409595e126854c1e7a58f4f10b24a9c16e93fea5f314ac372849e9e130d14c9c420f85b6083a48bc6df0dca54dc7a446ed8d26087c7a9851d0dda1b7c3728f4909b254cc7ac8f4733f267443b192268ddb1a4c10f8f530892147424f891712aa13647ac85b90cc50dce7a88f530892147403280930f6a008c29c83731eba1bb47a292f900ce042c9c0936525760d247a48f4b1e9e1b9410e8f0932e94be6049853906e63d743768f451ea63d440118ec325f21b7c3728f492a660d1c9b28f4700ba54dcb3282cb1e9600b49b1863b2bae3d0297cc51d0f6a06b479c46ed9ea614743da80230392043c76193651e921b941a0937486e714e47a98f510a86008c1a593811d86136c3d986ed1e8a043cceb936506e63d049b88f488ddb1ecc011853906964e04761851d0f6a4be436f8f39032a066c7a080690bae4c74b83801b005e04bc3769842a5f300f4224851d00ca1ed4b2893dd1e963d3c044821d0676292c96d886f10ba4cac0ca819b1e82676c98e8f49022e582297ac7b50a863d5480b851b0a9d31261a592f893e765d47a549bd81ea06bc996494d8a5625341158229043e3d3c7a08f45069226f436f89f2937b0d2429589bd13e7043c3da80232c4a0dd40df87a11eb216e43478c49094526f63728f49078259924a6c7b50a56019419e808912c621644a689bd0dca3d24a998f470076676c03b49bd81120cf4295894d00ca1ed443a928b10ee246c4b188590046212c4cf99eb0946001c7a085b3265a676c0ca8f49327a06424a6c0650f6a21dc48d896310b2008c36f884b133e67ac25180071e8216cc9968195031a0644016801b072204bc17194d91e8e0c941534915937e3d2a461d53705963d2c13484d5867a61521b9c7b500461b7c26a8ec3122a3d241a395332a6e56c416583731e8e3d2c2a0853904d20c2401d8f5d1eaa0cf439482ef118621741718076922b135476186df0a3a1ed403280230dca3d742a0834b0f324f743928f4f122a4aec0748f4b011e09bc97a8f42922b0cfc0348f41044e4e6a26ac02303923d14cd1876b1eaa14e49b293811e920d2c3728f5c846b034c39d98230c7620d414095dc830f57e424e41838b7a64da011c1871eae1ed426a8f5300463d240c1851f1eb608f411f823904663d047a78f431e8a0ee411a8ec303364cf4307d23710be4b92306d32b1ea108d626a8f533392008c7a481871eae060c28f8f5b047e3d3c11e8f41077208cc7a2823929be1ed410bc697033e59b20c1c1871eae1ed40118f49042e3a140c189bd1e8a2454761823528563d3c11d8237047e3d04a6f8f5b0d2606744f98f590b764c1c43881730682221c49b894d12b2489c2a7860f0c1a54543a98ff70fd65f524f9c9151d8613544f9542b830e3d5c3da8183122a3b0c11a89bd1e8a13547a980231e92018c10b833f01962294a158f41047a3d6c349824f098667ec7ac542b80463d2403181871eae1ed411a8217067e4b6c97784d51ea60ee4160800f09864adc9efc19f1eb108d60c38f570f6a13547a980231e92021c05f8f43046a08dc11c8f411e9e3d6cce085bb339124564de8f45030e3d5c3da80231e922454043800100123d0c11a82371e823d3c0cd965b28554f6e9a1885910fa4f6a48ac9bd1e8a061c7ab87b509aa3d4c0118f492ca63d7437a84b71ea2245419f833906663d3c7a58f4d047e6394c6c8f5b2656405c34993de922b061c7ab87b50306008c7a482171229594e0c38f570f6a13547a980231e92018c10b99f306824b6c42e92e5a6564dca4dec1871eae1ed40118f49042e072411782311d86) (q (ReplayFast.packedGroup 6 0x2e628c80bf1e9204ac7a180150172089410c8f5b1e8a150429e81c91eba3d4c76186e526e902e628c80d501863d3c05f8f4900c604ac7a18087002a032c43a92db10ee223c945895725ae249405c8f5d0e0614dc7a986e50eda004caec997f1e9a0ffc39292970ee10ffe01683ff060d1db628c849e8e0704ac7a18087002a146405f8f4900c6032c4478877124a02e47ae92db25ae045c0168f550eda0c1c1f796870e051db67aa8519010e00540318877124a1c9417847039eb614f47a986e533150bc628c84e3089a112c9b98f528173146408b802d0a7e150429d8f531eb63d54b43844d0171030e05f8f4900c604ac7a18087002a045c0168223018604d43b6888f0e06146429f85410a7621dc7a98f5b1eaa2494b43844d07ea0bc42714703818604bc09686f3004e008401180e90eda223c061813502563d0c11180bf1e9204bc0968117005e00b42b988351eaa1c0c45a4835805e030c43988351ea604d40958f43010e005411180bf1e92018c096812f004e008401180e90ae621dc492876d111e045c016844d27da22d6aee99c31e9521ce095812f0c891c0e03187250e765fcc7a545738ae63d6c2948f53297a67922b9c023106a3d4c28e8f570ae6148c7aa45738e0615ac2b997712b721dec3ef85e70d0d20d62f299e48edb030c09a812b1e86088c05f8f4900c6021c097812d002a032c3348f5b0eda147428d8f531eaa179438293d08edb04b409780c302563d0c1118087002a02fc7a48063026a032c01380210046146407486691eb6237445a802d1eae4dfc0868f4d1d860b6c1b487a130623d4c2918f550e061b7c45799891e951c0e3cc879d0e6e20d43ef46698a3e14a412fd8311ea504d60108027004603ac3da80e90a6a3d5a061c12b1e86088c05f8f49002a045c0108027005a008c7ae80c301d61ed40748f570a6214cc2978f531eb63d54372882d026a16e47ac825f130a248c97e89bf05e31c94aee8f4a84bf1ed47ab85331eb602ec447895503b619940f786890492097c7a24135aa3e67dc33440c39eba04ac7a18223017e3d240318087002a04d415b887501964b6c945895525ae030c2d982f11ea61b94252801310e50bc62d985e50cd23d6a061c12b1e86021c00a8223017e3d2403182b710ee249443a895725160bc47ad80c30dca3d4c9e884bd1eaa12dc7ab962d1ea1030e41680bf1e92005401692fd0e4a57747a595bd0752030a178c0bf1e92018c0958f43010e005411182b725b64b5c43a928b005e50347a986e5075e0b069f182c0856f04b4095852d0a56149c7ad8f531eaa48f49e841359eba02fc7a480630256008401380230dbe04d44068807101e064406182b70a3214b42908f5b1eae483c34342b78e4a1b7c7ae8f430446021c00a88750196255c4528777105a3d6cc78819504460084013802301d21a1c344825b049e3d12061c12b1e8602fc7a4812d002a00b4aee8f4b075e030a09acf5d02563d0c11180bf1e92018c043812f025a005408b802d0fbe1b04aee8f4b04de0fd415b82f10e523d54381813501951c0e0178021004e008c28c852109e64d6c7ab42b7822e231409ac88f03b9030e111841b00c6021c17483f52b7a102c68a88b525de240496d876d288d02fe0958f43010e04bc0968015056e0ea41e3817d07821f7c7a782230e063d4c032813501861b047ae80bf2d3214ac7a583f5249221d448193aea4935a647a5801b0042009c01180eb0f6a03a49528f570a5e3b0c7aa99530e522faa449cf570a5e14cc325470382560adc096812f078e1f7c0c4802f0e064f44259853d0c951c2e381870b0fbd0ade01682c88173138c1f799a6802b0cbc05c8f5d005a005415b86f705a10ade05c8f5d002a0e4415b859101850ade00a832f026b00b416540b9802a0cbc01682c9067a3d2c19b8f4d06863d3c09a8f53002a032406280b9065e045c01683a907823d0416586df056e3b0c26b99cf1ead0ade0d08f3902e23d4491b963b10be63047a34135856e005409a8f5524923d741a188931e9d4926017802d29ce1c2439b83912491224e1978015005a0e5409a8f55056e0cf47a5873d002a0e441e185910fbd04d615b801509ba224c1c896d31e9e0f0409a8f5d066e3d34b10873e826b00bc38499e50b1a66d409a56d387220adc00a802f06860cec7ae8f4b0e121ce4924d6d333c9224e00a832f005a0e5637e82d0856f0054197802d0592005415b8f5d067a3d2cb4c83431e9e101c01780270042006c1ca83c1111b164409a470182f248e44f240bf872204ac1e080be856f0054197802d3175030e3809880817f103c924840a802b3d2419f83391e9e3d2c1ff8f4906663d340118027065e00549c08ec3067e3d3c010950f1e8a4da47ab83391e960d047ae80c9017200bc01683070e7210ec95583912da620e4bea87871eb604bccf28f4131563d4a00acf49067e3d3c1978023002a110419c8f4b067e0ffc7a7401586823d7429d8f550a7e3d4c22685411eb600849b48f5706723d2c1998f4d067e3d3c06480c5018602fc1978117005a20ac3c68301060e0c741f784071e8e3d0c1359687111a224c00a8959007619947618693056d4da61a08f5d004614d49b457d5906e1ce43ef46638d1e147c4ac84b71ea2198433157b59d861a3c28f87b5096e3d44995866110b2253c3315349aca2) (ReplayFast.packedGroup 6 0x45c06185190a7a14dc2988f5b1eaa3d5c114808b0f6a4ba42dd817589823d62061c0b902ea48dc42f84c51d86130c7a480c31e9a102c178d34725c9030e016802301860d1cb2d82f0898713147618175246e217c442928b002a0ffc2618f4d0176030a261c0b9098212dca79860c878b0f1403b43ff85b6083c1e2c005057105d605c8f4109863d3c1e280b7018e08a410d822101863d6c7a28f431e9a072409881331d860ffc7a482db02ea15ccc18417581723d0408b85b30baa53cc0ba457381863d3400a802f004612cc36f8705057e3d7445c87a5126e24142a987750d124b9a1ffc35307fd0f1605c8f41022e05c41e299e0898702e47a08117044e05c41e28ec308171304a7943c58392130c9ef8f44818702e47a08061002a045c017840b068e0d241a28f491e9e3d2c113808901860f1496d44df910656f2205c0b91e82005408b8021004e008c074938101d6043c7618f450336086c0b892b702c748dc000816287ff02e47a0802d045208847ad8f430c7a04c438582ca85e33d7438482ca856f02e491140c3a57e4bbc0bc93c92b7902fe4488903283902e605c80c31eba0d2c7a683551e920b641ab8f4f06a23d2c9ff80b901863d740958f4306ae3d3c1a88f4b07ea02fc08b81db83b622c2061c0b901863d341a48345068e3d3c7a58f4905e222c415b86df075e56f215bc2f1116202e40618f4d068e3d241a48f4f068a3d2c15b8f53075e26ea15bc0b901863d341a38f4900c602fc0958f43010e005417882b710de0f163da983085e304ac7a180b901863d341a48f4f068a3d2c1fa80bf022e076e44581dc818704ac7a180b901863d241a98f4f069a3d2c1fa81db1d8604b4172840b17c5076e0958f430172030c7a483531e9e0d347a583f5025a102c9a380d3010e006c01681c91e8a2f8c26292a51ea605f4032852b059a50f41ee87191ac9030e06182db32fe097c76140c3a68e030c7ad852d03b63b0ccbe825f898a3d4a0edc0bf00c604ac7a18087002a4b6c96b88752516008c0ed8f530dca57649598013000a0ea425292af0b6606540c841db817e04ac7a18087002a292c01e93728187030c290852b04bd030e0319347017e02e40958f43010e04bc0968015005e21d446f928b01863d3c0ed8ec303923d144e287a529a5076e05f812b1e86021c00a80b901ce00bc0ed8f530dca58aa0edc5e509661b7c43640c381ce0d3c7a5826f2bb2030c7a940bf8172039c069812b1e8604bc0968015005e008401380b7044a08641118f5b1e8a3d3c80e81c92a1e0d4c7ae8ec31e9a3d2416d80c32cfe3d4a05cc12b1e8604bc096802f01720ffc7a980bf044a3d6c061c5e50df212ca05fc0270042008c05c80e909be3d14a7681db1eba675c7a6852105e203ac0618f4f017e3d240958f43010e0f14a0b44df87fe3d4c0ed8f5d09be1484c1844df82563d0c10c83c503b63d7417880270042008c05c80e901d602fc7a48063010e005408b802d019621d4447895709be57fc3bb8f4b0e4a589a1e2c3ff1ea60f147aa812b1e86021c09680150dbe4f442ed923d096e12f42628f591eb63d447ab85d11d85137e0958f430432021c00a80270042008c05c80e901d602fc7a4806310ee24dc1ff8f53078a3d540ed8f5d025a20ac26f86df0ec64f4491e84bd1eb6489c7ab44df817e3d24031812b1e86021c00a80270042008c05c80e901d6032c44782f101863d3c08b92b30752583422243ff83b63d7417880270042008c05c80e901d602fc7a4812b1e860054372852b07fe3d1410c937c87ff03ac1fbc1c92cfe3b0a1e2c4dd025604bc32441db85e2009c0108023017203a40618f4f017e3d24095812f025a00bc1e284df0e4e3d541ff81db0ae61f7c39c84431e960ea40c4936d1162247c1fb41db8046030c0ed8f4e87ff008c096812f01863d3c26f87271eaa1b7c38283ff1ea51c9e39b81db0fbd137e1e282f1004e008401180b901d203ac0618f4f017e3d24097812d02560054017984d0f361b7c38287a11ea60ffc7aa864509e613d42b593b51eae0ea428e855127760afa1ffc2f1004e008401180b901d203ac05f8f4902563d0c00a852326fa08647a281c9108a3b0a1e2c0c31e9e04ac09783c487ef1c9436084e333ca11347a942f1817e3d241788f53098a20d2178c027004602e405f8f4905e23d74cbf8f4d270220d2178c12b025a04bc05c80bf1e921bcc0618f4f05e20f1641c864485e31e743d982d91e99076e41b83c5088502e605f8f4900c604ac7a18087002a045c7418e850a320ffc05c8f4b05e221cc7a988931eba150429d8f5b1eaa089422680cb25b621dc44792d7124a5a1c0ed876d13ca138c26f83f70dc61b9c39348939e964b5441a487385e202fc7a483ff01723d2c28c806302563d0c04380150a7a14dc29f8f5b1eaa3d741128877124a2704cc0883585ba3b0a178c0bf1e920ffc05c8f4b0a32018c0958f43010e005441a8f530a7a14dc29f8f5b1eaa3d74112872910ee24941784835817e3d241ff80b91e9609bc28c806302563d0c0438015022e3a0c74288351eba150429d8f5b1eaa089422680cb25b621dc971888f25ae249437186e72d0e076c4f284e309be0fdc393c5bf0e4e4daa41ac26f0a3204ac7a180152bb21b9445c95ff123608943b68f5b089a1c0e29c8f5487ff04ac09787b51125))) (q (ReplayFast.packedGroup 6 0x3d640998f4900c2005408b83b903b207ac7ae81db25b621bc95b885d25de0b0424d807105630f14cd9407182663d2405c8f4100c2045c158884700e266ca160c0b91e82005403092db25de4b5c0998f4901860b047a941eb82663d240618f5301723d0403080150dca07ac96d92d725de0b020ecc1311eb602fc7a181d90d463d3406981331e9202e47a08061002a045c00d92db256e4bbc0ca87271eba0d447a5936d05b64a94761472781863d4c00a86e532fe0afa351c1331e92030c7a980b91e82018400a834b068a3d747a586e501124a14ade413382623d6c099834d1e960d547ae8089002a0d1c7a6934701723d0403083531e9e089c43b892509bf02fc7a180c31ea618fc4df8f54894b065435194f2860f06849a14133817e3d0c099802f00360084013802d05920b2c3789842856f150441c952283d704c47ad80bf1e860766045860c826b0084013802301d61ed407485331ead04c601681351e9207641a9813107520b22098c1351e9207641a980b91e8208a40618f530b8a02fc7a181330262005408b802d13c2221c48d81eb25d20224045800d1e963d5425284070dbe5a64168873d07861f7a0f5c02d03d5076609a8f49005a3d3c15b81d9268e3d341a381eb8e4e078636f82ca83b33d3c0618f53022e02e47a082b713c2221c48d92bf026a3d2411485c5017e3d0c0988061002a00b49749975001a3d2c252834d0dbe076c1688f5d079a5254405882d1559058e36f9182826b058c0ec8f4d01863d4c09a8f5d0dca078405c8f410452171400a81170e4e57d497441e181863d4c05c8f41022e0d141a48f4b1e9e0ee426f89e0826b07647a680b91e8208a40618f530b8a02fc7a18015022e008c1a5813503b621c497481eb032a0ea41dc8f451e9e043c21d81e104b9076e05f8f43005a02240458f4b03b63d520f5c1d91e9a0d2c09a80b91e8208a40618f530b8a005408b870483b302e47a0822901863d4c2e28015022e4d1c0ec8ec303923d141838f5d03d61c160ce887083d700b4044808b1e963d540f5873b1ff50c1e9a380b91e8208a40618f530b8a0054372997f020107ae05f8f4301863d4c05c8f41022e0fbc2038f4f077227849d0944083b34d1c0ec41db8e7607ac18341d981723d0400a822927350406a289377094902fe05f81db1eba04047a480b91e82088400a802700460d2c09a81d927024e6c76141d983b63d7405c8f410442021c0618f5300c2005428c853b0a8221dc7aa8f5b123611342e2849c817f02e47a081011e920ecc7a680bf02023d240618f5301723d040108027004607647a787050a32147491d80e929da3b0c4d18f448e0b3d340ec8f4f268e076c7ae80b91e82088404380c31ea6005408b8021004e008c97485b30b8a16f47ad8f590a82407441c99732a46136408a41d9817e4d1c0ed8f5d02023d2405c8f410442021c0618f5300c20054016870510de1ce40ec891f1e960fbc18387250e76674a382c0c31ea602e47a08021004e008c28c851d01d23d5c08694ed1d86580c7a240bf83b63d740808f4901723d04110811706ae0d447a78f4b07ea02fc0ee41db82023d2405c8f410442030c7a980150dca14ac3ba81db1e9a4d1ccbe876d1d860ee43828f4e83b71dd40618f5302023d2405c8f410442045c1a283491e963d3c1fa83b903b626ea3bac0c31ea604047a486e501723d043ba83b30e4d1dd605c8f4102023d241d9876d81863d4c29580b91e82088400a808700c221dc48d8875251604047a486e505811c9e0618f5301723d0408b8021004e008c07587b501d23d5c299852f1eb626e47aa4101805a040439393472c3e3d32393c1d702021db405c8f410e4e0d341a983471e963d3c7a683b10e711c9e05c81d7020200b4393476d81863d4c05c802d0a563d741aa87278e4e0b42080c1d7017200b4080835305921c9e1c8888c8d471a8c13241018172075c080802d0e4e4d1c3b647278172075c080802d0e4e1db67a6930307220f32393c0b91e821b7c7a786f71eba0adc03080c31ea614ac1108015010e21d448189631142045c97485b30e4e16f47ac85c51eb6255c01687391e9607641f782ff2d320c2439298f10eee030c7a9852b01723d04110808700c20054011882b256a1e9434386a11ead07660618f5301723d040438221022e005497485bd1eb217147ad92b7032a0184437888b287a07647a281ef27451ce60618f5301723d040438221022e005497485bd1eb217147ad92b7032a0184437888b27ea0fd40f7943d27463d12393c221069a67147a58f57338e511a205c5311ead058e05c83b31e81030e06180b91e82058c205470586920d3c7a68f4b268e0b6caff41638dfa058a261c2dd1e910ace05c8f410042009c01182b282c7058cc1842b3a7e6044c7a7936507723d220b1c02f098612cc05c8f410042009c2a187b502c63d6c2ea84c51d8653cc15980c70436089c1108f451e9e3d0ca878f4d096e3d449958863126e1be42a8863f202d1be63d087a527ba3d72307c03d25e2183631f8f54856700bc26184b302c63d6c2ea80b9098a3b0ca7987b50b663d0408b860f02e5058e3da80b91e8208a428f82b3005e130c25985b301723d0400a81170c1a05cc0b188708c1b02e4cf84573880e3d2a261c0c3075202e47a0802d01ce0b44205c3b31e91030e05c8f41002a) (q (ReplayFast.packedGroup 6 0x8d67a380d501a63d3411a87992ca2663211acf4d1e8e03ac06a87a10aa6154434784f51eb613cc11a998c8be700ec07589bd00ee3d14170810f1e99137e1aa85f700d6005401185b30b7a16e47a08f5b031a1504a8581d4888b005401185b30b7a3d041e0819288530b6c1999347002a008c42e92ef26860ffc0ca94f307ef0ea40c5433b85b60ccc9a3805f0dbe4f9c4b1852105831bd47ae42b39ea200f416d86f925e23d540f5c8630bee0b6c199934727a212dc2d98f510cc63d6c2f28f4103b63d3c37c92830442183c7a141db9e82089c4c141d98d761b720b5c03b066e4d1cb3f80771e92216403592f300460cdca6a967f1e9627a47a440798d2267e2038c0711e9a4d1c3d885350046135c25e84d309923b0c7a98f591ea20b940d993430892076442c92f312224a9c03c811103b63d240f58f4b0122626c9c6816b1e82031c4fc41eb822214d400a802326da28cc1d48f4103264e342d980b90939076e011806b0dee27a4a9487991e963d1c39294d480f3135c76180710f6214d40f58f4903b601e20f5c4d309ae07547a280711e9a3b0c17293471eb206cc9a18859254e24440ec84c91ea212f47a984490f6214d42a18015004607ac7a08069031606341d485b326da12747a580c701720ccc17281ad268e1d747418e8505663d4401e9629262e217c43088a511be093c1b183690ca21d54aa642b3866606b49a383a9281e3d1c13a82e500be005402d8fa900663d5422a808b1ea6148cc8e928110ea1b7c18489030f3a10a417f41eb8766268a0edcf4d05ca3d140d680d3268e1bdca94879d0f323d1c3929875117e216490588fd075266f4b2980dd337507669a3835706a20d547a78f4b1e920ebc16c936d254e216426b8ec302f306cc9a1416b80ce01a49b08ec280f3008c1aa86f72b6101c60b586f51ea61bdc7a484d71d861b7c26984c91eb23d4401e8449004606cc16e937100f23d0442c8069122201c405c849e82d7134c0b5806700d23b0c0e894f313b505ae29a87b10be648a4a1b802300e264a43914135802a008c2d985b9031a06fc7ac413380be482c3cb8f4b1e8e022419d803b255d030e1a382c907823d040d080c31ea60b2c36f80230dee3d74b2d8f390f6a04c699c8f5681870d1c2e740bfa5e61d74011835301863d2c39480bf1ea61bf4ae88f4729aa3d34165802904fa26c47ab40c38a4e54dc48886df0dfa662c7a940bf920e26fa05dc907122a11342938911122e127a038c1131891008676180bb018e032403880b9004600841a5937e8173024c7aa8523256101c603599a880433d147618f4d0042066c05d80c70a32008c07480b91e9201c47a780c30752594c05f86890d4259b41278f590006228c42e89bc817f0ea47a28ec30042031c28c80230d0e02fc2d988110b12537c7a1994f10fe2214445890311be07749d783ef1e9662f418482e511b1030e761819b109902fe28c863f1eaa148c7a987090ae21e72038cf451d8602e47a48519004600840748839017e01c431f8f550a463d4c3848571279d01c6011851910721a1c2d98021033602ec00a94df1e8601c41f789ab088a48dc1de83c310be0b94bae40bf8046483a05cc0bb018e03249cd40719072031c28c86870b664c7c4d5402186aa0d5c7a496031e9d00560618f53017e3d0c00a85290a4618347ad4015817e3d0c05c8f41002a045c0108027004604c47ad807102f207647ae81db0a8203a40998f5729da4e4c0868f451e9a3b0c0cd9614826705e40988f5b03b23d740ed813500e202e47a08015022e04cc7a2821b0e0904ce0f5817903b23d740ed81311eb604d403881331e92030c7a980b91e82018400a8021004e0724c4a8ec31e9a4f4c159891912364a2c43183ff02d64d0a159c0c31ea604c47ad8071017e3d0c4f2860c83d707647ae81331e9204c47ad8021004e07ac7a281c9312a3b0c16d8f4c83d705e40ec8f5d03b604c47ad813500e2030c7a980b91e82005408b821b225a21c4d028ec283b304c47ad8179026a01c405f8f4301863d4c05c8f41002a045c00d8021004e008c0ec8f4d27263d5c0f58f45043644b47619381021614e49528f55032a022c43841eb83d605e40988f5b004207647a6807102663d2400a80c31ea61b9401381c92a16043c761853927ae0dd4a8e82d71eaa1e8448c8f4712ae0c74b6a877083d705e40988f5b01863d4c0998f490dca04d403880b91e820054080821b07ee3d120ecc0c31ea604cc7a486e502623d6c0bc813500e202e47a080150042009ccbf810104363d140e494451d8654bc7ab417980e204cc7a481311eb602fc7a180b91e82005408b863f1eaa022c0bc81d91eba0d5c7a7822726b907660bc80bf1e8604c47ad863f1eaa01c40998f4901863d4c05c8f41002a1b94ce095251e9e1ca41a78f4a82f3039c03881311eb602e47a08117016e1ed49a38f571e9a0acc1a5834502f23d747a5887f123e137a038c1331e9204c47ad80c31ea601c43da9347026a3d5c7a680e705660d2c1a28f5d1e961b94ade958109bd01c60618f5301723d042de8f590b6604cc7a481311eb60054038821b044e3d147a781c9056e3b0c7ae82dd2cfd01c605c8f4102663d241d980711e9e030c7a980b91e8216f47ac85b302623d6c00a811703b207ac7ae81db056e612495b407181863d4c05c8f410b7a) (ReplayFast.packedGroup 6 0x14fcad8413183923b0c7a6831f068a3d5c0988f49068e1bf413e413183923b0c16e83451eae3d3418f806d0262072476180230ba23d1c3818f4b115e22c495392b910b213543778f55012603a41a583491eba3d3c290928c8ddf17447a387031e963d3409888af11624ae4953885909aa0d147ab831f00da0724761802309ba146c9468f4f069203a450a86ef0dea1d1c7ae8729143113561378f4d063e039c29b853f1eaa3d7499084d48e070d147ab8f4d063e01b40e48ec300464aec3b5963b0a6e1e847a88f55007a4bc22e8c3451eae3d3418f806d0262072476180230ba22164953932f2bb63d2c7ae853f257517460e48ec3007666121a2cf4d097a0c7e18f87b7068a4e147a443459ea60c7c2648f51089201c47ae83250a564d44c5a826f1e8e3c247a5431f863e3d4c09881c91d86008c7ab87b50a3a1c0c7aa92d125ae24cc3bb8f4b01224d947a483450f421ecc2a88f5d29f20d042e8963b05ae3d1a3bbc7031eaa3d4c7ab831f00461ddc7a48347269a56c23bbc13103923b0c968891925160b7445747039ea63d5c28e81c91d861ed418f81310046024c9b28f490e060d143bb8f4a868b0d141ba477786724dd23bad9750edb4bbcade476b868a49d2381c31f0046024c9b28f491eae3d4c0e48ec30f663d741a082dd0ba3072476187b52cfd0c960e48834863f3d4c9eb83090262146407381c91d864de499c83751eba3d5c3d0831f064a3d2c7a3826d129a53ac7ad87290e0513862a1901725e2112ccc2875f10b2241c270413182623d249bc8f5d0dca17447a9472ba74e3d12330c68f280e66122e8c1311e924de47ae8341004601b425e84c1096e3d5c7a8866125761cac7a58f5b01121742395c02300da4aec7a581c91d8600f47ab87b51eb204c47a486df0e56024c9e880e90bca0d24a79930726591cae7ab85210f6a072476180231eaa405c92f844b0e521a2434b84e11e8a2484132885d032a4caa330c53d0a6e3d6c7aa808b0ba312dc7a884c11eb2072476186610ba1102e456886082630d1c09886df2a6e3d2c011872b1eba0d1cad8840b1ea60724761894d1eb614e47aa93d70612230c4648925137d1cae1a3931a88170d1c0e48ec304fa102a393d26b05951bb6cd58f40878b0c2c1b24373866e4b6a12fc76d03d9072612f83731e9a630c1e28f4109ae3d5c0e48f450f6a661c2e1c51d0436067c2de85c3001a64da2e1c19f0b850dce0e48f4533461bb41b98f5c8ddb135c7ab81c91e8a008c26287272c9a3d4a1b9c4d11ea2135c7ab81c91e8a13147a986ed0ed63d6c1b98f54878b0f14a6945dda68e093a1e2c5dd03923d141e2821f04323d6c7a185e51ea61dac30643c58bba0f147a684d10eea1cac7ad85e506e51dd60e48f4533323d52395c3c51e9a07247a299a300461c9c7ae84c5078a3d342688f5103921bb47a247278a760d2c9c045dd83923d1400a80230326063445981c11eb2131426b8f531eae17743b58f550e4e0f147a684d133ba3d447a484490e563d6c35685b9153a307c24e82d5122224c47a3832f32f11cae26b8f57039213147a98f450ed63d5439383c51e9a13441b947279e8a087c10c9976878b0f1412f45dd83923d1400a86930d2e644c7ad43c5b39a13640e48f450ed63d5428e806531861ed47ac869703620f141278f491146229c45082d92b76237c4b1937d06d23d7404486df0f424d222e7c1ed1e850f16c6181c91e8a3d643b58f550892147403287b50362170c7a083c51e8e0b7c9c38f5d0dee45d4a9b99bd2c9e3d2a2e1c21b0b7f16f40c343c5802a019c049804d04e600cc23181c91e8a008cc6595d71e9e597c51a94f70326087437b99bf1e950ac628e93c2826b3d4c7a4833300ca1ed428c80150046236c7ae853b0a823d547ad808b089a04d443a896325b64a2c42c92d7093a4bec2dc83a905623d6209ac0150046087c1148f451e82072409a8ec313ca246448d928b10c64d0c1e2819507ed0fc61ad8f5d0a763d542a08f5b089a022c13480650f6a146400a80231d063a14157827304f63d1c7a583310616173c43a92db2a56231c96b94d5093a127c39592fb0b8616fc2e2944b1e820fc4cdc45cf81ce008ca1482f1845208accdd427d85e214fc13e85ce85e31a8c01195b08173008c29e80b9068e1a8cad840b9898214f47a680b9096616cc2f285dd1e8253cc178885910fa0b3416583a906a605dc1138f4e81731ed4018844708aa11747a88f550a3654dcc0d8f4b1eba1e94ca0407b835a66f407a83a900be005401187271e9a0d1ccc9965b01723d747ab877100f6147428d851f1eb23d4c7aa8f5b0e1217549e8477185c63d1c37b95328173044c011851901724d92393c1ad0e4d1db61f794408e7354a47a3472785ca09041d4934700be01bc00a802333262b4c47f81ca8d47043c7a281ad0d465992382d4251eb51a8ea998f470076043c7a281131eae017c07580d3337a0b8c039885d059654dccdb8f4b32ea4d8ccdd466384d24c347a544df81a654a47a385f310b2244406995291e8e17cc43088df10b2241c97980711eae147403780eb01aa0334331844509be3d3c7a6833505c24d4ccea466381a654a47a385f310c624dc42c894f10fa4bcc42e80711eae147403280eb13ca12747aa8447002208d4b42810f31b23d147a589ab337a65d47a096251e9d)))) (q (q (ReplayFast.packedGroup 6 0x96c0ba8255268610a442c92a7098e0ae4343800b1072202c96d8f4f2ce2088c2e7413181763d3419981c91d860b6c0368f53002a008c0c9818d11fe00140758844817701b47a980150046064c0c688ff032a0ea400280eb03923b0c05d8f4f07823d2416e934310b24a9c2638a1f000a035406986e51eba20e4cca40bb800a043c7a2806d1ea600540118193031a23fc0ca83a901d6035406981c91d86017c10e80bb1e920cfca078f4702621b7c3728f5d0f6666540ed8f51332e4cac7aa885d2ca227ca0edc6db0e4613349144131800a03ac0e48ec3067e503c7a3810f1e8a087402f8f391ea258ec3ba8f4a817700140878f45043a01b47a981c91d86044c7ab80150046064c0c688ff032a0ea4075805f0d461b7c79c999b1ea23d54cce93c710b221747ae88fd049650aa036c4c1002a008c0c68005039201b4a7681d480db0054011818d000a072403680bb1e9901b60368f5d03923b0c7ac80150046064c0c681950752001407582e52686217c43188ef126e04c4a5183ed026b17fc3028d96826312dc7a886f527a24bd2036c13100da3d32098c1c9002a008c0c680050177043c0ea406d83923b0c00a8023031a065400280eb05ca4ccc9a1400583923b0c00a8023026204d47a9820f1eae0d34002853d0a7e3d6c7ae821f04523d147a0806d056605d47ac868f32dd01b61a681351ea6001429e8f5b04523d040e48ec3002a008c0ca81b3031a176c7ac4005869a07247618023000a3d04114821b1eb63d1425281351ea6072476180bb1e920d340028f41044e3d3c011806d29c23d2c1b28859254e28ca002c2b3041e3d5c0ed81351ea601b409880bb1e920ccc0e48ec305b600540118193031a0ea40ca836510b24a9c9b682b9057e3d2c00286df01224f449e580e91eaa3d441a884e11eb90d960e48ec3026202ec7a482db268e4d0a0bcc1791eb10ace09a8f5309620d947a7834d041e3d5c09a8f5303923b0c09880bb1e920b6c9a383c51e8208a47ad85d51eb253cc9a184b705650f162d9820f1eae04d47a981c91d86176c2f28f591eb606ccbda4365869a04d47a9822704561bb21a6c20f1eae076c09a8f5300da04c405d8f490666072476182db268e008c1a68f4b06ca3d4401e834514962164045800b254e3d5415c853729c20ebc7a74365826a12dc7a9434d83b604c405d8f4906660724761934700be022496d81c91d8604c405d8f4905b6083c7ab885d068a3d4409a8f53096a10a21a2c03d33090cee10d8f44841f04d495841db826a3d4cc1883451eb604c405d8f4906664d1c0e48ec305b6083c19d81db1e9e04d47a9806d0a42146c7ae8f55012640721a2c13101763d24199934703923b0c16d820f0676076c7a781351ea601b4011851f0a5a14947ab8f5d1eaa0d5c961433b826a3d4c19d8f5b0a3e12ea19dc1351ea612d42ea8f5109760724761803d018e04d47a9813101763d2416d851b330a3d5442c833b27a1083e09a8f53002a008c1a2820f03190d1609a8f53002a008c47f8193041f17943348f5a82eb06fc0c6416b8dca01c209ac1351eae04c405d8f490666072476182db268e59fc038c0711eb904d624c813101763d2419981c91d860b6c9a380232a5e04d428e8f5d02d63d2c048835101d201a47a0817513a2017c4b192db14964f4c42c92ef000a4d0c0b682b882eb089c1078f4e82d702ec7a481c91d8604c416d83330a3a4d1c42286df2a5e3d7424c8135002a05ac7a7835702ea083c7a0940b011e024c7a18f55044a08642268f5b1e8a20e4ca8984d08521c9449084e2841f0d5c011822104363d0c7a2808f2c0e03a20bac0bb1e9209bc044851d03923b0c098833305b64d1c02f80150046258c96d93d310b24bbc2d99343057206540b6817482d702ec7a4826f011214740e48ec302620ccc16d934700be0054011816b12c64b6c9e9885925de16cc9a182b9032a0ee40bac18d1e8105ae28e81c91d8604c405d8f4906660b6c9a380150046089c7a0816b057222e49538859041e4d0c0038195031a16cca0d416b81760ebc7a440bf83920d9476140bb817e0d547ae813101763d5c1a68f4b065e03649a381c91d8605ac7a3817503923b0c1a28365a66666121a2c27300d607247618015006a00f40198f5108f60c7e9c58413055105d60e48ec305ca04c205dc0bf0262072476182e5069a3d2c04483531e9e0d547ae832f268e072476184bd09923d4c7a8852b007a01dc52588590456088c05d8f5b0c1a3d0a0b5c03b05c20c2cc5b8076817f01ac09881c91d86008c0ba8f5725863d540b58f5305ca02fa0b5c175306102fe0ba8f5700d604c40e48ec3004602fc7ad853313d203a47a580711eba1ca40b58f472a523fc450c40bf8a46022c0ba8f5702624d1c0e48ec300e23d7419b80bf1096292c36f803b0e7102fe0e48ec3002a008c178822b04523d3c7a080bf0316216499341758262072476181751ea60c7c36f86f71eba0cdc3d2834505ca4d1c0e48ec3330a00d4003803d0076267c7a88f4712321b6c13988df054e0c241b243458f4a14740e48ec3268e21644318911126e133a18fc1751ea604c41ad81c91d86008ca948f4700760b84cc2886111be571c16583f12b6109f619883c482eb04c49a381c91d861bf4ae880b91e8e3d6c01d82e10a3e09f47ae87a50cc205d213ec6fd0046) (q (ReplayFast.packedGroup 6 0x1ec7a8801501123d2c13d808b1eaa00140678aa71e8e021c7a1800900020ea40038f41044e03ac0e48ec301763d3405f94f30202216443e84b51ea6278431f8f5a8203072476182e101bb00140758076817f05c494a98748177001c7a0800503923b0c0878f450336072c17189d480f701b400480010752001c7a08227000a03ac0e48ec300f63d340878f45033654d4996407b80da021c7a180090752001c7a08227000a07247618015004601eca768f45033605c4984888503de240c12f407b8752001c7a081c91d8601ec43e81a102e101ee0e48ec310b20b941a2406d8752001c7a08227000a03ac0e48ec300be258c96d88a1257e01b40038f41044e001407581c91d86017c00a80231eae53b40898f451e9a4cf4a1e8f43334a3d8a036c0071e82089c0e48ec3075201b44408f4c80eb09cca6e406d800a072476180071e820ea408795f91e89004e0098963256e2164001932c802700140038f4101d60724761808900123d2c0b8963b246e3d4442f932a8017001c15783c8800f00140e48ec3000e043c7a281ad00f63d240e48ec305ba01ec7a4800b00ea06141d4806d254e23f40028007021e3d140898f5701d60724761805f002627549b6885d1e9602ec1f780bf1e9e0874c67833f285610b436f89631eba20acc11851b0e763d5205fc00b030a0014003810f1e8a101c20682153016186cc9940bb80f63d2403692a700ea0ea49b68f4b129e0014003810f1e8a044c7ab800b0b6603ac0e48ec32a0e3d1c135940f2c7e377c06283411e9e3d7493b883910563d6c349866680f701d41d4806d11fa0014003810f1e8a072476186a3078266f47a7807b07de10941a186f71eb901ee0e48ec3000a001c0878f4500ea0f047a7807b1e96002c0c295071e8e0b8c5694075800e002c00281c91d8601d47a486a3101a02fa03ac023002a062c0028007021e002c0e480bb00da24440028007021e3d140898f57001616cc07581c91d86005428e951d13ca128c7ae8f550dbe63647a5833900ea087c38240bf80da24440028007001616cc06981c91d861a8c93c86df1e8e572c98185e104d23d4c6ef84a2817707542ed8f5280db0014003800b03923b0c0368f490d46203405d8f590ba649ac9818005000e044c7ab810f1e8a002c05d8f590bae3d6c349806d1e92228407581c91d8606b4cde824e8177002c00281c91d86001c0368f490d46203442c810f1e8a03ac06780cd002a06bc2f9932b1e8e3d4493c8273077e5372036c85903923b0c16e8013800a001c0878f4501d6072476181ad2685001e00580071ea617947ad85db1eb207247618f4d00da3d2416d800501d610a4451893300263d5c28f868f0a9e154c25b94f90f4a3d447aa8f5d068a1bd40f540138016001c7a985e51eb6176c7ac8f4d03923b0c00281111e8a06bc10f86910bb9001e7a6806d1e920ccc0e48ec305b6002c2d980bb10b22444953800702d60aec00984a0800f02fc7ac800b0b6602ec42c891113ca3d547a6806d1e920ccc0e48ec3000a03ac16d967f1eba218c49b92a725e6034c067801500463a0c7428f570a3a4fac54c849d1ea21b7c37386e3088e001c009844f057208d41d48aa704ea3d2c1d583af0fa23d3c4bf93b527623d6cacb8660817f02ec42c92a712223d340368f490666072476182db001616cc00280150046175c7ad8529026212740b58013022a0ae40df83f6817707247618f4d00da3d2416d800501d6005401180bb264e062a05dc1c91d863d340368f4905b6002c2d9800501d60ea405d8f5b0bae05e205dc33303923b0c16d80050a5202ec10f8f4529da66141ff8007283622e205dc00501d60724761805f020205ac06e8f5680db3d3400585b3000a03ac06681c91d86017c00a802300da062c40883c1077e3d3c19a82e501763d4c05f88592eba57840d68f5b1e8a14a417894ed01bb4f4c0009984817f02ec7a98f4d00da008c00a818b077e002c40885b3017e1b7c37881310fbe177c7ad40bf91fa07247618023002a062c17283c11e9e0cd41d4800501d6034c02f95291e8e02fc7ac931d1eb614a4178964f2a3610ac7a58f55105a66447ae40bf83923b0c01d82e5075200140d984df01ba3d74cde80bf29da3d1205dc1c91d863d34011801500da062c17283c11e9e0efc00588110752001407580d3019a176c2f28f591eb606cc178975d10b223f406e99e680db002c00280d3030a01b47a985e10bd249ac1ca406d801606140ca8f4d000a03ac06981c91d8601b442c9875146a3d1a036c911001606140ca8f4d0b6601b47ad852901760cdc1988f5d335e3d2a05dc1c91d863d3417292f3000a034c01180bb1e9e04c436f952924160b443318f46826314a448884a2817714a4488800501d6034c0e48ec300be08ac4b18163026501b600585b3000a034c0e480150bbe179ca12926b29da0b4428e99ac8017001407580d3019e03340e48ec3002a008c0c9818d032a23fc0368f5301763d340058f4907820f1c1df8f4f066a0b94bae885910c223f426388df06c604c47a3827329ba3d4479c86df2a5104c61848335032a0ea400280d501a607247618023061603747a599bd04f60bfc7a283ef04b64b9c213400b81763d340368f53002a008c0c9818d11fe06541d4800501d603540e48ec300be0abc16d833302621b940b58f5d022a) (ReplayFast.packedGroup 6 0x182c707421f812601ac1aa975a841f024c29c950883c32a6c0f08e4283d7158428b41e19536181c70b41db83b63f6c0d48ef083b706640d08ed8839339547288e5928b6396a0d7c1af166a2cbc2fc8b32835f06bc5988b2a835f1814594419b8336410c0d08f04833706b40ce8ef482f31f543ee83cc82df038c165416bb28a6454074407580d601d20b1cef32bf904ce30b948e82631d6cba541018eb6026432b974e81bb1d24b3940c9890616c2063c5fb018b15e423586530b3d030e11f8686817f0bdc3a240bb89da1d1205cc0ab01a6041c923830080f72e8432a86511c4101ce08380aa80e31f6c3e983ca80db1d543af86b71fc500d67ee81a503663b4200bc01713b253c2011c3572a19008607d8372802b2bec591841d1619004e1d7842a801708dcbc140098a1652a400f972e800f112ca7240058f2a1e7429d874480071434a98400180060ea40058f49000e3d040008005001249e47a399e30ee500260e480130002002400240038392004c0008005000600267a68115066e01c2001c00b1e9200040038f41000a033c06681c91d86005435180211e9e000c7a599e3067a3d1c7ae927904e61c1c1de8008800700847a7800b1e92000c0038f4103923b0c0098f4503360014075801504f603747a1935f006a00ec7a3831d1481008600281131eae002c7a48003000e3d040e48ec300263d140cd80010192031407583432a2a3d7403988592c1245ba005c003000e3d040e48ec300263d140cd8001018a001407580d3019e0054011833326d20d0419f83391e9a3d5c7ae8f4f1e960ecc964928b00163d0c20395132a0e07bc7a392ed082e0af434983030dbe3d6c220877b27b9002e0038f41000a000c0e48ec300263d140cd80eb27b5000e0e48ec3098600040e48ec300063d3c19a83431e9a1dc47ae4003800203240e48ec30006002ccec40138002032400281c91d86043c7a68333066a3d247a7801300060b840058f4680270004002810f1e9a0cd47a783311e960cdc7ae83331e92032406280071e82072476180131ea6008442c99b10b6611142e28f59056e3d6a010c00503923b0c0038f4101d60c1a009c001066a3d3c1988f4b066e3d741998f49019203140038f41000a03ac06a80cd03923b0c00a870924220ef41e1979d034216ccbae99b110b100060038f41000a03ac0e48ec30002031c009802129d9004e00081c900da001408a8013256101b600080c7000e3d0400280eb03923b0c0898f57004366a40098f5303923b0c28f85211eb63d7438480b88027001c7a080050392147429585291eae53b47ae80211eb5002e00280d304e60b2c40780cf019a07247618015077a53741728f5101863d32000c005019e03340e48ec3002a002c0098f490002000c1de83c305ca0b8c7a68f4704e6002603a80c31ea1000e0038f41000a03ac06981c91d860b24167927b1e8e0b847a68113021e1bf47ab8f451ea605bc8964001800e3d040e48ec30342001c7a080030676000c080886111be216448892f3000e3d041148f5b04423d0c00580131e9200040368f4d000a0054a768009077a0f0c03d8f5301763d1c05f8f4b04f60376cb89512817f001407594d504fa1c943d087a529ae3d7205dc00529da034c06780cd002a09cc03a8f5103c20ac203dc00529da001c7a082291eb608847a181c91d8602e431e870a80130014001810110b24bcc0038f4104423d0c00580131e9200040368f4d01a6008c1bb8f4b001249ec7a3400984da4c32001c00b00263d2400080071e82001407581c91d86017c957800300764adc7a383a9017d00060038f41000a03ac06981c91d86008c0448087017a00040048f4b1e8601cc203885910fa4f340b84013800e3d0419280131e8e09ac03d8859254e0ecc15c407b80263d1c0e48ec300760c9406e401383923b0c0038f41034201ec7a683250016001c7a0800501a6072476180230176004c110822904363d0c7ad8f4529da040442c92a702623d4ca978f5d276a20e41d4844126da15ca098c005000e3d0410d8f4529da08a47ad82211e860c9400580d5019e03340e48ec3002a18f40988f510c1e1e9416086f88263016c22a803304d209dc15d85e30dbe4f2a080c00501d607249aa4013864a004c00240bb800e3d0400280eb03923b0c0448087017a3d2c7a19613116d01ee0038f41000a03ac0e48ec3021e3d1410d939a80db001c7a08005021e3d1410d801381d60724761805f2661002e0038f41000a03ac0e48ec300be3d3c113806d1e9a043c7a2819b00163d241dc940f00263d1a005c06d1e9a002c7a781c91d8649e47a3803b000a001c7a0810f1e8a066c0898f57044e03ac02f94f71e9665d442e951880db002c0e48ec300da0b8416d80bb1e8e09cc7a4406d800a03ac0e48ec300be001c7a08f4f044e01b496d92ef12c6216403d8f4907720ffa03dc00b03923b0c03d803b1e8e02fe139800501a60b2203dc0071e823d3c11381c91d86017c00280eb259a01b60058f4f000e3d0400280cf03923b0c00a8089011600040048f4b1eaa01b47a38275154e3d4405d807b10b221f40d0942e8177001406981c91d860b6c1648f4880f7001407581c91d860054011834500e653b4395406d9e9e072476180071e8206840e48ec30012001c7a08227000a03ac1d880be80173d3c0058f4900da))) (q (ReplayFast.packedGroup 6 0x250c4dc80170ea61c74bfa4943802e1d4cbc443a192860e824dcc0170ea6104cb484615a67e17d219ec5890cfa592c404883f2e2a08dcafd4017802e104c30a86210679185600b87570826188c2efcccd16320f845fc45d98bae50c4a5e4017802e104c3ab94a50bb20614be68dc68bb3104cb4e8ccc89f317646e440178eae1d4c6e284f90cf61624c45867f082619ac33e81fb06da005c99d87570e9a13d43908dc30bbe2044b9d42d186da1ee43a0857105a1177e3908589311617c425c8413081e56e416087df24ee3334b4e83c9071e629a0fdc9d91545005e27c867f0cfa19ac00b8757082e104c20781d72c6a50c4afd8d5d0eae26e46668db516f6366c1be81fb132a0fec690841b292907ee47c889d03f6090412381cf163113e62c48417081e52f4a18901309f2655c2ef84132e7512e625e87b8802f162420b840f002e19f4b2588092862643200bc40f08261854a5189bb0b1216a425c867b002d12e62078413082e52f4c6b9431284622442f684b903a526eec35866b2e15185630a8617067b1d5c6e38ccd0eae558a00bc75709ea1624c4584170826103c2d494a300b20cf422b84f32946005c9368ccd2d3a619c364899f2ac6371a4dcc7571b911a1634294ee936358d452b86ac9357107441949a3883a26224cfc14702aa00ca383c7570e0d1be608886f8910b08ac442460d8fe6183219ac80d0669170e07e85c2833f067cca4498581fa59022cac7f50b2913a6274992c93071d3cc37497d8a42294a45fc02d117d255e31294b892ab1954a3345238a463b1a3b9c4f7318915be316877284bf15bc12f410980ce04224a7c51d27d50e561e08394929b0c8c9304175845e05d2498c1b92961248e01b98c89233185cc7149178a5e2a8247ac53b11e924562dc8a0e920b20acbf348b5902a22d247fc0852d8523f62c098dc805700aca8148e39022570a470c7ed2fdd0e4e76a981885f30e4c17c48dd872260d246dc74b1915236640e97b691931d5caad45038ca2140a462c7e12d55230e07d943c917f006cc2348b9903e5c8245bc7592ce922d63f596489167193ca3b44358d0610d2458c38f2e9922be0819448915b040cb0c489384360674127489182ba058402c94b6911f0b3416583a9065e4ada43ac061044e21d2442c3432649220e3ea965891031584bbc487386a60b3a438c64f08d61814c7a413382ae04ca437c64d2eca0c72436c15110af18b4a49484d8b9e0ff2425c64f2ac9211e359849d2dd65d9a422c469152120d632d841d259d1f4634094108f6b518440c87c52b5d1e5e2bb96bf02f11ddec63891b05611dd62c195688ee7055424585ac85ef1d4c17b4771858a0a123b5c7632db25b8239cc7e528f11cae0c698a503251c9ebb793e50b551c2623c85a88e0f194c6fe42558fca0952382c13b10a91c0e2a1942c8df314d4011405599da159c129825b28d620ec42087b910160d2421d8ced0ace103c01298d50a26015408195c88deb18742f646ef8b065b449ea46ed8eaa5d7a351c3a502c107ee09f865503f5132e35784cb03991a3eb528cd08cd31d84b6d46678cce39dc3b48e7a8ccf1d843b18e748cc75ce46ee46619cf239fc3af8e7c8c1f1d2ca48460d8d6e1da437545f39b4a04fc5c245e98d06191c32182370faa210a2f3c0e90d021e343238643283e1f543ec96ef10860ddc3a345e38132195c909831a86030d7c18045e190160f2cc7f83ce8bbf200c2c487de8bbb101c16f82d92295176e2b686388bab13b4c7c859102be0164028959c8ba71accb70845329d117463a2873f06a21e722e7c08925ed10962128f5f1ec1099608782648ae717c409194048a6f1d8cb5884530dd50bf617e82848a4b0df41d044e1879a0f3c1a9872689bf0e14bc944d5883a319225ac68918d212d4cad427d830a215c13e981f30ed133e410837f1339131e33e947e896b1c642fc8c6b18e2181c25a8ae68977271c25d44c38cfa1624a4044bb8d1e5b8225ac5f70f421c7c6378bb70ea21acc9148c790fe61d8cb6c98ed2dc2106c32c868f19ee1ea462b899112ea5e7a252c5f91a11128e3ac829112d223844be44a18d621f045138740827b1f9c3268607027a12843f3864d027a238a250c7cf28f112762fc80c489231fbc42a44558ade1aba227c58309da63e42d740b98d7602ec0ec959d04ea014c19180b8888b201c33b8791107510b63fc894512e24cda214c7e5294d001e2938006884f55ec8454425812a3d7c824831120c5101e8aa82e31e490ffe00e802d02bd0fde1a993f687e3034c67c43c589fe13f48ec43c3958e0f0c09d813f15f10f0e596813919d102c608180b0877b20844c04109821256821dcc807107d0eae9e2883e872b08ec1a9843a86e7661428e8a0c86cb022c7c840dd85d603721b1c8790f8a1b3a1a6c38530e65f2219ed8f726750cee89d84fd1f2902b602880ac866f16442c7921e866b18849c443318ce26112192c4ed28010c763029460860f00b400d82a686031d543b1958d2ccd0bde2a387a885e31dec41e42d185e603a2160c77f27d10afec449472857b12442d742bb870a054c1d342b98f861efc32a947885670e14a42861d081a645c220427d80ae01340e84277870a499a134c40d24ed097e12d942c84ab195409d9478849700bc00f815c846b32c464e85471909078654d81e10c12) (q (ReplayFast.packedGroup 6 0x2a6e39184c12451101611b84052bf52a66923976b2901294e1d995889483019c02598fc946716242f74a27ae8e19543298b928ccf13bc3334a1f8a425b2a333c66d0c8d0cae20a832b109d198633386608f93194c23587c92ecd28662dc85bb20f92856289961d0a1d283e5078dfb0eb63292507c7590eae32124fcd759194a1d3c73649f38eb21d5c63349e18f66225a4edc80b0cde20fa4ecc4ed287d2756c7987d9290d270631680c8937f0bd43648284928718b4a5c489189ae145a2c6c7e32f4915ee69087571a31049e3108185039e15ec016858d024e0cd4c28467f8f0e50fa149c8ab052519eec0f80330d9256a2331c48503b1185611883aa8be70f242f2c44106925c7221fc531087d16d625889188b4b1d243a68ce08afb00bc00f816487db20441f6457b830a073c6fb804b02c9149669583dd180512e63c5943e87db17c41c9c17906a6220a168c0d9303e0b42144cb6d05122e12168c81125126562144c41d16c503b6076955083f716042d440479ff209743544017802e18642078017082e26fa00bc0171022275200bd573081e105c36580170826011c0fd8ddd2d661b2c66b8d6710422e1415f8da5209617cc15c946083f7011cab9840f082e1b2c209980f081e104c20b95730b6a4cec2c48645008e1b2c30b81fb05a2198a023c5890b6a191499d9573081e105c00b841309720a2402342d191221794a5185890b52016422b988b303e619c0a3963109c10a2640e86591b7a2e0c66a86510fce26044ad82890bee185c9348b20851333543f3881d170619444c089c714fa19642c4988b294616a422b805905124b3c4c487f31a52373c448981f0bca1c2a144c41b1382605a023c81d0b12191433f867b0cb24cec26e9573081e105c36580173116104c18496b300f626044cd89c712fe011c2fb81fb1b7a368c3038b210512106cc0b9485030a1f6c19a8dcf2eda37541c9875d0ec60b446ec4289903a26044e392cf13121fcc6948dcf030a0cd2023d22b2d66207403d8879127a49444c089c712b636f45c18cd514fe29eccae8da32aea1a64934824928f2149415c85a5048615f42bd92cf105e011c20e841f28564d0495188ed05120fb225cc417002e250c15f88c50b1216d43228659002e1f84ab9840f082e1b2c40e8943057e26044e38ed50eba26d430a867f0cf6622c20985f70c161814cb081fb162606142f883351b3a1d8c6d0836d0971250e30a85b5082e250c2fb89d927de5b8a4ecd4a30b1216a402c933b08ae104c20784170d9619140fd8659002e622c4da841b1ffa270644885e532b1250e30a8417002e104c4e0894316ad270630a841707c62d1400b89438ca2231230ac4132ae65cf22dac0171286103c20b89c10c2a1964b1a89db136a106c33f95fb2862104c2da8cc1083a0f3465a45b59382250c30a8017081e105cb1a89db0b6a17dc46245b5881e005c20b94310c2a58d433f95fb128627040eb86590c7e276c4da89e10fc220744c089c71daa16242f894a3118a1d7430284b11aae27642da946293c3106c6ad841d079a347a4edd573082e104c4ed86510caa27846cc94a30c2e5c424f0c4170826336c9f78ce493b70afca5186171419270620784170d9627045c286511b7d270620b840f0d96359c4a187e1081e105c30a867f2bf650c40eb86cb002e104c41089a111e2335cc59841b07b20f346954943882e103cab986cb1bba103c20b86150cfe57eca1881d72ae6005c2098309245620746de8b8319aa19443f389a111e22654c598d2908360f3230ac417081e50c42c486148d9719f4b258809107e0cf44e0468f8c9a2d722ecc7e50fce2f22232cbfb180638a45fe42bf9712195467e4017aae6005c20982bf06535cd46c942bf882e103c27484650cfe275419e88111286162420983290d1e1c8c24289e10dba1f6c4ed8517014e0afc2ec86ca857f19ac3ed88110b12622c0fd82bf0bca1b2a4edc48509d219fc33588110b12622c26984bd13b6135c0fd85f126760afc0c2850b32a92786242840f082e275427484650cd60cf4408858931160cac14f86d90a2e619c2698aa293b7204450a468f8e2627ccb4643298ac6105c4f0840f08ca19fc33d866b13aa0cf440889430b12622c20989db06521d2c34749db8b12496427692472862283c26685f086531c742b1865913b61d743dc832906da145c2668aa293b7276ccb4927293c3103c20b89d5082627e44f0871d2d4e1d246ec49f988ca19fc207841713aa20442c489f924b227cc50ad4312bf61382507c4b7097a143a4fcc41313f10afe15f9866941b2d5c56083e5170527e6b53874b1b8d27ce2c486c124b257ecad349e993ca1d442ef49e597fe334c1f08b1e93c3162427686bb302a5c224eccd9d0ed2367a37fc6dd03b21a2a365d4d909c111964ea8589082e103ca5e94311022185219ec8110b1219f49e0964b107e0cf421b84390c8614eca1884650e6e07b4a4c802d0dfe1b2c38e879893ab104c4ec89d50c3e563a4edcdc90e96375a4ecc62113a902e624280b893ab104ca52973a93a319ac66f49c59b8a1d2c6e9470b8e160f3a4a1d3ef1285270611b83aa9287104c00b89429123528c2c48811123217c4091889092871624936996b0c2e16a425b89191f96364a00bc0170e3e250a4dfd86b0cd61a9ca1884bd0bd926e6adc86429287) (ReplayFast.packedGroup 6 0x1b34262871f0e3a198407990110b36011403c8475088e112c27a84f323dd03ce113887f10f6242c95f80610a42146c802918f0232166c0229975028211d407981ef09ea50e47d7451b910e24dc95f80ff0f4a3124a1585ff154905c60e48273063e606ca9b965f009a0b2c06992a52bce225c3668195065e039c1d4984f2c3e001c26884d7098a15248fb91c1202a475c8d291e701fe04642cd8045044e2f240b8851b10fe242c03c8475088e13d427945498b7a17c42a491cd237246848f5822701fe022428e99368be3647c0bb822720191526224887f110e242c48d8079140a406a1b0c273063e597c02682cb01b2001c0b4806706c111963948772839309cc18f82cb01b2597c0038169009a019c0e48361902213142f895830fba07820e4c273063e606ca9b965f009a0b2c06992a52bce225c36681950752613cb0f800709a20a1c157806f09ae131438f871d03921964232836125791196c0d984f2a6e480c8e491e1203e46a48fd851d01fe089c08c8089111d0d86c2795370cc222d440c89a51c3e1c0445e852b044e152480c91c3234e0464044888f06c211922a4c52b2a6e1e948c99007236e022408c80450892223c0b8854914c721fc4858470917b476c3d291b08e0347cc3d291bc8393298c33088b5103226b445e8cfd257a07243d2901923e6476c9008119044e17143804d09a472672a0e4ca630cc222d440c89ad117a33f43d291f323b6480441685c5039133f68de91b1238e0b9c41685c51851298e90191c923c2407c8d4920701fe046428f8bc8926b1f8c3f28e26926703cc07e8f96921f18942d84909a41a16ba481c41d1ac522b68d885bd2359229e224836683c35d4cbdf41af83c206ba450ccfd2245221644285c50b76474a442d1d50b7a477a2a6cd1d1b620f745fa442783de50e21b3c0650a564b62158c80f08e5001e003871d1a11001e139831f0596039c00380e32cbe109c4058811100a0ac4c0d984f2a6e587c26c84d709a21a243438366884f0ac40038273063e0b2cc0d984f2cbe136426284270d12039c07183ed107a1a1a213c273009a360c18f965f309e0ac423982a90e3a10ac00384d9098a135c2689669084d11ce1c283cc884f09ccc0d984f108654dcb0f8367884e0d9a215c71f079a0e1415444278e46225c1df86611b62377432d90a6877f52dc09a4367a13a42948418e4321450ac6139831f05960364b2f8d83009a019c1e383bf02fa579ca398e16800f09cc18f82cb01b2597c02680672bce1b6400383c7077e385a138cdbb1b6e2fdc6de8db91b7e02de3a4827080f3166c0228472800f0c7c02682732bce1c74c0d9537112e613cb0f84d7000e42048368367210d001e139831f303654dc6c1965f009a01e4af386cd05960cbc1d4961f09b2131426b84d1039e001c839907120ea3f4c831906f20f2639c02284490b3611cc4878909121a240c4888933110a4ebc1589077204a109c2a7854d016e1d8c2154007863e013413995e70e3a606ca9b8897098a135c003909306ce4262003cd8309b20c7cb2f827300f2073cc0d9537009a579c36683a909ae134445090a1213a42348348fdb0892166c0228473121e24244818907110a4ebc84f902d084e001c31f909a884f13d4456863f084d228603c8d8309b2073c18f965f009a09ccaf3871d303654dc44b86cd0752134428e80ff06ce3f84852909120d60114224859b08e6243c486890312664ebc2a7902f09ea13fc4568f6c86cf03fc13982cb065e613cb2f87a5189224d446f836706124c4c1c283cd1ba6373440587691bb501e6139831f05960cbcb2f83a93036613ca9b961f1b06136426284d7032a13449a781b907da01e45318065114240fc81a9045208640cc81c851d01fe1e94044844918926504497903d114e258a450c065114242848399069210214ac07d8089043a4a6a450c0fd0a3a0194450906d210e41ec83290850f4a31242248089125e65044b1907f114f18fc11148a181fa087412788a7114222a44818963126e10ac0448a710aa61d8c8354a63a126426481d907d20e203f410e8c492f86093a03cc659285a394403c999f213240ec83890670f4a03f40448a632ba901e603c90809ca3427482090a5212a420c83a80fd043a019453387a52441369e6d385fb1b3108ae1d18e1680f308ac81f90a1213a424c846852d105a01e2721d075105a1e946ed4e178fbe37f62c88dfc863f09cc026831e9c2b34846e383dd17f1383e5a28b6307ba2e0a6efc6c10fbd109eabd84271bbe3da26fec58f0065360e02692a501a6360ca94431f8e260c7a6efc4ff2135360e389891c9a2b17ec3028c1e9a13013448e451b8a3a148428d91f099fb170c8e04cf9b00a0eea674c3dd1a4d322e5ea8be3083a300a624c5210f4a154a5e4c2271fe52e860dc8123258a06325c9c2e32c512e2635782330d4d2d7625c85d08df320fc35486f90d4d2cd6a9c993b0db92cce402957c96632014ac54b2f8ca617ec4704b2d8c9e5b9a595c81d1042360a594ce151cca395c2fc8e3895f32be410c822120612be68c59022958f63a477c821b1db92ab636482f50e812a9e2e190e48447088c110821b044e42c2111caa70432088c81b4aa7a04e4082491c1a103323b5a03bcfd503523ba201cc077124600e40004aa3a4320ab41e54aa1812259e254ec08726dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e04796ae804307d40fb81f11ee100464628f1c800f001c197831f2a5100367df91ef09fa4792003c07904e60134003832b309d001e003816904e60134006953729ee1c4c15882a8801b01e40038169009a09cc033800d0df61c4c37882a907460ac4223400d9b061314003816900221964b34822909ae01e40ca84d9269e1344139804d00ce587cb2f82cb30360ea40ee80d901c6046cb4a80210a3e03cc2e2800d02ee03fc07e8887223e05c488d40f381e603fc21540f38a3e08a4030833b21f209c485a90d50f4a022491040218452065407983bf0a5a008489a91a323a203ec0e440218a5a08a42e2800d02ee02d407d8887257e44f448d83c48023131426b80791b06065426c934f000e05a4268804d04e6019c01084f5033e0044b0f965f2a6e0b2cc2780d901c60fb4092817302365a541df80fb227a444c89290b907ea35642de91348237082c08d417382e60ea40308183044614ac0c3833b234e470c87f929f03de046a111c3a923ea468c8dd91d10392149c8f7863f21ea4ebc9d092a883930224030833b253e230c87a81ef07de059a0c3c52b0b7a0036c9b800d030d060e89e912f226a14ac22485be82e7086c1139124824b05a41c980d9269e0134092821b044e088c0e4863f225104961d4934f024a03fc07e911f223a446c6848a04824b4d3c0b483ed01ce038c06c804d024a053c20b82a2824b065429083a9067605a4030804d00ce50e408d88ff04e2258c95b87a5125e045c2a98689024a1a1c40594b708e654e2092d0bd2206261487b411b824a059c01994b7081a15f2008c079009a09cc03386fb0e261bc415483a30456008427a819f009a13440038079269e13646c1819509ae131436f86fb0de209cc38982a9029e0e8ca1c811b0a4205cc10d818301fa019c00883a9088d0046030833b084e21dc95b891b0022127c87984fb1ef5109e042808b1ef90cee0438e62830701e4139804d0e260aa41d186f10df6060a0b9c1731f26060e04987df08c629020b9c4fb09ee3e3a08dc11b225e44fc3ef863b0675046e10d81831f7e5a247e38fc50b7a05cc3ef811b0c7a3dfa0c1c21b010a03bc21391e923ca14ac0c14427810a13f445391f523de085e31d87de833f008427a84c509ae360c26c8079269e001c268804d04e6067c37d87130de21bdc154814f074650e410b920523d63f243ef84fd0c7647fa10bc217084e170c8f684ff1f99109e8f384ff1f85085e89984ff1f31067e01084f5098a135c03c8d83032a13649a7800702d20184268804d04e6587cb2f95370596613cc0d83a901b20e4c1f681dd01e611d410b80ff23c245148fd91a923da147404484ff253a109c7e640f3a40647dc8a091c50b7a067c07d983b1b624afc66488a302ae17c2010c4c509ae01e426c934f000e05a4139804d0042112c07983a90a92146c165984f30360e4c1f681dd240647dc8a091c50b7a067c07d8db11b0e4afc93788a30be304d444940f380f2013413980670592597c06c86fb01e51526010844b098a01e46c1819509b24d3c003816900c2134402682730752146ca9b82cb309e606c06c80e3072611d407f821723c245148fd91a9044e147404492b711864a7408b811b07de07bc0f69104842f0ea40ca81c9042e18fc8a385c323f9085e07f8169044615242f8851d21f244e408d82168be3018495b92db02364afc87c819f217d1526044808721b9146e139832a88eb22848e4444baa660d1c38b9644888f0b2406c8e16885703f488e402180f209cc026802106571c4c1d282a88457023c70b4173b40e05ca010c75d09ae09ccb0f87b9009a09cc00381692cbe613c0ee875d2b9e00820eec8050855008626c80791b06597c0038169098a09cc16583ed0726039c07180d90752613ca9b961f09ae06549a784d1009a1c8c0e4822b0d5a18fcb4a822306560efc01090ff21ea43c485c85bd0a56112407d818680430184043811b255221fc44392bf1116246c0ee84470a560f14010913c888f468c1fa91d0878b018429585bd27d6008489743bfa376470c8c890e3235e16f41fa8d588657613c0b4822300c214841df8271010e046c954888f110e03f448d911f223a281488d4271a1be2a9c857422b8eba225c33080610d0e09c48ee822704560cac1dfca1f06c31e9453c432ba37e471c2e1912084570efc90041c982d262140338467006604943244171923624520a0c7ef0fd636ca08cc0d7081a1102079c7130de208ac154407989b209cc18f965f309e606cae7831f009a09ccaf3871d02e201e400381c90b7a0d84c0d9537112e36cc3348dae80f305c418f965f009a09cc16580d3254a06541d4984f2a6e587c00384d100f2135c26291e5236a472c807919f0a4203fc08c8bc880f305c41b081c9063e597c02682730596034c95295e7032a038c1d4984f2a6e587c003816909a201e495484d7098a1c7c38e80f3039e103420a829d0656098c28b86a7028247448d6919721d63edc3d2863f061a0f146414141ab8a50bc7f5811714ad03ce139981b2a6e597caf38897309e05e42d686612d4e3c74c1c87690ec217ec726407989ae221c49b887f121605c41b081c904e60c7cc0d9537009a0b2c06992a52bce225c366819501ce613cb0f8007098a03cc8e891ad201203fc3d2897d00f2326c27a844709e6473a079c87f1216) (q (ReplayFast.packedGroup 6 0x19543298b64980b301432a8f589c33362c32b8b7a974b64ac5d28e1898273e44c988c129a8b1fbc3f88d449fa70f7c58d49b98fa626e27e4c29b0bd13efe2c387369f5f3b1ca514fa99f52349a202c66f08093ea61ef8b1e880b101441f4f97902a38520efc1df0cde0eaa7cac05902bd2e4632a865317213e4e3e3859e9f2319543268b4a8803195420041e7925e079c3244f8f87be2c62631c821103e318a4dcc7d90cde26e424f4e138fda384a7c3c43933053dfec00815e9ebf028c2894a41825e0f322d2c5a519a11be652086770df11a3e3478b5b0ca233926b0c821103e3582739c7db09c138067af8e730e9a380237ac1850de93df621b87852b9d3dc66c8875b18e93da62fd8dae9ec7374c3a68d909a07509cb918d029ec32cec3a78af29ebf1d243a98dfe9e9f17a47a74f5d800a225a7adc1c50d4d3096a5d8c3d1061306660c85fb18493016602865716913d663298b469eaf06e44414f558d7a1afc5374f5381ce12ca7a2c7d30fb61f642708123031a038c11d8f44988b207c6224e6381a6039c2ba4d159a2a398a7a8d6ff198d3d3e49298989e9b094c0e54f4b8d7660527a4d53730361d027a3c18909c13d1635f82cb00e1369e165981b2b3135b696383c89ad735ac2ff8d6c826b04d46d34f4387ce2d127a0c1450e6d15aeb9686868ab315ac2ac80e89e73035407282629e5b493cc004679901610e433c883e9e1315e49a24b8d8ca62e326dbc62d294636dca5b4a13a97e24ec252813702d2284a782c75932493be6018801f054d3bce32b8de09937208464d4edd8fc255d276cd6370a723b1a768c9e30e853b1e2c198f89d8717a43ef4e8581a25e62741c439086e157273fc5830fbd15762ae857101d13996c5489c68a23029c2884e119c223862731cc110bfe304a72dc181079110c621b80e8885f10bc21880e89cb3163c2c884f314ae191a015c01f005529be0ad8a6e8d871b143ec86c3124a16aa72ac25303a50aae2c182aa8d1f19543474e51a7162372726c445132e2902721c8212b81385e12d80229bfb19cc37c4d038cd6340a2f1c75b0bc529be0a5803284ab15e412a4a418c6629bc3838a409b771abc35486710e0d36de23c89249b070e44b824d7b889a0d9a684c7930f231e4407442abada20aaa67ec81d1fcd326e40f8d7a98a705f401948dd91ba614a1d0c579027e0e842d04ba5b25619545d247058c121c12624c145074d07ee30881fa946719ac5194bc98ace1aba553c4f10e7d2a860f889949523055cac844a185d21282541d86b0cd650c451947898f121e2c074428185020c1253ec7e32a5929de2d394ae94df19e45af4a69800e072a529d0b3107929364b389792f512906c8780e89187160446146f98df220ea51cc157291928b615e8032943f034c9124a05845e06424ffc0d501ca09724cfd8bf223d265e21b989e92131ffc37c88e680170eac005883e80d301a4484498580d22a82033c06900cd25f60348e16925f01a46fe46f980d21be20f0c06903c119ee034867a924b01a44cf42d180d20b4213ec06904f901560348054866f01a419b420f80d2083a48dc0692b6d24560349630918701a4be5434d80d20d320b5c06902d50b0603482c0804701a401148bd80d2553a450c06932d9224e0349842911f01a4a39488b80d251aa443c0691f51137e03484de910b01a4c14455780d2155a43fc069303d21ee034935a90e301a4b19486b80d2564a015c06900550db6034836c8ee701a4a27425180d2094239bc069243d03a603480e88e0f01a4907403380d200ca2f4c0692419179e27e946488eb19bc8fc97ed0c8d0c96034877b157613b419284750e0217a4179836d24ae179a380c77b09da0c9476989e30fa60d3c178447580d2039c06a80e508e91ab63bd933510761f543e9880b0c8a0ddc2e045278ef619bc24f8527266a1f5440585c106ee47e2334d41f0c8d0bde329846b0ea252744ad898f2cee5e5417b42278ca611ac11387c10f8655b454845f18e0e5a822f7c1372919170e31a82570d5d16fe3eb87db07120bc492585c08aa71b04c474549850e0e9a296c069328a515cb7a4105b0c20412295c80909ed149e33787d90fa6190c39b849e8a371f7c27ec069275113ee372836689ef01a433795590df2127a271c25b3125127e337883a88eb13bc2f3446f8f0e56b2225c99705ed111e33786a885db2494271409b8cfa17ba020c041061e09b404d886b05d910ae091818c881350cc0c643ed85ba40c21e2ca532be241321dfc44908dd0cbe3df87c710a90cae2bc8738863f182409d87c885c315e42e540cf85ca033a138c885210908ae23494b68453134c3dc42278eae21c2111c6b328e1072631081d281bf41b41d99166819f0b6478c406b85b23c2a034c06913fe01ac1118a7c80d7037c0e480cf06ea27fc034822714de29dc796871f147229a415a95e9050e531c541922907b657ca034c069147228b41ea89fe80d308a453e806b00d2220cc56969b304e48a431b95ec8453314c51642278e32089c53e41c98392089e4ff822307c628b2111c40d2fee57bc405982683eb11a492341dd949a41f41d7905683931c8453e419f8e921d7c3d4418785c23c6a0c1c885210505ce2c1949e82e31f7c20498bc824b1cfc3a283513179046e21982f081e752b4bf040798c3a64d2010c0211f0d) (ReplayFast.packedGroup 6 0x10061ec9879102a2ea462c85491512100420a8ba29513123cb9d454997520f64c3c8c970a922a24688454998b20f642a48d1313d7193468f4549992e31645d483d930f204cc0ab95b51fd610545b589eb2f763f842a44c9798b22ea41ec9879102a2e8c64b86511be22d8a62ccba907b261e47fe8c5b091e344462c8ffd18b6104c1ec881f0fc2347c62b874f133621bca3088d108d21fb469186b90e1e103436e8bd519b2342c143835f1305316e1ec881f0fc2362462d887912d63e5caf583d918ae0a345ea4c5998b2344e1ec8d1a98b33ff46fe8ba898131d3c62b4ba987b22ea45b28415102a325c3278fca97530f646048d1107b22ea440f8d8918b251843f683d90e26348a688cd1f0c0a346a604d8791fba3ff25d4c3d930f22ea46048b6524b6054469787ef2946526c2fb8469175634ca687cd3528c134366878d111a26089c6864ba987b261e468f8d191a42089c68d8f910b192e765ce864d0caa2ea2247d39f02ae123a7fdc41d2d6137f6c3c8a8982ae27024e8c9a7135225a41b1409b8b12202404d45ad8c5a122436e87d90b591b3e36787cb0b450f661ec96c8899f17ec2f843d9899e207cc3c88150fc23ff40999041203634c41ec9797202618741ee8bf314062edc7078b691bfa19541bf8a89083a14921ecd01b208261e426783d91ffa04cc3f889d107ba2fcc81e88191ff6269a698c40d1ff9274630e89d087b361e426783d91ffa105430e866b081a34c2655c3dd17e10f6681a8cab204e40bcb789879099e32ac1ec8133208611a4244858d1999410e2fb94b6a0271fc480950278c0a409a820c017099d40fe5f9903d8c0a2fda81ac3dd17ed32ae40f87f11b1232ac81796f128c140ce0999878a05f362465584cf103e1fc4c3c925b20270f74809431da8c20c746c2864f1b3136262098ffc863b1f844c0831d0ca636227c8c4691f2133c61bb884099cb18cc3898485110215840f593d1109e136a671ccf119c617fc67250258932136a80ec4692935133e40f87f1102a406c80e84cf1ffa3efc1ee8bff0a9a383c5f987490caa17eca304fbf952261e25b7c4050fbd133e38e88151c2a3efc7fe901b0fe220543f09027204a1ad43a5881f16de15e420684cf1fee2db2813c3dd17e540964d388190bf61532811d3d109b53efe7fe901d0fe261e440a87e10c52055c2d585b10aee11a42098c5120460dfc7df8e14a04710345b450218cde56b27dfc81f0d6a4a42247c48f1eaa3fac7df85aea03b406cc3c8ffd0fe20f747ee81351032269c2098ffaa03710547fe501988262eda620c86b0db930ce61987511881405e24794b6a02b0d7c635501397ee0c745f94ffb903e1f845a28bf71ff62eda808c4811109403eacd95f7051a3132796cf2d02bd403620683aaa0131d3c18e500798d236846ce80dd1aad34e63a68d38a00b207c7ac898118b31d3c3a68c589ff71d3cc924c5d98ba2b027aad487273e3d54b024fe18fba3f8248dd55912353fce3f3992e9bfb20246fe42278c0a089a3b5c7f30ed510163eb84049b6f554c6db4ff18ea250ea33ac5670a2d01e633a8078972700ec5c9468590121a127f6c81f19a122fe01788be884f021c21349358fc224d27f5c5852f893f963a8929291c7207c970486f8c0a21ba1b1c7e306c51eee01788e286cb01941b241318cae04c215cc7bb05710c76326831c85f300a417c4013867e004a7f1c3412cfd350e1c2985091b7194c46d48c98ca62322281c75b0a0534be697864f1a8505660ac948e9b7336e46cf94c91b593b6676384f301ca059c76c4f69962e193458944058fba10148fc449780b2125a6a4c8071a9111e623c94889d87601c6d24e1d9ed236826a4c9151d85046606c8118973b38743288b9c9a6734cc3278d489fc30e2453782bd11093f7e2a194aa9c37386c5894b6f9b2e3fdc5bb4b0f8caa2dda30ac66f3126185441f4a4590421efc3e3881f16de35c43828b0e88f3122c23c8a6f0bd25fc24f5c9eb0ca229123cdce630f353f263b085949c371814bc54de58b0a1cda6f1c5af05423f2248dc66f088a56b43c9891a9a9b1894a5b94b90b063f7c7d7847909e533a601784f299b333a45ff4ba788d210a25cfc80709ed2e6e40f832a971b2e343268655174d2e3670d865117352d6e6a68de317192d665cf8b5b0ca62d625cfc6550cae33625c7cb9f173a194c5c74b9f8caa195c6f24b9197222e7a7e9c13f1fd933c630285fb19e12dae6a4865116d5311640e8c44951b1d245464ef3a81251a49ab4ecd83aa048c0e94b9f9bce195c5cf479b8a6a1e6a708c48b00ae16c2384c62d0b5618b438489249a9736cc2fd8da49a7f3f94c688ecd21552f4e5b48bd297d7208440f8bea97335e9c6da4b8b97162e6269ac7c30fe21fb469f8d4b1a6937aebba8e109a974d146a54d458fda3512063c0c71b552e667798b989a9b378c5cd4d3d9fa6348a698c589297a190ca1897230bd934b624584791109302668f864f0c9a34b25d1d6fd0c9a325a5b2cb650ca2195c6984b9598122e8c3298b949813195432b8dea96cf2d8c32a8d1a8803100469e865116cd2cb65968c090ca22d1a5c5c6550ca62e2a62ec3df16c5316e6a68c5b0e9631726a6c74f0eb235327eec157316131463078c511b852da61ee8be296cb2d943278b689f2318b4a5b4f599eb234b432b8b669eb3))) (q (ReplayFast.packedGroup 6 0x208440f8d7e96832d046ec42359c0a32b411a94e319392d066e38b411b9d42f6656858d194942e690d82ad1079392eb83883e99e333c43224e2b8eb61d547054dff8d6251d2062c819134e235c4b497bb2996392c6ff80c51c553916bab8b8719461f043f787ed206a391285ac11900e141a64979068a1671f4c6c150ab8fb22a9cc42943132061912831c093019a158c50a4f5b9eb61aaa553d2ad30fa1912048c2db012213f45538032a027404c5374dbb81d2094c6dd502389fa00cc657873f0e8a1e3c17f4d67918a359a23ec47d195e01ce03985149adf1004a304977aaa6418a375c6b30dd51f1640c9461135a1f14410832f12ee1bac6b7407380e6143a2f7c7e112d226043e28821103e326c3688d71050e17bc1975007a00e367a718c7a90a8615226bac9db0cf219bc587843728a619a23e3d0230a1d1c1641287c70f7e20843824d6b880a111c27b83a71abb1f54a1191f8863b0c744d34bb3a432641a4e8d0a1057e42aa261c079104620843df8825098635ac6ae881909da54fc4e8828708d2491cace8073003a01447188bb29ad735ac2fd86051ae942c626984cd248d42be63e8d45170e1f8485788211302269c09a8818a15f357c6ab8d591aaa35744238d5aa15751843f687f11a45429e696949aa147356c6aa850318c11c165b68b0d0e0a355a850d0a10eaa1d646e250a198ea1d44637509d86fe1fdc3f18829259e55fc47d86590aee321cb9f4dbfa5d636fa840c56d0c4a420284cc7e33235418e27e8e7ea0072c848318b829feb158c24185169f971aec1428fca9dff13b42e84b419baa22e463b405d814e017259fd1ab0b36400a59ecb3d167e1d845a04d359a6a32c43a88ca49daf3bfc76b81ad1fe93bfe0d481a71dfd38c63ed83a685270a4c42d42239336088c7184727845e1c9a848c6333221423626486aea117422c0d3819d1fa9422e7fa8199206d42065c4825d0d5d06960d881a5206d41fe088938ca0fb1ac481a5079b04a595a808c495202141de36084b92a0a1d12832d4311bf1118623092352f39248e81b83b3221501de4918076a09738e41958e569c7b12a42f64e339c6a38bc3b48e3c9c63163473a4d339c6a34cc6b94e2d9c6238b4719445388a65ac271dd04b20ca39ba71bc0d301aa1e726d9cdb31a3a10746ac4e319c7638c471b506b903a5dda6f0cde10eae1d6463d506989e2119a833d6e11b9d129e7108e390a8e37a222ec45d094e1742832c7510eae382a6f0cc890eb637826b3c8211acd3c2671a8e071e12394a5d9c74506a21cfa57ac1d9110e0492577ce571c7209545d94aed8ec6373a575caf515d62bbca5f8aeca0c7091c6de4ac38c9a2b0a825c7530ea237ea23cc5e908f12a7e54f82c105b5412626894b6a08b195c91841b38366420c0d08f32836706940d98ee8a0871d1425c82fea0833b240d08424a07b40f40d6819d1dd140f681b81a11dfd40d63f1971ea05f60ac39f50278dee1d0280dd11922561e94892501389e23b1a73dce7b2f3639ba651cca328c12ad633087aa95272a4c54b8ab50bf22aa2802c2ff0e8539a627897088e5b5f84734872c9bf35bec3224b39967238bc3038e5e9afb11ac71c4ca3974a5eec5ce4c83904235f263ecc830eaa1d4c3a88c7c9907320c651875b1bf1320e3ab8759190534d63aa87591cdd1ca63948d349e1b3c3417182dd22993cee76282dd1a7d3c3678682d51e313b3e16e8f0e80833bec7998f3b1d9e3c8c7878f03126607cc0204c358e961d2461a4bd78d723d121efc3df07ce2f5a3bcc7790aa521de14685e285db0bb443b4feba9ee4e3c44b4fcb83b2221c9f04f59ac720b6a555c40b2a2d1d0e002874086a30d4417f42db8e821d0c04984fc830f061c5558f0f05b645620c3d16d030e453a793c0591efd0b5e69c82d71d9e0c3c7914d39a29e3e8418791648e530b6416e87289a6b34d41728d389e433c8416c82dd1e553c8678d82e522d93c5e78b83b3075e420a78bd4cd22ed3c4637288a69c370ce41a0833f23392cee6a2946095e32cec3aa8af0803f00bc00f815e9bfb49f47ce4d9985ca0b8c16e914881e703ccaf547299e4e3cbc3948f209a73458c8b891689a6b3c4478b4d1182763442699c2eb192134bec4885410d0d344e08885749a23195441087388f931acc3e44a33902218740c28a328c3318646814c97901613da62dc88f10fe56a262cc6b70ed238a42dc86e896d72dac6cd4ba9a972340a588cd870c062c420b5c679101655747be816a96d717ec6d44b638cf2202c5b1866f093e19a429d84f308ea00bc0f64b638866276a587c80b093d224e5878d968a9325a44bd95a32f025f82271c679088a265c2ab84e301d114aea6d8915112510063f687ef1b550ae615c946087b31fbc2ff946084bf386c30586091b3101e61ec8d2516c614ac20098790a9212142b081eb00f2406c335986b04be3624055801b1a6207b2295c3d918b22dac80d8ffd0a922ea420098790fc233642099005131e14ac29287610f56315c1af8bd48a5718742954c598e3a2d8a2a4cba916c610041ec98791ffa152480d8f591813104c67245499752207c1ec95b51b1230242a44ba996c61004c3c8ffd1747055c5434b6b8e9234e25b1d87907b2100462d8ffd1522406c5b34569a4fa02ac2b486ae9513346432b8b628a93518468d85fb1a39) (q (ReplayFast.packedGroup 6 0x1d4c63d402f882a00ba5aac9d31ee12d2e7308c9d15d230ba404d879301100be01788090cfa20fc1d5823729792d263a88b5115d22d525a3cb4d16962d241138b46981b38d47038cad0fca2efe2a39762976716044284b6586be31da3f8c7f1207e5182017c413005d211e736815f1e111e1e5b283dd16591c0603d8e27175a392459b813b0655140e260870c805f00bc38b8847005e1c045d9850314e61c1463b807b1afe375457487131b8d140e3808847005e2ecc36087870e263b4c03d8b3b18ee385414685029677317459d4bb386e2201c03c86c10f0e2ecc3868bbf098a130409a8f20977f01e43608c5d1da62e1c2bd854d0fde51844108bd296831d543a88bbe8e0300bc40387010c6613da380c7011c412ba635a8a87851a40d2423c84714af3f74c0449d7aaa61ae48088e7e908f211c03c49d198562d345748c20908f00bc3c388070d822ecc38684b7098252da380c8070f0e127a2edd7291c4d00be209802e8b7f11acbb0406d9a5a2142017c06d005e1f742df870100f213a4c458fe1125116fe036802f0fae16fc03c85db0fa224a403c838b0fba5c24b4181573011176e2ed85bf00f201b45a045bf8bb601b401787dd071616fcb848093108e0e2480990a68e0301b401785bf0e4501b6380828713a21c7403c806d18012746380802f07161f6cc948fe909e21cda380c02f0e020e2c1c487db00f22a04620470187160e243ed87d70fba07642468af48bb71014017449d926a26dc4cd894112da382ca65849c82bf394c73085f91c69011e410881f065e35c2017c04702be00bc2ed8701125324d46e38c011aca368c41089288e0301e43808b87026a274470a83dd13e634344108d0e93a32fe45f98bf7044e2fc2493c7590eb637b22edc723005f057c023802f0e3a024609b85db124e02e453987051b9e31dc6ec80911ba9249e09b85db00f6212c6de8db11aca368c3f295552991176e03c80b91a8a2e1c4eb813528c220841978d568af744a45e1875b1819057e0178157301200bc023815f0e3a055c03c8d450e0215ecb78920928c22084b63457b8af627cc7c7415f8e46055c710955320260a6c24481d8808f00bc49380470a4e01e44e886330cde635c2ed911902bd27465489808924f111c6ae84f6808f1c8c01780470c660cdeaac84471ad6508c19b91f88987140c60040479c4200bc33798d7008e0e943128f9503b1115622a860b0bfe2b5a22acc1f0c062b621efd34f08aa4a92048c35f0ebe1eac4c7899112f625d406e97a11a2d00be04883a7005e0f7c7ee89350986249c03c8d7f1b461c146e38929925231da493c3070ef61ab44468683009a064c0e58a1f27f2494c3dc44c3850e211c261807b2215130e261920913a1211e857884687bf1c741d3828707be249c6008a8700db376463b8dcf1aca01b46ea4927950e01e21efc02f074e0a1c0488fdd07be249c281c5031705249e03c94b509ba35144eb8cd9170e482440c9461134e208449390a316d9275e66c89d38eaa1d4c63343df98ba300403c8d45296a137440c89a7124e0f7c5a2402f874e00bc183872313ae159c30a89d33125275e1d3802f0e463be4183866f0a4e327c8829708805f0e9c0488ce513ae556433783370c861914a688633039e1a9c52b802f2e5d275ec9494b50cde0cdc27789d70f1e36ea494cd291b9e36c46b2837f0ff61acc494966698bb34546178c270bf2306a59dcc37184e2fb46078c1b0af220849a2470580f23002281cda318ee35946c98dd90fca0d7c41085e287bf2fc45ff8bf70a062eda048c3a707be1c140488e21060e09843bd87010d5a31fc34181ed111a5b4431c81af1f023174c04488d860e3d62048c3a705360a8471094830ef61ab404897070c7e2232382c66f0e3a0c1c382856719da18544e9ca57217d1c162938d4d0bb50f7e39183a713a60f7c03487051c422a1e27694b48e0b06bc5c398091f5234f43828cf116750f7e71083a713a60cdc023866f29022a1cc0485f70e0a0f7a678c8e10eaa319a4ebccf1112d274e04780290032023406680d72a760b3412e92a51fa2275c79d89d2909738ac6428753196101b61af806c8897112c42551298eaa1d4c5dc51258f720c9ca83851700b60b6a034c29b054212240344ae98ca20f621efcfa92e9234f459d88e10eaa0f7c5744e2180f260226f9ce2108d637ca461c15b1185448e1d387df050e41f2890c7870121138eaac8b0f09c61e1c5b141738b0605ccaa9974514dd44762c49714976338d432a8bb0a23719346de511980b201440f54f8790163e1a554c42b079d2a5e5548a9715260caa885d113126a34d44cd896d2215444e4108d64a2173764be98dc6a20b19a432387d5046e20fa881d0350d66373a87fcabb0d92408a023c4f70cde111c3ea8047045a191287cd8a30f3143ce3f28d9a9b7718cc8488dba9cbf3f4459042238fc6088a701c7e3276512767278e2f1c06127472f4e0b9c92389ca648e5c9afb35f470546f98c661be2834d0690065211e6e38dcf1b2636c46de88471b4543c67278e2f0bf2397a7f4c7450e7e1e3ca824ec79db232bc7634b41ae022d027bcc80b079a640c41f40019ef23fa400046d38da653ec3598e748bb7149c87884470bb6624a878c66f13fe396423a864319d333a452b50e388d2522286fc7d52fe142fe3ea91f89aff) (ReplayFast.packedGroup 6 0x57c26684d109920cdc08a415f81b20b0c6064115970e15dc1b89537055e0b2c014811514a614141ca81d304823ce43cc8e590cb210a42258b29026a057c8788b650ebe456c1718f2e88973e746318b9b28c21ce43f78e12885331745f58bbf1f3a3b745de41158aee0dc416d875d0f1a0454120842908962ca409a884b16962d9441087ab094e5512225cf9d0b4e3274642844b1961169e2d387c50fde1fb464a45a78fc2208c60f859f128231d4aa58c66885331747ce8bc3177a112c5dc411384fe223c06c82ca81731c8c017880b070a007c1e78113037206ec0a98d83066e02e414d8461053600bc40583850db21b6c4be84db019a036c7c48574817300bc00f811310160e141e781bb066e104c1b881b70372054c0ab81371f0e360c0f683cb086e02e421486ff1f1221ec3e34429805e202c1c283cb086e0c0c1b884690dae12143ef82850a0a2e1c4978a51152610a47908a0a817364a40ec8fcb01721324059811501d21e3427789e28227044c391430b911e25f2089c02f070a202c00f8d830826523414d82a10b4e35d418583cb086e54147c381ed079e1b6436d897d011a036c528988d2af22a4c3cc85d503823e0408989fa8bab2e1c54995791452024c1b885d51baa1ca450e45d5811a044ca308f3b0fde1fb461145a7b252408a23ec05b1a090c2e3918857003f103400f42ff8de23dfa0b9cf9d148d04a6c27981b1079044e4f789f513ee27c44f387ed201103261758a4c803f1b2c20680c9074a00bc0948f7d019205cc1ff801f0e2e0b2a00fc0c9005e04a44058385003e49c421c8aa8803f104c0648173005e04a4405801f0ac61c741928f2d00b24e4200fc02f070a202c064817307fe0bfc3b9812908fa007c17885c108721f6421584e0803f032400f84970c7200bc7be880b070a3cb402587d106165e741b7811309b511f6064802f10160e145eb88dc863f2fcc5fc8ad317e20c7c5a24173805e032440583850296056c2d3841308fa17847bc839502e600bc1c2880b0b061382204cae70c0631aa1e9d34f26f504a606483a5082600bc40580c9081204a442386b90baa04dc1e982bf035e18e420183710f861c02448c35f22b11f0e201804728c21f0c3f787391b2d1c066008d7f17361c04825828d16ca45621e9c3d3025200bc37b8b0e8ee700bc3b980c8908f104c1e981290812032409b837101664864c838505112218e40d78b871f3a2edc4238b9a912300bc09483d3243234f21efc04b07bd211e1f38ae687a7104c1e946b98d723c9c36e43d3805e04a4064840907fe202c1c2837105fe0f4c31c830b174234da1e9c679085634da17fc2ff24960f4a3b9c80b070a19e455443d38ee60f4a421c6bb1e4e0762094c02f019210241ff880b070a04a4165984f01c610ac1e64129819200bc4058385108604a409184e0908700bc405838530a51dce071842a8813160c204802f0192056c0a583850ee5102639184090192052c2d398f313aa4e7c6f245a78192056c0a5802f10160e144bb8ec6881300bc064815b02960e142d384090ee75d14aa98d4888131c8c0178385101603242d38f450fbd0326206841301921c5c0178ac90fb203247be880b070a3292064cac90b22327c017880b0ee6211c4cb80c9035e09841c28409108631ec017880b15921f64562838500a63942204cc7b193e1dcc4238ac5019200bc0d7828712a62b243ec884704c21dcc40588911db6102411e8439107d254e58b8ac312a52b163898996908f104c68687171a1e2b145648d0d320e1dcc017880b070a345c64f8261035e31ec1438c7f060e211c421cf81286218f40f6843910861bdc1e94847835e2e1c4a9884707ce2d1a423c1af170e5d5c6bf8701108e2d245774c9f8ee6327a68bc02f1592343c3b987d9101652341c288dd2716016c2d84d0f8e2634360178ac90fb2202c1c289971efa32966528c7a932f265c3914ca5aa5223724cbcac90fb200bc405838518f60a6c46e8ca5132604bc7bc47739592343c2098d0d088a00bc4cb8c7b15921f6468b83071a8a556433c880b070a237403a87729a8b3434562802f1a7b641c5b14d2d8fde365a68bc7131a1b2b246868d0f8b0618e2686c4131a1a31ec017880b070a0c1c4ed899330a534365648c7b005e202c3ec867908120a6c6524cf1b2521e32652c7d9070a23741c982ca8d431a842ab8437107d22469d684d111210c2e0d78261030e64cc5db9109222a0c2c88f4ac988262b240178ca518f60e1418385e119e20e547bc4cf1870a202c3ef86f1079d32965648c7b082600bc4058385060e1c8c7be952930a5327e64b802e8ee715840f587733125324673196de991f02c4b2a86ae98f752340174ac9805e0e1440587df0db25232562c41318f5254e5658ac512a62b22114c2290e4531ee206802f10160e1490c8c7b0f1e1f6446e4c7b805e202c85c467f88de18ec33f478f901662e4c5e878f2b9d00be206802e98835e6c6ea4c2faf36057a2aec77b0aba1ee25cdccad19322e6c6484c2b96ca376210ad2530429129e3f284a71d4130360a2815300652efe6218bc5305e306a526ca4d2bd52d2e6bc8d730bf235da3c6c78f0f1a03a2228c45106cd2ba649a8e05177e2d2c5748c0c8e5f25ec4c087e50f7a38d4699872e977f39747378dfb177e329260fcc1f1bce1d6c6474c1f8eaa)))) (q (q (ReplayFast.packedGroup 6 0x1c5c507893506e2007c8d58d7d1be618ccb9b94aa8453125c22b84592e1103165da8e0d1966031404c8f9a84470004cb1843d01661c3c1b8801f1f5a364c707809918ed059e10b8167074d085e1d38157101103167388cb3051a312a048c3a70002204c06280911252059e09b80010a9a5d242928c0b022b2fcc1ee8d1a81732d6c5ca8c05172202dc5c74091800210f4048807932c61c7405c40918002204c1d380c510863fac0ec8153099a132418582350e3a0bec04880eb9362199c6dd40c582b639fc27e8ec681730dc43ca801f0cc246ca04fcc1d051a324a046c25316be08f426540479ec21d245784001882a0002017c6d90fbd007e6158c008003103404f8717003e00bc08a800080732edc3a78bfc8003027c38b8413008e00bc40580b9070a000404f83071efa54a41e7808d0dde0a1c01c813500f60e5201cc93501d631440628951104a2e343f68ca280030004017801f013e02e4023830710160e147be8f871576085c2ae83a5009a494c0ea4001805e027c05c8047060e202c1c28f7d2a520f3c04686ef0002133449a8287007203ae03d8d7f13f2266c4b68dc72f36532c73a40398bee0a1c01c85630a2e143c19384dd04521d7462880c501e62e744a840c599362e946b74039aeae39143df80c519350006017801f070a202c04f8f7d008e54a41e781bb01721bbc183808d02ea07042fb8169126a0f2c7c381ed1df2541414387d12f3a1c941928abb0ef61ab4a008c7f3286157407486590c760d6c0758001141e2e1c017880b070a2cec79d8bad16e22084891400182ce2d1c69f8ec51d963f8c7f780010071059e79d8b7b16ea2dcc1138b7880732e1c5a38d3f1d8a3b2c01c8fe310b2216c9d888651d3e445c90a94431f5500060008f3b13e62dea000cde1168e00042cb8173124e2eea046c80b0cde149c27b8b6302ea33b2023c02f10160e1404f87d12f3a3df400f8f87008e0234ad8816700fe15c426d4167805e202c04f8385003e3e1c15d948d028a085c0b3833d0172055c49a84690896007c01783851f0e027c7be880b011a52340ab80b9059611a493585770576051410b8167067a04dc111801f005e0e147c3809f101652340ab80b90576051410b8167067a10a216bc41b2b9d0236017801f10160e1404f82bb291a051410b8aa3008e3e1c0b3833d02ae1f44bce83cb079e06e416b84db1d061edc04642d7803e00bca46880b070a0f3c0dc809f0576051410b8aa3008e3e1c0b3833d0172055c49a813708d2116c24b9063181a577c324850d05ae112e09a89f900f635fc878991b0bb50b5e21489f900f630045cd8d3905ae3b3a214cd6118a20afc6b742178ef643fc35682170e7d011e017880b003e027ca4683851f0e059c19e8157026e1f4405c8f7d0bee06ec1e784e12a6e56c42bb87d90ae2170421484cd0a2e143cba184dd04521d7402389f900f635fc6008b9b1b8e0a3407987391c69011e6288047171a2e745d295ab0a92269a111c9f900f635fc11187391c4d10a6bab8b87008e35fc6008b9b093a1ce41468e26808f011c35c433d8fa219bc29384f708ea071467641738fde5ae2046ca93011a05ca11ac88f050a25f20b9c18702e502e638e809f805e0cf4209802f1016007c05c844b0d96138c14383850a2a027c09b81532716163cb1c8d370aee641c0dd81b9057e0dc411a8c011e420e5661785da846b04d40238490813f112c05c802f003e08d404f80070dee07441ca95ce813f08d4017801f070a19fc7c3844b0a2a0c1c0f6880b01721b2c27183cb086e10a4c83809f0fb2130c03e84c500fe0a9cb7480290f21130e14381d504824ee479c82630222145c5c38e590cb2130c20181350bdd08d6017801f0cfe145440580b908961b2c49a84e3050e17dc26c84d30d02486448e86f10dee014cc82883b2b9e145c2018659072a2e1c0e582410bde2cec6bf8e7b15d208d22f7c5ef12b6269c34d88190f821efc3f790351c7d1a0628a84c10bee00bc1c2801f1f0e112c18381ed101602e436584e3050e0f2c21b8429320e027c3ec96e90eba20e432384dd0dfe100c3408d7f0e5e39ec4c787ab16ca3002340c4030bde269c40c87c10f7e1fbc81a8da8813f1f7c9ea864531161a2c340809f01d119fe0178385003e3e1c2258515060e07b440580b90d96138c143846900b6134425b84cd2716163c1539681079619fc3ae88390c8e137436b86ff973a03cc5d246d788060dc436b8c011afe1cbc85e8e7b131e5e1236bcd61246227446f58f208d97055c37789d72935124624886b98e7234b4a304491938a1d443a48e47092238922eacc351865169e389938a8b1f0e14a6c93d48a2b1c4c05c434d925e0d32225c02f003e104c1c280b9057652340ab81450e260dc422582c52242100c271813710161bc437b897d0fbe20ec31d808d14a215dc2c78b870a2a1324289458f95262a5c39c94610fde2a3a225c02f003e138c209948d028a055c15d880b070a0f2c69b81b9037610a4225808d15263c847ce89fc88970e1448a834d050a24ba214c2ad0cfe1e3a19bc87b0a2d02e6017801f017204564058385030a162427040b98e4602e40178385003e202c08a89932a520a8423980d902fa1cdc447858f0fbd0456017801f082602e41c28f871016523415d813702ae051408987df2d5a1b742c780b308d2) (q (ReplayFast.packedGroup 6 0x3164287cbfb07c6333a282c3c30c522a521f2c8152d4e60f4b9e83e507b1125e51883e3140511862c192cb0e11116ec9481d91e96116a1e1c0c5007211841e1871d092e1244263c49508025d245b18514895b5fd466944978072118438e849507865d24248801087cb1d34b9a43c3807260e41e188150072031423083e50e3a1814c05850f2e790f0e01c8461102a03141f2871d092a125cba484ad148a28341e18f50895b031426383e4892f0e34219948530150f9623080392e9203143f083e51b021c7424a8981002217dc40b850487cb00e4c1c8039018a118438e83e5102e17dc2c78496885f12b4217458f87c62054b538b4517e23fcc282449780720314230871d07ca18142fb84968a0b271c4b988150a0a602a24bcd03199512567b187530e92363a1f2c38d2e9200443f08e012b56269c4d28e1f07ca521420d84952e66374cc978d9087cb16941f296f881731f8405c89a710321efcbb2446180721184248803930721184200871d03b211a4ba487e11032269c46b80b9141216b2230c1d9018a125c23040b991ae02e2230c03903b211a4230858f0189118624884608b5b36bc3a98d86892f3d2c35d9929092e44722c7cf4b0d760764c9484972b4d0f0e32a946105721fb41e1457180725cc228ad4611032207c4d38cd111ae2dfc9698db88a1f3bcc33986850de9141640a8f1d2d4e141420d8c2510620f8c67f4505b02633dc15786590c1a51f46e64011902a0042230d74908c1138e9ee863b0e7d132e1f18c4c89871aecad34491b07217ecc1e4461902a60e4c1e8f1d2d8228221f2c5a507ca12420dcc62d0e3a12242d686dd02aa051c3ed87d30d7e1af4250888f246a11840dc80cd2c3512863ec8e72893b134436e4497871e21aa24ace010e921d4cb588e0889231d243a98b2488b712542408c5a88af3ebca5194b708ae3b6222ccc0507c62d62225c38f0ee110a666d83e316590feea1884e087f306140e743958fc21fac7f34389847a58da1adc23507c615ea19ec4cd21190c9626496ce846b08d462a875b19c10b0626884cd03aa3b34c9d42358ea61d54627422389ae41e20c3c82117dd02fe2768ed3017e17442a080e50cd1059e129825b058104c60bf8812822707540e8822f032503ae2768ed30ba238dc29a8a14818b00e47fe40b99f26260201cc413082a1c4c01c406d858a1dc469b981103024aaa01cc40d018a01b440a80010fc204c4a4681130e3a5ab436e847b099a132426882290072352c40e80eb0172141409a898113361a9c4e3897f0cb2401c76a85fb2dba38a46d540eb80722054000806d0262044c36e847b099a5234268822909921c740a282bb018a0e14c948c0d02ce3f2c17d80eb0269059e0af95370e8500e640a800100da04c408986dd08f61334a4684d1045222d438e96ad007203143f081671032360405c8505260104c6098871d03b2061c01c41318072088c03680c5046a04c4bf5423580da00e440a800102ce088e38e8187816e02420b3c6bb0e3a13342688371030e54dc7a482c31eb900e620688150002088c622806d018a1f8401c948d02261c74b5686dd180a15ec23d84cd09a213244d089810452387c4d388b51032306462e86a70cb2059cb708bfa82cf20540008c1d0bf630a201cc06d102a00041118c45018a1c740b380390bee5fac40882351506304a11ac2350fc2266c4bf83250c122fca192cadd159a2b6c56f80dd15a108d602386091919088e03688150002031435d81d92d5a11ec26684d1180a088ca46840d026e300c1148bf318162fd2114c277292e37dc0af92c68447031438e86bb2d5a30142bd81d900da059c46297eb10223c9ca464167902a000460141138d7e1af4a4682bb028a303408990b4807320540008c452b3e269c01c8bf31fee2d12098c8111086523205bc3e7163a2c6c05b8b1e818b103424481d900da0e145598f550dba1f4c7634091902a0004601881500020f9c591406d881a2054036804f0cc601e2036d92900f1013e027806d0002149440e80911c2a5e3c1ee81331a3634644f98a8918ae11acbee40918002149470a9879026630144f98bd317aa20743f0882911f626543f881d730d501b6036881d0fc201e40ec846901225b1c0628e0f2e920f7468c8c5701321d6c098882909ba23549f082e902020b7c18b40c580f21fac40e87e1180a60fc38e857b19b220a47f3876311f61d7444b871305d2636c5ef4091a066013a036c0010a49013e048806d018a013c0b3800132c624d45138a0f1a8e2cac1bc87dd10524b3c47d86591aca321c1fd42178c02286a0b3c06d14ad013e0368167144e03146a3800101220e2c1c487db0fae0de43ee843d32c615346d185790fca013c38e8da30fca383ccb1843d16560dc400f8ff7243a20a48aa89c711f6085c63b82e305aa3c948b3884f29ee454a10bcbed0e0a12841fc404f80022cac702884b0dba2bd48178feb08d2013c26e82170bba617c4f0421796a2303c0988bc482cf02443ed90110db9031603680011bb901b603680c50002059c2a697490a4a04542fd88c482cf27cc70a406db0f202443ee806c818b02441c5838900f221ac0ec4091812203146249808818b024462498788123000404883a70166085c0b38a271656602421e9963044624d450780c51a8e260496789c70cb238542a688330452) (ReplayFast.packedGroup 6 0x25b425c44cf8ca21d6484e44b99a46315cb338bd485eb52e431284ce83cf1b04207856b09da13a425c943f01760bd401981e70f1221ec7af4571a48e56742b2837a8ad7029c243959c899f13b42c193ef090651bc92c82390ad5118e2b384ed0a26491c50a81030679115e3ae82e90e8108ae15c822b1ffa013c1438787102a000429287eb103a61e43ab946124624824234846b17660452115c22b057332ac68c422b9ffa3efc3ab88151ffa00040278287022a1494ba4846b103a48c2027c0c5009e362c062804f0456115c15c8e191f2e205400087e11b9220744c089a71b522314c508b6b14722c6222bc22b0eb6013c0628431882631ba217c81d190510261b6855c857308ac15c804f018a20542048a391c291026062804f07872fe41f38b18857303140278815045600046e4881d17f2366c5bd8e191c2a0f9ca468b19082604dc1598c6f32ce1d6c15c422b818a013c093cb971999027e3f784ce809f013c04f8127028e28e4ba48127009e027c0a38a39291a04dc40a80010456361c6ca8c0b1b0908ae093804f013e0d4c0a3d79117e1049e04f973481730e6c81a409f824e5bc4093804f102a051c11580011472104c1a981350eae02e4462809f12a10d4e206881500020c7ea4b827706a64b1cc3e86212dee13146fb422b828e049c3ab8815063e08acc1e973d0fde17fc7c887b484571d5c09a822b01725caa18fc147024e013c40a84972e7a089cc1c85b5063908ae6658227198d051e0938757009e5cc41c28091103a23143ab87e110f225ac2fb825f045611541f38147162d08ae2c095a90b521ac442241558bfe2c520a3c3d91629049e0278147024e195c0aa97490c52325c5c24155902a02445064127809e051c093822b02aa28e440a8f1c8457049c0a3804f102a0244c07815590161692093c155028e013c3ab8815024e00041598da51a9602e2093c757102a3c74c1c849708d602e42c684912d4e049c12d867910161e3441d95cf0cee10c20d5c633192d05560a380912e61051e027814702aa28e40d5865703f73d0c56041ab809e1d5c0a3838502aa20743f0887912d607ec414889f118a17dc51c8413081206ac1158a1083572d145698099035507ee0fd8dff2b510556ba4804f028e523440e87570fc221e44b58155063e0aec0a282b30eae2314209840d070a031c4078aa308960d3419aca610bf6296a18fc31f07ce2c74c918b12863f03145fe86b5063d05560a3804f08261034a4683851056055415d8145066a1b049f8852b00da00cc2319042866b013c0a381550566104c063c81d0eae1f8443c896b018e31a45f996671b390acea4b82b306a609da0aac757009e23140a3948d081a055217ec46b0b4505562fb881513765fa20a3c7eb009e205417e842f0ae2195caa9858309522834c4c8629028e055422b94b7071a11a429596a7307a2eacad189671c3e25c42c742fd809e205419a838d085e15c432b9553078628346db82fd058636ea2b8c571085f013c19a838d0eae2054ba488c53016125c2489485083626d4093865904b610bc37a4335866a195cb548b56866b0cd42b8c04f102a602c2b885938b0622c46db45718eae23142fb87eb0fc2143c40e887912d626842c986b33236532c23485a90aee21241cd8570866b1d5c0279749118a20ac40e88150fc2602c2489839030a16fc287833509620e4c0bc987d0de9031e40e87570fc221e449e85bf018d046e405811a8a5b202c33c877b157614b22d2c58313722dba296cf7d0a5a20ea027c8150b4a3ff41ee840d147a013a2d2cffd102a1034501804f8826013a2b8d66b198d15be3ec864489c71acc4b589752dda532a0d5c1b10356080205cc46b017113861af8876892b182446242b3892a0aca17ec6c905f912a63088ba883cf006c0f3432f904a0cba225c6c508951256c4e800088c31d4cabb4055aaba01521f2c7f5106909562fe82548743203c38541e781ae079a1cbc65507410cee1a4998e8443088419d435b86be178a18ec5811022061448c856f09c212a443f42e18cb21c0a11ac397195d06e62b69920818b1c4c01c88153016031443681b8818b00e440a980b05c208d40628039092220440c284a10db90b862b881b9082e00e411a81d90e3a125440a96a7103e0b8418e87ed0a1d0b860628039102a08d438e81d9092a60e4b5381b908220b8478e82570b490b86acf88c5134e194c4bd85c11b2108d60dc841708d206e401c835b194208d42088d61102a60e4437973c846b0d6c11a8039018a186424842358e3a11a401c82350c6606e412b835b091a031430c84011032269423089450cb222fc1f28039093a074cc1c983d02d20b821adc46900722054271871d30725cf41ad864d0c0a02e211ac81504690c7618e881889c71aec0dc80c50072205438e84d1096e1324266980b30720d7427182570cb260f424881d30af205a40b942359ea265ac11a86530171138e0c298e10bda138c0bc45c19aaa319c06e8d8c8b4b2c3c4ed9893086e50d2282d5bf32061aa2230c4c930190f963ec988b111d0f0e33684ef28dd06e60dc8570846b2054cb582350ea65be20dcc3c3018a00e438e85052de206e424a85a50b5a11846b083e488c3202c78f84608b5b160430b84890b51169601c88151cd6116e008983d0bfe5cf20dcc5050786031422d81b88b1f))) (q (ReplayFast.packedGroup 6 0x496c09988110556013a04fc32f082a027c04086cd06c604d40fa860f08c642820fac09f065e0d8c09a8141082a02043f1817301c220742b0839b0852266c4b684010bf631acc808a1103ea36b2200c56118d264042008d9e88530e6c2b088930bf631a42008d9f3202259c4b48e1f12e2263c62c8d9d0e2e5e1c6d0440198d20a34231924709da3684234835f0bb6590c3ae943e87372fcc2fd8bf482e7205400080811032269c1cd84011032269c4b4808102e619545a992171422522c5bf41739032269c4b480810d9a31a4b339217142236746cf84690d8256749238173020e0deca46439b97e62d14601881d1fed05ceace894d017501b6295891500d904d60a08415070a20540008081026a20644d389a511ae387c4a2839b104e1d646348c6d18d631e4a64865b0af205cc09b923f0b960e9c120816914d10e6e40c89a701020e6c15f840192a21f8c146840d077a31821cdc8150002304ca3088c5104210345f7432f86c6027c040983d092260e43f7839b065e10a404098390fde0cbc40c89a712d21b34152881505e631345e397bb0daa532c36896a708d2143c35881eb0c661c5c082889119a50cbe40c89a712d20f8c5db87591e7e128c2ce832e873760f43f78363092220644d388d73072020440a973d0c9a53241cd840108531d64626440181020d8c2489839102a5cf432682f312a10e6e1f1839f176e0e3e3ac895086f313b492385550ba21f6492c9481047261920b9c8330cb6106cbe0817286c7250c04f42bd8b06179c15e97271162249215ec5830bce0af41c6852a85e71b34807409f81020bcc04f8415018f5d24027828713e60d8c4a880e1103a40d43598717018e36321b1d749009e0a1c4f987e306c6038440e92311c3a0db42fd846b1b0d0db65ba8c691b0a5e342f1436386c6013a04fc2f3102a60f4194809f30710d8e143895085e73f7404086cd054a1dd40274141902a00040a0427b901e21fc1e583cd058a314a11fc67910161a82113c5a91eae16c2040c413010105aec0d95330f710206b98801708260202070c8150002352a040d83d044e12440b58717307a089c248816b307215e43f784970102205440c85f1134e0ca47268f1d103a029c11f80e1082e0bca070ce4d0ac2203c07095b304f50bce40a8f1d103a20644d68853307217c419489a70fc61b342ea96a70d6a1824bdd899d0736113c008427b814e39342b0880f01c20f341e5817d0dee17b2070c41b1386262c32c875d285a642407082f3258d08fe3f187dd06f21f6c43f899d095611dc35a846709d65a9a053c0a7090e07aa0b5d8390af21fbc04088150d9a1c8c2b6863302d63c74acf85f1134a0ca44a28cdf17922e2432c89c324e6096c20d875d0f2e1ee41b584e482d7020436688150c661c8c0b5852d0652236cb5342278b26020440a86cd0e4661a420797df2cd6255c027825304b6122cb3182a904f209d454f8d4c8103104c040415593260f3a054c45507ce055458b4081902a602c00b827b0e2e2054040822709ea169413d87a1075260f4b9e9839080215e43268819134e26944d788d7128a2584a6480a91e3a196c939869b0d32172c9a0819701fa677c2a840a984f6020411388150ac660e4b9e864d307a15e42d284011032269c46b859f08d202a424b823f2d4e1d2c28a423f9efa202c178877b047e2ab43638439324e0db46c184e70a2248d2040c27b092e1c5c40a862d04f60d8c4e0848324de158c9cc8ff50faa1f749e880a309b602041e683cf072660f4b9e8401083617fc40c89a51c3e20cc78e8f872c1622821b1c775009e0a1c40a841708520ca4c1e973d0eae17fc4a8427b88265cc436688150e4609ec25886210b12638213dc4130d9a205430c866912861c8c20b840f0cce169440a983d2e7a60e43f78819134e235c2b5962f06c61454225838f04f626fa257c4af01d119a630c8417009d199e60983e30d1d17562ea83e319f5186630c8413026a2054143983d2e7a60e43f7864d1032269c46b84170ad6254230cc6cd102a1c8c4a185930826089a30bc80f1a6e0f2c386818125fd089e40a83292e7a089cc1c46098ea21d8471845fd81c603943cf45ef83023d322f6c6c70065179e2c184e91162249451645598bce42cca32423f8ef65504178883b047e15622eec4391cb505e622081788bb736743c08d96865f51844a8839f065d1396c4584e501d115ae15f87510bb6334a1b1c2bf026a20644d78961134e235c4b489a928c20d8c28a882108d217745158cc309d22a642b58591006510ce21996708bbb0e7c6ac8d5b2992355a2edcb811b5e3f4c6d045c184ae4e0a052c0a52d25144e276866d0ce2144c05080e916ba1f6427e81e324b11176255845c895f1c8c25784da8b6b1334b8945a59a2a0f8c671458f89925c5a115c815045614940008ffc8b1b13b47d740b9817255fa267c759150d08ae698822a89730b64a63444f96c21954675422b845612e403c84ed099e113c7d7946f08d217dc32c959f24e6269c3ae89691da61ac4b2e8cd8899f01e425c87eb103a08ac40a8e0f19b2045432a875128c217ec2a694a10b12657cab594808973362403c822b09da634c40e88151c1e118c25c83dd16d260745fd8bf7099e2eda25cc815045601e42318e0f0972194468f44b998ae1d64115807909da634c40e87e31336) (q (ReplayFast.packedGroup 6 0x1f44204404f813a105c04e840f01725cf400c8b830ca2139400c80b917060274b9e9741009e046c00b983a823735941be8da2809f006405c82e7013a5d045c18f1d2e7a046c3ab8329002e160c027411b8ca2207425c409d8172006466a809d08220b9c14883150172027400c8c772fc60854b538f7d0ef63b44405883b023605340a184f10c7621fc28d42158172006460082151ac9046e7be880b02350a4605c8f1d05ce00641488455103a006405c8c770eb25f8c81a86b30e2e373a148c0b91e3a0c54b9e809d003231dcbf1925b02a260ec32d84cb0fea20743ac87e32a7a0aac09992cf128e11a42fb841b0f2e16ba10ad90105d6259c52688f10eba0b5c9ec411b8ef60bc441d8ed10872157431f93190429027600c80b918ee5f8cb9e82e717061944bcd96a70832027408d8f1c813b5cf45c186510eb2207414882ab095602721bec37d072d013e276804f24b2634c3ed87d307f50b9e05c801919aa11cc20b82e68997193c6f8832888e70b9c239840f09951396b5384e3ae825e6a265c0b9003237643a8911301720064ba0809c88e702e4b9e80191bb20b9c207801901722e0c88986510ea211cc14784b9815248c4255c137203911ce05c801918010b9e05c801919aa11cc05c80190d9a34d415297e306e2007c6ec8e9b08aa02e4b9e87e32f3648c4a5596a708d2150c2a392470651027603d995d0151010e4c788bb06be1bb43d7831b00860274433876d05cd0e5e2fc839688e702e436683150b261c8a235c9432e010c5605c980a85e71d5c18a42918eb20a4205cc8052ae202e209ec413085502e617980b9027a11cc598846b099511ce20b82be88d72ccc05c8651027a105c2558b4487c317e460e4155870a055423940b9900a55f405c431588d6113a17bc75107c102e605c82f3882604f205cc4e7027a1b3439084cb13d2279405c8315198e0bcc27292292ae617dc2078cc905ee2bdc6608cc5104216d412a84aa85e70f8438c82f287c31fcc3b184e313221eac16f84b8862b04f42738bc701731c8436689e9062a0f8458995730e322c542078b1b0af22c343fc882101710c565f984cb100a1c844f286cd13d2206cab985f70e322fd42888579081e0bdc28a8ca7062a1acc56d451590422fac8588be48a23279436689e909961f8c272881d1302271c5fa977f17f513ae3f987f51845139660197fb19ad0bce58d83e1199d097e5f9864d17ed04f6402957d05e6139c38c872104be04f2215c385082a10ac1d38301860e0636c2989932a520f34071818c84bf201440d87210bee187c20a840d057e1b34850825f060236746d58b7d1abe15e468843018d66532c81a896f104225046ab8d592b0a2db212fc6cd21421034586882104bd04f638c89e506e2132c36682a509d648a409e830109ca0f841af8cc70c0e4562275c61f0bee132c4f286cd13d20dc415284d909d613941af8e9b1e16097c1f081a9198e3324326832a84bf1f8c7b4922f04bd13ae5e38bf315a62fec5fa864d29fa5bacb3744e7900a18ac40d430195a62b9c58d8301164504f65db8c0315a62f1c5f98759103a04f2272ccef1899132e5fb8ccb07c22c5a255cac107c22d5a0c3c81d030d0bce255841505e512ae143880505e60e14a46881b2ae618ac38c842b87fe05be0b7984f2d9a614a0b7c3cd079605bc21544a9895201ae6cc806b1e0d12a616f82d505c63c4a229c4530c19125692c9481286208e4afd83cc87130e44c434029a82a0e2401442fda1760bf2245c7e30ca616fa23bd2772816220c55344678fc61d441144455a236368a227c7e3246221e41cf896b127a1b3a219c81d269510a67328594880320743b1954c873b196c2e940b98d6602e2114c7f90ec608a21c7c579073a0caa1b1d2df1fe10c5681a839f0e7108a632d906a81770c54699846b1c0e260c6b4409f901610ca040c1811ca9013ea408ed3017649647428239130900a62c18df880331b3440a8081009e00a400c8027013e0a9c114980b06a75064a464291903a031a114d553009d05ce3f192dc82670a4415597bd0151031e14880a98fc6261a027c081013e04cc048835303f6013c1f38bb70eb202a45f98655092902a6099809f0152031c0408133009e0f9c5db875906a6027c0fd80a901221fac40e881500022fd430194610cae051c2c182f517fa438c5d5404f813e04cc1a981fb0152024440e838501022b9c5698759051a013c0638b130caa40d435895a6818f559c0a58228809f0204573875903f602443f58815009e031cbf48172809f2b9c569828d0eb220741c286cd06c617dc02783071c224e2cc2987d5291249bc234904516210d8e5738ad30fd6567c90b89a7163a25a412f8583101e377a12fcae715a6599c58d40a9813e04cc048881d010202a41a981fb06c6269cacf838f04be2b9c58b8ad30b021d64328828d206a1ac4c25438f87ce182c5fb43638fc60d8c1f38bb71e0a2fda1b1c7e315ce3c1458b40a9813e04cc048881d01021f8c054959f134e26bc4b0835303f60d8c3ac99252f8e2fda1b1cc6b18da085c5734353882a04ca027d4b9009d0cbe69b812330a50aae3ac95428453559c47e86110952509c3dd867a82675cc404fc13306a6027a0fad6f7098a08a2099c09f14661b34040809f026660e440a973d0c9a1814179838f026b132c5db4133a7de) (ReplayFast.packedGroup 6 0x4eac16d405989fa54dc7a48745058613bc6dd402b809e1054015806b101e00a40278385081a1624335986b28620e842fa402b809e10540278413017200640278001013a5dcc035880f00520e143668c7713f200ac0648dd5051a368c02c830730a601d49c5805303d623246c94059803202e402780012ee61b344fc80c91b4631dc1468dd5101e0e14206948d026e083c16380c70036014402c90ab0fbe15dc0f58a2705fa364a064cae104762d42063c04f291a203c17f402b80520274035880f009e0e14366840d154600ac1d2830730a601d4487402b870a5234225802b14dd02760278413009e0e14035880f0d8223742069219204d01ae014806b037204ca035c04f082a00a404e80c7009e104c36680190172013c3918c77081a0e94600828d01920ffc081806b00b2014433a828e8207606c1658347312d03262068d4c818f013c209801901720274014804f070a0004366840d074a046c60080c708560ffc3e98f4900d6006c025814d0f6e12a2035c019017231dc146804f00020d4c09183c924ee616c952806a818f02e4027800100520274206811b070a052c0ad84fd018e15b40a640c7803202e40278001081a0e9408d814b18ee1f8c600828d165654dc3a083d30f664204312937b12ae040c2828d931d92410417285e315950276014804f070a02e400080190d9a10341d38413050e31dc1838759018e03246ea990112d2263c12a809d051e159c0a6827302d505360a6827901c61792147cdd5144e5e6a12acdd9003e2ad2064cc4b187e310c5f68769019108ee61382551835031e05c804f08260e141d386cd060e10340148001018e10ac3e9872304760074139888d0efe15b413cc14d258e61f4355423b860e3d242b6987106421d043be8477029b0f441e4822f0ce21aaa063c04f070a0e9c3668413013b027413c827321be63ea04ec2a700b659aa014c04f082600a2036cd6513063752014c0290e2e02e4027809d082a006403680c7050e0004206807b0555031e143841500020e14366840d02ae031c0a1c47d0285031eb3d82aa80db02e4027809d0002103418f80b9009e027420a8019147201eca468145026e00042068b2b057600a41c28c0118ee1d6414680c72f36203c036852b1baa303422f8778813b013c20a823b102202e40278001070a006404e828f00f610343518b2b18ee1d640a642ab965631dc3ac9102851f1b34377409d81720064014823b1022013c1c2840d291a0274147807b07fe300463b828d2f3637543bc98570dfa492c1e5409d809e523409b80b9003200042068b2b055601ec6008c770eb20a3481a87cb0d660272155c0b90032013c000840d1656523411d8811070a1b340a5858102b656a428d86b113f2300463b828d2cf640d211dc04f082a02e4027800100321f8c63b875905562cac11d42ab881a013a11dcb211b7a37746d890032cf61804b924029809e105402784130052013c11d83a50172013c08d802904760e1414782ab017200640278371070a34dcb1e84a918010aae1c286f12b4d0a3e0a588c28477006405c86cd1a6a20440278001070a103459597b900f605362c491228287203c48e828f079500a60278415009e104c0278143074a02e400c86cd1a6a007c1b88143026600a44078287009e00041c2840d1656053493b828f009a0a4469b823b0882098c1ab81d50c5a140c03d907c85230b1c1e0987a851f49dc40783072716245469b86170476110413183570a0613140ea414d809e0e1420680b900321b3400f8371028604cc014880f060e0a1c15883cb03024e2c163807500a61bf437b83370aa65c046204029901e1b3418380b90032013c1c2826130a6001c9c58057081a486401483c11cbd00a60278385081a203c05c800100320f34a1880290c7206bc6b2919321ca0fd48d8414386e2006405c801f009e00041c2840d291a04cc0a1814d042b051415d806d06990536a46800104d20dec20d8137081a0e14130802b041e48641e082c5029a29bc0258639035e267c7ce8aea841f203c197414d870a00ac40782c514de0bfa0a1c80f009e523405c8019070a0f2c1e682c50246050c15d834c82870e1440783cd2b7e0f2c162802b14de18e40d79003223d04ce05c811b8d9a1c8a063c7e3206a21e43e586b3127a38bc87885a0813b2ce439c8e2e809f02e400c8a81062a013c0d5809c815302cc0ea409d803202e466a80b9013a3c7420b80b90032013c18a95d31bb21d443198257103a1b3415297e318ee0dc400f915930d2368c0548599067a455a054c0c70b360aaa04ec315009e18cc04e801901722e0c78e881d0236368c32a82f30652158405380a91bb25f7c38b8cdf0482096c099874b2d4e059c3dc992706d61564107987d00e21cfa099c655027e1f8c227882908d2227c0a140a98caa04fc40e80b900321d44ba080a88237006405c8b831e3a207402787e302363764b35895708d20ca43ab86570e2e48c4c8d828f187d046e02783150c66006405c8b83103a1d444a183290cae046c05497bd2465046e05c80192e81027600c80b9009e0c543198c770eb22e0c78e881d013a1d6478e881d12ae046c09941438402025433a411b8cae0ca204ecda3027e1954063404f8172006466a809d082e02e4173809d009e046cb53973d00322e0c32884e28237202c17884391efa))))) (q (q (q (ReplayFast.packedGroup 6 0x215440c8137134a073c4a2816930fe172a054c06d014a02740218633026a12b43aa88150152325c78e40a98172124422c88c4814b0274021806d0032049c2b085c119c9027e3148f4f0bd212042d44073885a24e2036c043013a06ac021806d0c3628ccc05406d80da01cc021809d314a574c63b801f1bb21d5404f986906525acc6d186530e26629478e881d2ba6376405286591fbe0d72052c81d1302271c833409f80860274c528c7700da574c6ec87551e3a36c43fa801f0ac20d740528f1d0cb2144cb5387610f56490c417409d8136010a036c04300da06ac4059571301501b6039871300e61c7403980430136027c0c28811094216b430e98a51e3a0dc400f8dd900da02746fb81cf009660040b2409f808601cc04d98a5013e1c7478e881d170631dc1b8801f1bb21d54054854319ca0ca4b2a80990cae3a1ca5540a998ee37643aa801f06e23c744828b8319ca0ca404c86570c6650b405486591d0e2bb4835409f80e6010c04d98a50e3a3c741b8801f1bb2339404ecc770eaa090440e8b8301620ca404c86571d0e26dc2f1889d04020e7c66a409bafae602a039c0430032177cc528dc68087006402181270e3a010c04e980b0032049c02c973d017660e43268135095a1d54b9e983d0bfe1fbc40c89a711ae026c504846901e60f6400c812710423fb466086bb03b201cc04f40f38bfe1fbc40c89a711ae1f841f18fd3077a2d142088be28177010c04e980b01730064c578126813704d4256875508b50166310806d04fa0312021c09d0032371c38e809d0086602c00c8dc70b5a5acc63b806d06521d6c02c8621030a5cf400f8dd90a8e026c07994aa80e71c4c05c406d890a1c4c40881850c42128413e86dc8087027400c8dc700b21c740214059ae7a602c02c864d10da368a021c09d18ee37641b8801f2e7a01ccb598da300860ca466a85470eaa60ec2fc84331e3a202c0368ea509a63a8a036c5f90a8e1d54230899b0cb2214c3d6875d1075010e6d196b318ee37643aa801f0032371cb9e83a90e26121402180bb19aa00646e38c77307617e4208813f1afe20a419588d5073e01b209fc6bb03b213b47f440bb890a368c63b8dd90eaa0dc400f973d19aa2e0cc1d813f0af217e439c881f1d1a15c4b53404398ee37643aa980b032a5cf40218f1c80e7027463b8dd90eaa0dc400f80191b8e5cf4c05886d0c5a01cc5c18329015202642a38e871d1252aa054c84f016202a2039c62d10da12244ea89c10e26384498a8073044e14243e3405988d601ea021d6b30176010c6838cf304523402021c905103a26dc4d0894b1c3e010c73b8e391cae2ca41c7865b0b2a1b849324043903a266c4298043193201647274043903a08a46548e2f21e20a2c2bc832b027e010a05dcc47184e30fc05d8bce841f08a46ec416b9cfa60b40b58e78837b1aec3a1416b8d6e238a0b3c2c5125d053643e81968267014c67a411b8032371a079cb2b2ee60e34261409d813a5e8c00c811b01e61c7cbd8411b80321c7c6da40f38e3e027400c8133173203cc15287a106e2053400c86370235053600c8bf88267027400c813312861dd46f741338c5e006407982a50f420dc45fc811b999a372463787e7051620741af8719130252ac8ac84bb1b81040e3aa95452f09031e32d80c681e71e8485040c78d325304b7040bb8fce08a205cc2731e91027638f80190bbd010e4c0882919ba2354021402180420b5469f405b8fce2f2a02cc35f2ef9013e23f849310fd00ae5eb86dc80531f943f38ce6803300a405c8019150100a6027802900560acc027841300b200ac014804f0172006402d8717013a007c0009773050e10541c2840d018e2a4451386cd13f21f8c4cd88d124625e6c05d8cac818f1b34183880f0c664244be7856127721a9c50a85170c76121c438409d8e2e1b3440783850d821f7c20690770c7613bc3198dbb0d4e0b1c3c5968a80b702e4027802b00b20e14000840d042a523202cc04f0826016402783a500b2013c20a802901721b34391805b312e0c9c063405b8d9a016477c80b9009e0004014802b060e103402d80190e4601ac04e80e7096627e45958415050e1d741ab9811079262643d886332fbe06f4b8484db09ba11a40798bb12461031e36680b9009e0004014802b00b20c1c206805b00321c8c035809d01ce038c4fc8b2b082a3be414387e3312e4a84c0898992e121374279867508d21b4c4b3896d12f2266c5d8872d28aa38ccc168655175d027604e98970bfa1e7c22085410a6a0f2435581750d4d01ae139810280b7013c20680590056105401480b90002006402d813300d6038c3bf9897254201c4c30406b80021054206805b0642031c3e9806b0e81031e1c2988302a9016e59582870d9a09cc9c589931e92040c02d87d90d621f4c69a85af206a12545134059805600a405c804f00021b34206948d0826016439180c701c6046cbef856d036e17ca08dc2c30205031e04e98970f3e150429a8f5a813b494cbef40598056013ca468145081a105401480b900b21f5404e8e692e1213bc60682fb1b750276027802b013a0aeca46814509fa0e143a2828527a2221c834409d809e00ac15d948d028a13f401480b9000254dc7a482db05860014035c1672fbd0166a468145057610341c2800100b20f2c1e782692b7e06040dd86af2556) (q (ReplayFast.packedGroup 6 0x38470e881d06da17ec6358b7706b6361a048cd6728c101c60a081870af60e6ca30405d850e029202cc04700220e1401983a705420a6c035805900e21c741c283a7081a000420980bb0122017424280b680bb2074bf4814700ba026c3a9875b07ce2bca05dc2870db6029405bc1eb0ac204cc35740718bd216aa02cc047002200cc03580710e3a016204acc0f0eb6032202cc5f700b21f4c1c283a705420a6c1438413081a000436d84d3012a145c04d80a501225d241f388c513a62c7a052cc771656007c6c98da30fca178c5c1409580020a1c04a813301561aac0698659200a02940489273016e02c661e87612db9029663b801f14e60954466831a8137061c2bd805d019101c60238011070a00cc1d382a1053611e202ec1fb1ade195c0a34047802210340358001008e017403887d501360e141d3840d039e074450f80071ad90176008803300d600040238385074e0a6c206805d027e004403887d500d60004023840d013706048324071802200cc0238385074e0a8414d815502fa0c2a034c14128c1011e008838500660e9c150829b081a01ac000841300d201643f487d3035e18e438e83710136011c1e4841b24ee4a94790803500e1011e0038f49006a360402382bf28c22c8204dc371035e18e41309415078e0afc04d8f21275a3e040fd8b82813730045ff8bb7030e1d546b74059870a0e9c36c805880e364cc5718ad515b2129456b4059870a0e9c02c818c80d30e1403483a680b323744c9805880d71c7c019c011082600cc0088071000200640358137013600640388dc6811b00645d28dc71b9236a46058d9a80d70064008807118de00cc0528001070a10341d3842f0162371c0a08b6b16f6366c32a946118a21d6c2318d8a806702940088071000200cc2068a3902ae104c058862900d66264c6f9811011a15b42f240b1860e0064637842f1b8e2dec6da8dc91b5219442ff8c810cb60f643ae924118a21d6c2a191251b15026e5bd8dc91b52026c6cd40a580e21c8a051cb6b1b8d02766108b4d187230dc60a809b8caa302a038c011166600ce00c803300870f0c6e34033870a201409e803302de052cc29827f14ee1f7a019c385074e104c18040118086105c04d801100860064c52809d0e26005c008809b0c66325c008809b314a028c194807103121fe40218019013a3c74063813501621d4c05d96b30066194c052876308020b8483540a58022026cc5280430032027405d8329018e04d40c482410066194cb598753103a02942008b2f105213fc5c1995d2ea102ee07980bb2911031e008809b314a006438e809c8163004404d98a500e2062405183291e3a11a400c809d091204d4052c7530066194c2bc96b3103a2cbc43c893d32ba168a051c011013662943198019013a158424287c7192e004404d98a50032027402184850e3a07ac051888109ba15840588659014a50b2058cf1d026a0624b7089c712f6565c0e596a6814b004404d98a500320274021871d1e3a04d40c486332826029436e800706460f2420d88bd112e5a9c3a49286814b1f4c250409d824e371a04dc09b002101f6246847b014a21aa03dc26f0672173a008c011082e010a008c0b10e3a0042038d83d1b61004602180b100221afc14c80f30e261c7c24e8489090a1324b9e980b026a0ca41608547136622bc19695370429013e87c88e6802302c43898010806760e46d1401182f202c40088811030a614431084a10fba0e44c70831d098a2cd40e8401182f202c438f8189026a5cf402181ab2d6601ec01981bf0022202c207804f06521d4c2a380711b0601f46488e6309ae01ecb598f21013a1aec59a81d503a23ce483f409dad4e2fac04e407d8a8e1d4c75d918511c252ac16c8c0080e35cf409a83290a8e06246d382cb30365a9c73196a2809f010c0bc80b10e3e06ac0df8011081e202cb9e813500f6031c019812900e201f402740719016360c2ee87c70aca21ec131843703aa01c459a41bfae7a1694ca58db0802302c438f81891e3a06ac0218011037e1aec05f8328806705e4058871f035601ec09a973d008617dc06382011016103c1078d830066136409a83290a8e010c20785f72d66062426984c1042a0a7c36c822720d2131a113c5470ea641a4b538d7f013908560628f0d180100ce02180332d6e013e274804e841f0804094c80b02510806058871f035617dc0c48f1d037e080419441bf826a5cf43a9854729ea06fa100c0b100861c7c0d5801103971aec05f40119e3a01ec0c481352d4e1d2400881bf80f65accb9e820f1b61031e38f818908f61234242804f0652202c3a985471e3a53d40638db0835736dc0bc41898a1e373a09ac4ad1bb1017650f81bf059635b2027c87f026900ce02786bd09421b640be81c103760174019404f88fe013c249813482f3602c38f80b082371f6435e811a827f4e540e5407b8cce01ea09ac03302fa360cc2783cc8237204443f8f47006502960c480a505a20b2a079c6bf05321b7205dc7d92d6a17a2058c019024e02c205cc81d07b232042ff87a3248102c608d8019100a55f42ef40a9872605e2052c811071102763af954c80db1fcc29b405994821f7a021c01900da02740218059024d010e021801900da1c74093404380da60f43f78019024e02740218633014a5cd4054886d04ae60e424886530af2) (ReplayFast.packedGroup 6 0x105401c81fb845638520f0d4f7018e072cb9d81c9081a0b948c991b1271e1bc4cb191c90a4a0f7403c882d1a161d1c8e383f50c7e43920e5c1f5039607820fad66503d7200440d41e183c21c640f582df271e4724063887323621c8438f81f51a5634846938d23105a1daa0fac1eb05be21cc8d882cf01c60b3401683b120ea064c401966083d7001c0639159271e458438c887322ba135c390915f0f4a5b5c6938ddb19a610742068d6283c33cac16f81d91e1d072e17282e3039645640ecc7192cbd072e38c96648393103421e40c7a452031a0dfc163037b584457b41b18cde127c1ab883e835f1d8c3b08c3a8323017c93f89bc81eb017c07a927f032106ae39d921a832f10340b04191807a26f20c6c73702c9062620a840d03d90616454824c83071f8c3a889a083030afc20a8183000a060208ac0050229060e0c195e304bd060e326825f07aa331a0c0c9eb1a3505f63a488e282f320743f184e0813b1ac404e416f800a3852035c06b030505ae39080d882bf18c448441558cb65c3c2ca414796022bf42a38b0880531f8c014414381124fea0a0cd3520d504f647483ba826b1d8c3fb8e1f12e25ac41d786ea8253055ca5797aa824f459c16e8f2482371d54bc241198c460fe2087c29d007103ce002843c81d71d64bc240e1800a3ff206cc0052e75035e26a8c5e81a303d49a140cd8bf236fa064c005018f0004b9d40bb8176065405fc005101102ee1208195000a06c40d380bf254a012c84580bb201502fe0ce8005018e06549d680d1021602fc05d904d1eca41b418882df0c6264cc20b8bb6818f065402692a501a2136405fc195000a06740d881a721064efc80540bb8c3e02de0c8818f01a2500a059c411060502a640e8394814b1044c2c40a386c65b8204fc0bf01d502763aa809b8206115c90a4095a8da13da022c5790fe6193432d85f90b2a10a4bed89c71392273446b894912c253242e3869b008a065c24d8a62812712c440685728123034c068843a811f21f448885c50a5245e4b07408d807a4cb4c8c80f5221901d603a8ae6810308c4119969680d3038c034407d9b420d7c634407586be2c7a038c8ad20d901ae50c827080d303441ba405d97ea016680a8dae809f039c9ac4047995e5cba021c26501c6009a019c7e30fca3052013c10f06e90066439917524a900465ea816d17e900160028011004e0064aa394970002046200cc011004e1054002840d003200ccc528a6d3252104c5288a8119ca28945d19749066a01a2019c011004e00ccbd180008067001400c80330e2629b2019c00501b6035c3438027023203640668093011e56c4c08864a804f001400c8a6d0e3e125c5404011800a05e400889df15020f9c5014011804e1c440084027870a0014008992901b6036406b80cd004e56c41e881190002202c91485e10e360f3c2eb804e8023001400c8a6c800b010c389800500220e14021858b0066525c13b82c52a8e30342068001074e001c1484043800a004402180471a86272ca4b8277030a1afc161840d0dba551c00092c709a20722023c01100860014023871d00b9011e023805700b1017600880050086104c1b88047081a105401c805d000231dc00f8e6b07fe01f40ec86dd060a19843ca811b22b64654028830f1f69017638f804280b30a6c08d84de808f0e141d3829b0542046c0f04043800a00440218d431396525c13b803105861034a469547000261f431081f48087011c00c87210085011e00280332a8e1c8a019c019008655cc002c0330e2e0012019c0050e260014008805d0022104c008804700b2055c09b8415000a0e1400c837100660274046863300d634dc5d0807480d700440a2800502a60b141a640598022001402c805d8e32000202cc011070a104c1d38047082a0064019805900ba01ac038863306e201345fc807581463c82038c04700221054019805900ba00141c2806b101e0f2c2068d370302110407383570c660e9cb0b927702d224d400c8413085e0dc477c83072bce24549ea80ab111a5aecb4585770806126425b84c50a2e1a9c5c584f30cb226044a3807117f22dac3948e6c80e33c842e48c2080d7004402384150066016402e838508260e9c1838005101e0b1c00380750bde42443198707095d017600c8413081a10bc5d28dc71bd64284034405980220e1420983a7060e10340238005101e016431498df0d8601d425b861680b30044023841508260e141d3840d02860012023c019008600ce38c8005802210540088005074a011a015c45d20d10016023801100d600040198413070a103401c805900ba00ac513807102a6051438e8633111e0dc400f884b0dba1274192847b067a020432c81b701521f7c3f48c01095254dc0af81bd000a1984754906b02d501c60158001081a00e4595841307fe2f5c63b86dd0e3a127404a833d06e20fc416584a880bb011c008803308260164059806b0002103401c8b2b2e0200ac63b8c0100ba054c0a2888f0dba1c7424e847b09920dc400f884b094e12a44cd8d652a6e057c4688ec9037a3754171898280bb04dc5eb81af1b46364c36e875b174d00ae51c8489005501660088033008e01640a98145111e5ab202ccbd72d59011e008806b000200cc2098385081a0e9c143829b0542011c02c809f18121c7402e87e102825d240388b550122))) (q (ReplayFast.packedGroup 6 0xe2020c0c7081a009c6458035007e3ccc89381ad0072053c569403f818e10340138c8b006a001c9a78931224e3c5c05d8acf029e00e601a80c7081a009c645803900823cca01cc035000e031c2068027191645dc031803923620ccc07b8049224e2f546018a01168a2b4c78b83b502ae50c45f990ef0caa0864068885910be21844b188a511be093c1b4865f0a8a48b201cc027006a001c01f9299007100fe0378035000e031c2068027191645dc1cc9127009600fc40a98791c1e074ca18954880af20540fd403f804e031c2068c8b006a0e640039177224e012c7dd80ed10be23bc01f8f1707d500fe0638c8b006a3eeca189549007e4c3ca52830926224f92025c3272e8645741848aab1725012607b83332532508c841939d21dd010601a8007126200e678b8bd4804f00d400380391e42010402492991e2e1054013814502a6012c029c41306e1012e51e87211a5201e411584fd1c2a61840879252804f00e40038f210082012420a80bf07e21c840134041800e00d401c8041081a031c120804b029e052405f801502c652940c7404b84823c84144804b1e360b8c0d6914f002a0c9c0e98fa1286207cc867404b85aa0ebc16e8d0b1e1e541c79183f51df650c40b181d315f500e609b840d073200d400380c7269e24c40258f17146e34ac51d805302164a940ca814f02ae2d9c68d803922ee449c84182d504364574a838327098a135c9bc8fbb23a6476c70d80ef00ad00e6025805302164a940a78035000e24c478b8a3b018e34ac2068d0b269e107c2108039221e0b5426284d109ae4de48849137226244f48a28327089224cc27d4039800e012c029810b254a053c01c807301de03f426b91851f8a0b54193915e80e7103401a800712623c5c68580c71a56108420f804b02164a940ab8d1b029e2d9c0ca8a3b146e04dc1cc80570216134426b937923d24614788920280af14744b192db00ae23ac96b83e909a2302c4a7908e807324c403980fd0072131484a4073898a135c8f94039881a00d400389311e2e342c0638d2b0842107c025805302164a940ab8d1b029e2d9c0a28195147628dc09b839900ae01cc01c87650ede349c38b98cc807300d40038f171a362d9c0638d2b147a04dc1cc80ab07d2205411592731816385432c854d007238f40c640ab91d623b443e88a302ee05541274073832a148428f927307d234a4475871910fa348ca17817700e6047a029c035000e24c478b8a3b018e34ac51b840d1a164d3c09b839909ae014c20f8421015645b48c2910f20ba03fc0ce8afb029e055c5b38d1b00ae14742629180815728ec51b813707320b6488f90752386067407e8afb082a055c5b38d1b00ae147426291bc80af06749608963181623ac1f44053a2ee0b648d84049a21e0b747814041a2ee0b74799403f806a031c70799632a9100d6063843d081a031c21e80d90e42104401a80c714ca0364b868007007e24c438c93cf0082015c024876301560f546914041818e2994003805317f61d8c8c490a507662f5201fc041006a031c53280d9087a0fbc00380fb01e2600c02981cf2c460d3c1a48719007e1d8c5fd40f181b200d407d800701e2012207dc0c72e1a1c649e740f180ae031c53280d90ec602ac1ea97ae8157031c53280570ec6036438c8cce80af5b5c669403fa31245148d491c9007e03ec137884f06122302029d6d7179900fe8c49145203e3f348d491c903ee00fc078404980920d24b224049a3120b648e44041818e059401a80c72e1a042411884430692012406c80410e3e0a940554049809201341968f9d00832edc62683d518ad00d606c80c7087a001c020834f06923c8401a980300ae014c0ae801b03135294089415d82ba031c0b2c40f08790576020834f0692001c790803500ae0a8c5db80aba76e3e72029c053081e0a8c6fe8bb680af001c02083491e42600c07180d9294a595a029c05700a20cb40d140358082038c063801d005a02ac0ca818b006a014c0ae40ab805a0074003804106923c8407180c701b210f4bf2970d15a602ac0898053103605943ea87d30b520be436d840f054902aea5280d880a7104421e4041818e110cb11823103a606fa003c041000e1c644394007808207d400394f7018e014c055840d1916072a055c053008207d400394f7018e29940559837176e206c400938f059a478455681af0e4230f2055c007018e322c055818883473e745db40ab80a601040fa800729ee10442078bb7003a3e74055881b01a62004167418980821c64166405383b20106b9d8413018e001ca7b973b03921034645804124f246c4b2f9199176e0c347dd80530b4d0106063800729ee5cec0e4840d191602fc0ca9755082a083c70780411e66068c9818347005a104cb05931124a60624aa441a38076466413691b1306e0a4c0d14041ae76031c00394f7039210346458041039760dc80c4041868e042c209836e800f53dc06381cb2e760724206800724f24c0c1a3820f005a0b8c209960b26220dbc99192530312042c0204007818e072cb9d81c9081a001cb2f820f05c60b7c1004007818e072cb9d81c9081a078410082df000e083eb9d80c722ba083ccb180391c29001ea7b80c703965cec0e4840d146a001c1aa8f3332c6642403c420f882a457411599628403031cb9d81c9081a3cac8d8800732c6) (q (ReplayFast.packedGroup 6 0x3cf2006c4f503de0fbc2d995271d0a018434385390a7a01940f9850708d203d4453800d28723cda032c065015a50c487d8d7b21e902b684d8d7b212501962de92b721ea045c0f6406189ea08e411e8065205a0184ca392b703fe003c08e8099109901960f781f103e608847ed80ad1ed5017e02284f50ea6151c05c87670eca1a242d987f50cb6194402487a11056017ca9380d1048e0924121806501861a1c7558239047a107474a82211d21019629c853d1d6e3ac40458065089a0bb2068c5b310561a2402f804509ea1e84a9387530a8e02e43b287630fea196c32880491d2e5ff429c853d1d6e0344758405f808a13d43a9854701721d9c3b287630d1216cc3fa865b0ca201243d08ebd00be3a6468985310a5e3acc75c80d1889a4d9cc2e405f8d12091c124824300be14c42978eb31d721134045836680bf15d4a90810d020e3a9c7408e8b00be4ff442e95cc8173196c3fa924480931e8441587250ec241ac02495271a5e3afa024cec10f363af2022c04501ba058c05c87a10ca207bc1f7865b0fea20ac40e868909d242a406887e30ea20584967906b07ca256c20d8761042e01240a08b1d166234920a0cb3d1aa60af400d827a8093194406e80d10ea21f8c1f2865b0fea41ac3b0881d02c2256c10b8a750092367a068c0dd02ca03446e186510cb61fd43a4876121e641aa068c0dd02ca058c05c81411cda3f244e68961042e250c59b404581a2011405c8dcf028356940b140d1808a29c406e81650ca2196c3fa81411c46034473341418f42194432d87f5105620743f1875102c241ac1f2895b1c5a085c02440dd808a05940b1865101ba1e84415881d0b661a2417a837908d237046ce87512dc9037638c8163008a02e46e781650f4219440f7865b0fea4fc441589d905ea079c3ae8935028101160b281630ca21d8cbbf8467138e273447988d712c2011406e882b05ea366a06ed77f138e235c479865108ce1d8c4e68961008a25ec0b286df02c602e43d081ef07de196c41585b30f2a059c3a480dd2c0208a476084e9281a3ad424d8523124224342368eaf090600a42098c8882cf3894ad28e6c82cb1c7c0b240d18e921d84068416582c61c4c24286cd01721e8441585b30d12373c3b1977f138e273447988d712c201140b283790f29059638980b91b9e5dfc4e68961042e271c4e4897511e600140b298db05d2225c0b38e352f42306a0b3c0ef202d059658598af1a81058e0b3816302ca19441f7881d000a5fe441989c702c21c646fa41678e3e059605c816502c65da20b2c0b91516194440e87a11bf638ec3f1846702c20f946e7895b1a76085c59380490b2637a205cc6510cb602e20b1c6510ec65dfc23389c71392273447988d7135225840b18217008a05945938dfb315e37a20b2c65108ce1c7c6c540458ca2196c2fc8579008a1684550869a82c71fd42ff881882c31f8c9de40ed8c4e52cc2c180ed0b19031e00280c682bb0014c014057800a015a0aac00505710526002854c828700147074129800a297208fc00514c9042e002852482130014b0840fb800a5d52028c0510ad103de30d80f18c6a629435782230d5102ae11e8192814f04e4328892a812b18bca51406797ee0014af18d1e80ab1f9c023c755136d0096317812880170154be8802520421e4c33783b9088a556400591f9046e011a005c00b00aa103c2c88589004a2e7c40395590ac2029cc49861502ea03c2005c0552fa2009481087930cde0ee42229559001610d4023c557008d002e00597d10002106202ac025088a19bc2378475077208dcaac90210f265f4438380478156624a005c02520421e4caac891b00161f7402a400b80ce009440395590822246c5cf866f012a011c11f850b0015011e04a8025123619bc2378807008d02560128807082219bc04a864680cf5f440008025204203dc033840502c2160c379406781f60014337802508de201c48d80670fba158402340fb81ee001433797d100020094403946f0c8e05840f281de81ef00943198b9e80cf5f44000802520421e4c337846f07722e7c403955923f208dc1d5855728f6019a078c1671105025600281de804b02540128631088d025601280f7088d019eb97824b0c5215f202ac3310e0d009600295590cde057c04a8067004a019c0788094804b08c400085270cde127c3ea864323f2009421d80e7017e009402a825719d103c6aac87830157385c05f4067812a19bc41f88410faa1e0c3c291f90156019a04ac0950cde03c4b4b872281ef18cc05f40f18cde03c412d810881e308c4aac866f01ee008c1ab88370a7603c421d40f78cde03da078d67d0df2097204ac71d0cde03c404a86470c8608b43ea883f075606c424f837703ca4f843cc863313fd03c633780f101ef239c06440f18e3a19bc29d80f10f3203dc07d81099ff218c405f40ffac22600c1ed8cb481f755643378067004623948fc40f784b6094c67840f18cde628c06440ef8c5618b405f40ed84164962046c859011903463f2906a818b00149cb40ab84b602fa039c157017d01be0028d2880c7450c725404b800a346a024c7f50cb615e42fc881d0fca5c941958433136e41ac967821d01fa252c2908343328e172a020c005037900fe2908142807319f4b4b40358cc60312013c40d006a031c0138c8b007e010494c81b3082a) (ReplayFast.packedGroup 6 0x3e9c21390b900f65a5c92a863d249a049203dc085011602247d38427000a0dda032c69314cd018655c969f1579016e20b805a80bf3e8c7e786e51f81016e20a805b0e3218c4390805f00c21aa4040820b047201ec26b806480f704ac03d40818c621aa4208871900c6084c05794a90036019411e807bb0da1caa032c1cd2c8e2772031ca71010e02140448f75084e4864b288f731f0a1b9425e8f7a80c3156c0418721010e021404486a50422081c128815f1f063dd4213834f11ea3ddcb8c8f8480bf10445388087010a022435786a71712096410882071eea109c4c292191f0a3dcc3728f7b30da4f4202dc5610b8601144ee400b950a002c533404b81c2001420a822a808f04d44c64045800a065407f40438d66133a01ec655020500de40e81350305004e3f1805a80030004be880012f46000438c801280332c7c1ed8d2680270004002806500be1ffc00c80612ae6018c31584cd09b206040468013006e00fc021803d07da3b7a01ec03f0d2600f201fc03f05b20b74773403f9dc60b94828403d81fa011454d98eb007e012c023905720aa3b8c82f851d05c606b441c90473232414c01e885d043a65d48274047869603f40228001153663ac3ff82dd05aa3bb477a8ee10a3a20e401e8ee914a6011c772404ba0c20b7477b403f81fa09040228001153663ac3ae88e70096415477182e3035a411cc8c803d10b221748278907007e119457c863f20b1012e07e824105ba0b541a08eeb1dda3b8422486e5007a4be45388ee51226229c48f8ac708ca18fc777404786e20874392830900f5010e0228042807b1034a83403780be01940028061000201143158181011a004c01b8b13007a2c0c5848b05028e104c57288b921622c1a01ec0012ae60edc1d68b15007a2c6458d8045008e2c7a01ec8210079011e3a885792afd00f62068b0c806f000431585f707b6012c0cc819d07b600dca64803d07b6104c62b403d91ae256c49f885312da0114000803d02365e5434d403d9a9e599c6a8403b9042011a01bc3db000255cc68e4013800255cc56980110bee000400c87ff008a55cc031862b099a134c54d84d931d62b4c01b8ee31dd63bb40098137081a3f44040803b0cb20eaa01dc1a70bee1a6c4ae894900762f7c6118c170b2e1ff201dcef5026e3f442fb86e50dce3bdc15b8077075e2f6c5ec85970b95004e022800115361ffcab980631dda00647718bff0a8a152c56998eb105600ec12082450d26066c01e8a01002500f61a0833f007a3bda009d37d01961b944808ef7002600f69ee8ee8807700043ff957300c62b4c0da8edf111202044b2869b0cb2403201bc04517fe151c56981ad0352068404c80371d1e41541a2803d0892216c1b9890b077e11c42bc87510e7100de569804517fe0004ab9803712d2235c06e803b330a102c0474037808a2ffc2a2854b15a600044ad869b0cb25a5c05690391fae020419d906f0666025c8148087044a292c01b93291ecd02b64ad869b131e152c7f185450a8e0d1401e844910b2216c1b98907121619741df84712aae1d4449f87ab12fe0ccc7f28a4b140e491c50b4099808a2ffc2a2854b15a6000454d957320ae42247ec903b068a00f442c885b1156023c4ad869b0cb25a5c19d907106662a748158097a846080c0cb408f873225a446b80dd04d6545c20682951c86030a046c00100be0114030862b0302136426984cd000a1ffcab980631536006403285f7015a1964b4b88e70eba02345ff8ad303b604dc047869f2b2a0674778408f92b6257c46b885301ea1ea4a648751184102360678097067602640688f1922fe45f482d81ad011e0232068c2dd1de23cdc1d9819d0b8a2bfa056c00100be0114030862b0302136426984cd000a1ffcab980631536006403285f7015a033c5ff8ad303b61a6409b895b12be235c429840d018603d4a6480d1184630840cf8e430826491c5e040f597b2305c60a8c1102da1d4407a87a881bb0374aab8c1729fa305207ad05b0dca424a06ecc2329fa3082068d4c91846301c3e48c2081872f9ca648be88173104c5a040ad808a000400280190ffe55cc031805f09a61364029809681333c0416e910c812f3ca48b5907305ba06845694065800a5eca030c71f0001017e914800080931f8c87940458e420002007d5e5074d0036328865b0fea20ac40e85b30d121e8402284f50ea6151c02480b90ec61d943b3805f08c24b3c1de89a1136e0f9434e86010842251c478889d125a0924a2c800d001e075c1f981f30442030c459857709ba192a007c65b0ca201143a985470d1216cc3fa84f5009202e43b28767103a017c23092cf07ca1a743008421134223c44db892d0492516441587a10ec622740068061077a251c0f783ef001e22cc28381ff09ba03d445399470b9a03442bb94310c95003e32d8651008a1d4c2a386890b661fd427a804901721d943b3881d00be118496783e50d3a180421089a111e226dc496824928b220ac3d08763113a003403083bd128e21e40f783ef012e02644348191001e019405680c30b6e0344a188efd097e43da068d097097e3bd2061c5cd08a22122056c81d0cb61d9c3b187f50f9e0e042e688a706ca099a032c57f07060482030c1ef07de018404c81f3220250c484f800f90ea4adc463800f023a0bbc1fe406189ea141c7e380f52872)))) (q (q (ReplayFast.packedGroup 6 0x226c468802314f200e401d82df063100ee0058a2300f629fa01cc02314f2002c5118a7f010a022403d8316804728040058a23010a02243aa835f062d000e500800913ba017c0058a2314fe000c04380850caa04ec0ff8899127a561452f861b04c2299c12386070e42187c53c837106be447a004c039145e00240118a3a8073002451d808700022a1401c889511e22654031403980be021c042803914ce00ec09b815703fe195452c403b9402002451d8a7f2fb2200453882b50fae0004542800b0006021420683a7087a0184b2f8f9f026603da01cc001150a29fc0048a3b00be021c04280890ca207f40ff8241026e103421e8a4f00c2636c47d89cf1066262452f86590d221a4c40185890c4617ac8ed84bf03a9002602f800b144629fc0438085314a299c328800903fa07fc12081370232297c01c805b000210345008a85149e20740068a790e2a1c6c538804314d500e653f805f010e0214c528a670ca200240ff81370129002653f98a514ce017c44c893d00122a140008501145e551c52c96c514bd002644d897f113224f444f805f14fe629453386510016288c40e803914ea0024517808114fe2cc452c87e51136234444e805f314a299c328800b14460214044840d291a293c143803b063229e403dc75900f5002644d88d1113a002c5118a7f010a02240044081826e29fcc528a6701062cc41c28153028a296427e94c92b4e297a02dc003010e02144f68a2f12aa2962005c00b081e293a005c05b14fe000c0438085001627b45428651000228bca2f88f9113a25540ff80a714b204dc04a89dc80c71034527405b80c6016a03dc71b14d5018e209840f002e29fc0018087010a27b45178a4f14be517c47c88fb113a273c4aa80a7135629644ee8b311475016e02d8a7f0006021c04289ed14ce103c2098a4f145e517c47c889d12aa2964a5980ed026e295432b81fe80b729d402d840f2e36022c04488f712fe517439a8a7114fe1c44535405f800627b202dc413145d01563908a7e800729fc02d84110005008e1ea8a00801322dc535871b00aa29e2001c0050006008c0438a4f150a299c51d841d132a23ec4e7898913561964c108a5e8007021c001865900be00145278a3b132a4c2c4d1400380462a145278023000600240028089087a28ec20e919a8073022c044874f0e661ef4414400380be018c001807b00720824004820500460224002843d2222400421e8089034e277431191990d22299a03dc00900be008c042808900c603cc7d2406380c2001451d4061883a293a02fc023150900260018023082e021490c81ab2e06002405980e303c619041408803100a20040c993d114e2083402f80612e323e7c3728fb680c33ef47e18f6d0b8a36ca004c003041a105c0d5800900c21c840428fcf1f8e29e43d283711f65018600484170356023420b9219010a1c6425e805f14e1002620b80030046018403187210e321cf40d58ed314e21904533873d1cc605c440180090ec62a12031c72100c6018420b800306e2008c5339703010a01ec3498a790f4a081c7c5407b810a5c647dc4063841a000a030c003041a000c01c8085082e299c0d58061040e3e62030c1ab010a1a4430f8fcc8073008c5338a850cb6297a004cabf0cb62a92001c417007206ac20b80392432008c043808500c602cc05280d30c8a52f42c18719030229c49e8807b0102000c03086e500123dca040d8632432021c86990e92186299c52f82d30cb62882030c2ad30c6486404380030dca433486390c90f4a20b43dc8abe80070c1414182ad010e022c04280891ef643ac001882d0dba018203dd10721a21b9487b40638072105c04380850e7a018c7c19107011a4404040810506c2439a031c06300f50236390891680c7105c39089170e32018a03dc02300f6021c002843d1476293c542841d21d902063dc9871263101ee01c873d082e299c04380850d2601ec53c87b930e24c649298f6e80f7151c032ced314a900e6043808921b6019401c856f0e8100e6044808721ba008c01c8ab7155e1d843b48ab10e2a29c201cc087011223fc20b800900724362032c0870112436c47f8087011208448568a670d2643643d8891680731a4c10890ac8047105c0f780b5018202f40418087011220ac00087ff00f65a3c04080392d2e239c04688ff21b600140488023215a019400490d90d2619946658a4312b20f5c0c2406591fe021c044877b122e019486c408d8e7642e201cc08100f6105c3ff808d011e495401c8099000a025a04cc089010e23fc00082f10422245c85690d9144629e45278a67145e1d5434a9462812f000411a875d010e022474988ff010618ec3419771014214341098d091116087c2d78a7127a243140c090d50dc629e40be8a74807300e4047c67d0102105c03d808d10720014044808721ba0fdc862871914e24f4437290d4811b1ffc85c873b24aa18ecc5c408180f618fcb4b98a3046e001421d407b882e01ec1068081082e1ffc043808b0112435c85c834f1da2022c043808921ae105c040924b04ea430414187ff217201ec00088390ef643f41088105216e438404380891446293c5338a2f06261a34a314081882e01ec3ff80870116022492a808121ae486485c8351249a432c1788275020a430487082d31401020620b820d00f71ffc04580850112) (q (ReplayFast.packedGroup 6 0xf40e884c503ba186c26880251e2e008c59f80711b2d008e010803b05b201642de90528007000c01d934f004500f601d84d9004500be00483dd007200ec0308da300060084002802f1e2e00f49a784d1081a104ccb18371003e2cfa01ec03b0047014c011402f89b21034209806e800700e400180bf00331c7c38c8018800700bc0108039007600241ee813f00061c7c38980d91bb237745c18dcf0826055c40e82b50ec60dc463b801f1b463a7401e4003804204fc09b800907ba00fc06c81571b46010c0e98f17098a000a021c00907ba00e46ee80d9000a18cc3108dbd02921034cb194be800700bc00483dd007e2e0c010813f01b2055c6d1865502a62a040a2803b0e4624546e387e30072377440e8dd90ea217dc0e984d109ae000c720875d0826103402f4003804200240ee802f07ba2e0c6d186551b8e1f8c01d8dd90072377417b87f70ea229ec0a485bd0b72000c1d792ce8007000c82d905320aa40c428e84230eed00fe01780390076016c38c8065007e33346e28dc11b9200943b1881d0092366c32a8103086100fe01c802f0e32019401d805b007e334c6ed8dcd004a20746d086550826010c63a403f80121c6401c803f0252374415a841300c7008401c803b00120dc463c835f20a20ec48b3403f8fc600e4017871900ca016c40e82f7199e00946ce8655007e31c41af828d11b2133c04e8062807f0bdc02d8413199d00be01080390076016c01f871f0e32006409f814f19a600bc66b4019807600241ed800500320204591403f817e03640a7813e80470084004803f07660ec40364021804600e401d800907b60014010801916461c7c38c808196320bdc58d402180aa104c010407b9206376a036cf1505ca459a032c03b17022e145bd82f716f9008602a802100760dc40028931074a12a2031c03b1b96370c6e982f71bad008601d8063004600843e9871901050086011802100ca18dc002818880d331b425a8c7480cb018c02a802300760dc40348ef9000a1034a9d8021274a070426b804d295e2214a1087df2862213c40180f101560192034c3a709521f5c0e0881a80cb00e400480651f1a47745bc4065800a0ebc69f828880c71c7c011c05502d200e401d800907ba008c6e782b50ff637646ee807b00c9008e00483dd0076008c6ec405f8206642c632402380720154030802100120f746ee802300c6060400483dd1b7a368c3f2881d150202fc00281530376009c48a85f91b621c4c7208dc70eba1d44081990b2455008e00483dd00aa00ec5408023017e008400280631262054c48a806900be01b4206806e80db00241ee8a81052e25f2034c0bf029e0014498803b070e0e8ca1884a900d261ac0c94063807200241ee800500aa1034cb18415082650c45c1806f274a213c7c6402380421f54011880d000a53440c9823d0c89008e00483dd0076376400483dd0072377402a803b0e4600241ee80231b9e0ad42098005082a1fa40b4881d0ec601ec031840d1ae6035c5b887e50079018e3b1951100da27243e6813c80ab00e401d800907ba016c66a8cd319ae1c7c38c802f999a0bdc667402182d200e400483dd07b6016c096812f024600bc1d38af702fe00840318cd519ae330466497d92f56107402a8cca80c7002402d803900760202010c063024604b401783a7025600ec02d800508220dc45ab84a9274a213c01040638012016c091812d005e0e9c0b480390076103c031808181020362031c12b025a00241ed805b024600bc1d38af702fe05ec0978062810755f43914063807237e4bec80d8805f04bc096801b005a05a400483db00b6018c207841315ee0aa40bf802f0012016c01c803b000a0204389881281031fa44008cd3199e335c66082b500f73fec1bf841d19f1018ea268307081a018c38f806f80760dc401c800907ba0014cb1801f024d018e097812d060e1b643ef8039000a018c03f871f017d018ea7f871f0e2604c202ac93b198d00ee02a800907ba1c8405f80631522368c206800907ba0154000872100de05246b2837f1bba1fdc40e871d1b8e15e42098c77051a1c5c01d8dce80df06e40314065881a3592031c0550e4200241ee8061030200046ee881d0e3a371c38b8dcf0086104c63b40619fba02fa02bc0010391015600483dd00b61c8466a400980121c7402a806f000a012c690400980aa0184004841502850026031805500de1f840308001000a07bc08580791a4e015c40e80350d76043c1438c570eaa0d6c0aa848f16ce0022031c0bf00ab0014030800100a9018602d8005008a2bdc0708cbd0e3218dc0638cb90e4232fc65d82f70e3e32da02fc0530951016e07d805b245218dc084405b87aa001402acd2b0e32348c00287210e3e349c17b8d20808300040b5403b8eb205ca01cc001008a032491486370081008eaa984890072056c0a58023111e161439b86dc807312246f18ab280471224005c851017d00261af809a8007000c0028a3b07ba2802001c00300aa29e2001ca7f00061c7c53540038012277402f8003027228bc0008a850116022401188cb12f21cc453a88d51332233c4b5800b14461d54500828d0da203ac0bc86b10eba0192001c00314b2017c53f8087010a00e4533862700aa29e401188d3113a07e40ff82410cae55bc52a40399402017c0058a23010e0214044865103fe) (ReplayFast.packedGroup 6 0x2b4c0118017004d012679a8f250f4a3cc200bc00300222b4c0118019001a00042fb8049009a034c0718017082a098c8ee84d703a5013601581eb059d0126015800300222b4c0118049003200340008c310e421c645ff82cf185a45d406980e30ec644ac025c41504c50126015800d004a000c00c8241009600ac013c637000d008e015800300222b4c00c802300a200ac013824100060044569802500320034025402780560064008800315a6009401180270092304402680518c6e420a026c0191faa17dc2cd81d109a241ea024c02b00020064008800315a60094011804d008624ec00440438006300a013c02b009a008c00c9037000600445698025001a00040a781c51e72287c01397fd0086421402483e11851012601580010cb61c8438c8bff0f3a01246d5404d800600345fb40498ec6561a011c0230056000c0088ad3004a0064006800107320904024804d009717dc0e7813700962fda026c04d0055012e0288009297e00ea024c00317b62f745f0804917b223ac0a694be804700ac006800300222b4c01281810032000402580230056012c026c00300222b4c31b8f16809700ac20a800300222b4c0128019001a010c491802b001a000c0088ad3004a010c1d9801900023ce450f97fd147e16ec61487210e322ffc3ce8dab0ec645ea021cbdb17ba17e45ec402397ba2f6ca628be08023000c00881950032003402180bb004640da021c019001a065481e8023882a098200cc005008500362068005004600ac002804b001a5f64400965f082a1fa43ea8635004a186c390871f00320154026807f09a2135c07886a71712622c336841301d24ee41b8963906b2145c3ae800318fa00040198c0519fa300a02ac02b001a1c7c015861b0c6a00140258413060e0e9408940518002300a006c00500020724002802b0096186c006805100a7014c05b8a051dad01468c3805080a701dca80908a80a318c401381b3269e0692025c02b0c36000420686311036498c21e87d7074e010c025800300a201040d98ad280a300ac318841324c61034000843d0e42010c1b8881b0fae0e9c001841500a203dc0db8bb71f6248645ea83c501be0c447cf80c51ec9012e01583df038603da021c40d004700040114041831e461c1c583a6807f1c7c015401d887a010a00bc0e324b9002e02d871d00161c5c02d400ba4da184c02f815900a605bc02a86b3005e005c025803f003a207453e926d0b02002a01fc61300be0564936816f00aa1acc01780170096016c0208581007e002e234800a807f014c701881d007d016e2c0800500b65ee4309809302ae017e93680d880b749b473587228087008c8ee8066803b000400e8042800f0014003404980060122028c051191d016641580b080a7016c0a186570652014c02c858300e65fc202dc02f00b3002432a8142806b13ac67e402b800600d200ec02b003901560158dce80a700acb3d404b8056283a024c02b07d5010e0158cb2807f00ac6ee4035980200ae40a80d9007e0014025881502de02fc00180010216050c015871d17fe2e8c08a8655081a322c01a875501521d8c3898bfa806b010c0018bb68057001403c804b102a05bc01a829b0542000435d9929017e01247a0814500550126025881502de1c740008005007e205403c804b02de1aec0248713013d01260028815017e012c0b78079006a010c01f8143081a00040018c8b10ae0604085881d050e1f840aa857b01521d7444b82e902022eda015c47b0e3a00aa021c04b102a05bc08780d8807f1054070403d8732047a01dc00317e900e60018bf6805f03bca5c40238006322a010c4690145007e0018bfe803b0004625828d1ce10056001815c801b000c569400997e6000e002800329ee015401081c9081a00ec00483dd082600343ee87d714920054ae5400d80aa104c0018005001a0b3400483dd007653dc01081c9081a0b2400ac35532121c646ec8ddd32c6359463b94cf1ba9003602a8413000a000ca7b8021081a008c00483dd04e60e9c00a8157001a0ec4cb18ec332ca551c6d9801d084a06ec0db800701ee033200ec05508261054001800506f6034c38c82ce801b000c139803900aa104c20a8021000a0724011803b00120f74017800d2abe0dec06982cf0e32007c203400d80aa00840028003039209cc0178413002a00b400e841529ee1034157803b00120f7463b8c7918ea31845a9954718d6003463697d9271e1bec16d98ef08a631ca01cc055082600540ab84150042001400181c9004653dc01d800907ba4d3c0e3884f1262001c01c84250762557c017403998ee31d407b84b518d900be0118005000653dc8c682df22a10056002800329ee015401081c9081a008c01d800907b60054573807522aa46341719561275a3c92011c0550076014a010c00907ba0f6c02d800115ee031c31b8cd4800701540018019800a015a001c00907ba016c0018cd50e3200e4004805b0006335c01d8cd307ba335466782f70e3e3332001c039005e006420980230006008401e81d109a200bc012840d00123c5c01d837100d200fc02182d9076641b2021c37122ce3ffc8b9859b00f900fe0108039007600241d783b100f60d7c8284023881a00bc01c803b00120014bec88010e3e104c01183af09f2633403d82f700c5008e01d8003005e104c1b880210012))) (q (ReplayFast.packedGroup 5 0x602003c001002a00e43e987d5004e00440018bff00861d8c063803d000e00fc02687510026003440e802b04ae00743538659105e028c83589c708d216a4004800b1fee3bfc2a48b4e803b000400a80390faa010c40e85430ac2163c005954c80331acc3a88763073a174c03386e90cb225d44c896f28023000c5fd400b80020054001803d180a095c0154007881e001c00b804e800f031c0018c8b2e1a039401e803b000e14fc2a0853b00d65344bb7864a800f031c0018c8b01ca000400a8043007a009c00680070f72135c2af80112cad001e063800319165c3407280e701b6000401e803b0086009c003800b0e0e14cc29880670cb6478c5fd400b80062ffc0638c8b01ca000401e803b001600740b48ba1274a5dbc98280190b56002200ec003018e322cb86803d0076010c013800d003a1314011401d801e000c0638c8b00025c3401e803b008620740338833138e004400e901b0a7a1a5c34a80711d5a1e9a008c043000200f401d80670cb6039406a80150482098c0088009030217e4a61400b801e000c5ff80c719160004b8680e5007a00ec00a8045004e010cb2b804901f24d0c43189370016074401280670082284c0044025807a00ec21f80238cda01aa005c001002a039401e96570006031c64585190076010ca68976f001600242ec8a130a9e13d4329803509de1922003c025002e001401e8043018e0b348ba8aad081e008c8ba803110e6000c01d800700b2322c84385bd23ad0096012801a806f000c5ea803717f501360018bf880971acc40e8981080242644b9854308d24094a744043818e010a023c65b17ed00c616682cf00623d4a020d7ff02a23ce2005c00b0e4d00d65ff804300b22a3401a402b81e200aa01ed4a5005500e6bec802a80675af4015402d8c6e00aa012c8010055006e40d802a802300ac317800b02a207a4bd6858709a2044a007c02b002218dc0074019823e24ec033400f805648a400b8003000a1c640078bfb17aa2ffc38f876317f21d4402340178e4200aa008c0010029003e000803d17a100363f987f51b550006002802b001e000c000954715a500060158001081a10f4007800b000600640068195001200e430384153082098430f9126801f015c01580030032003400880170c6e0094007823d045e47745fb400f80561c7c008819327ca00b400d838b001d009626b802b002e1c8400086370082075409b800d0a86000c5ff8025081a061c38f80330302104c05c8879295624f4bbd805d29922fca020c011001a08bc088804a804f1c640154023859e0b34071802d0325005e008800300322b4c8c380530081004601580030022) (q (ReplayFast.packedGroup 3 0x132400d87d529121584004800b0009002600b801e800b001c01f80010006132400d87d5291200a400280170ac231f426b802700860044025804c800f005c013800e8007009c002803d0086000400b8019003600fc3ea800d103a000c00a8bb7002201345ff80130b820074003848b00121a9c2d48659004100763b18755000600cc017865900125b84051906b0b3a19544e384a31685006600b800f801e00f40218001000600ec008806717fe151c003802f007e0604233804c800f000c5f84005800a005c0008027002200f401d8003008600345ff803f009a1d4400c8499000e011c94780a30a8611a426d80372092) (ReplayFast.packedGroup 0 0x18001005a0052001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41822 : (runProg 6 (evenMask 217) (s41822,get4 s41822 0) p41822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h94 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s41822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3046 121),Z7109,(R u1 Z4 1)⟩,⟨(R Z678 u30 30),(R (R (R Z4139 u32 32) u84 84) u96 96),Z7843,(R Z678 u30 30)⟩,⟨(R u94 Z1476 94),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2249,Z5744,Z2249,Z2249⟩⟩,⟨⟨(R Z188 u84 84),Z3425,Z7260,(R Z188 u84 84)⟩,⟨(R u65 Z854 65),(R (R Z4464 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5264,Z1746,Z1746⟩,⟨(R u109 Z2441 109),Z6017,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u71 Z361 71),Z3610,Z7389,(R u71 Z361 71)⟩,⟨Z1072,Z4806,Z1072,Z1072⟩,⟨Z1945,Z5410,Z1945,Z1945⟩,⟨Z2652,Z6788,Z2652,Z2652⟩⟩,⟨⟨Z525,Z3818,Z7614,Z525⟩,⟨(R u57 Z1253 57),(R (R Z4988 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2112 121),Z5583,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2856,Z6928,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 (R u57 Z3131 57) 62),Z7173,(R u65 Z25 65)⟩,⟨(R u7 Z716 7),(R Z4187 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1569,(R Z5159 u84 84),Z1569,Z1569⟩,⟨(R u100 Z2277 100),Z5772,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z288,Z3469,Z7286,Z288⟩,⟨Z910,Z4602,Z910,Z910⟩,⟨(R Z1789 u36 36),Z5299,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2485,Z6513,Z2485,Z2485⟩⟩,⟨⟨Z410,Z3665,Z7441,Z410⟩,⟨(R u94 Z1107 94),(R (R Z4836 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1987 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6818,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u28 Z554 28),Z3839,Z7666,(R u28 Z554 28)⟩,⟨(R Z1313 u30 30),Z5019,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2159,(R (R Z5614 u32 32) u96 96),Z2159,Z2159⟩,⟨Z2878,Z6967,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3261 u125 125) u128 128),Z7198,(R u1 Z41 1)⟩,⟨Z758,Z4334,Z758,Z758⟩,⟨(R Z1603 u96 96),(R Z5187 u84 84),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u109 Z2339 109),Z5799,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u7 Z310 7),Z3519,Z7314,(R u7 Z310 7)⟩,⟨Z943,(R (R Z4738 u32 32) u96 96),Z943,Z943⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5327 u32 32) u96 96),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2544 121),Z6705,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z462,Z3713,Z7482,Z462⟩,⟨(R u7 Z1148 7),Z4903,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5471,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6884,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z581,Z3879,Z7717,Z581⟩,⟨Z1384,(R Z5069 u84 84),Z1384,Z1384⟩,⟨Z2204,(R (R Z5638 u32 32) u96 96),Z2204,Z2204⟩,⟨(R u57 Z2939 57),Z7019,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3357,Z7226,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z807 u96 96),(R (R Z4436 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1701 65),(R (R Z5222 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2422 u45 45),Z5848,(R Z2422 u45 45),(R Z2422 u45 45)⟩⟩,⟨⟨(R u71 Z329 71),Z3564,Z7347,(R u71 Z329 71)⟩,⟨Z982,(R Z4766 u84 84),Z982,Z982⟩,⟨Z1894,Z5370,Z1894,Z1894⟩,⟨Z2625,Z6750,Z2625,Z2625⟩⟩,⟨⟨Z489,Z3762,Z7563,Z489⟩,⟨Z1201,Z4949,Z1201,Z1201⟩,⟨(R u100 Z2067 100),(R (R Z5517 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2827,Z6905,Z2827,Z2827⟩⟩,⟨⟨Z631,Z4014,Z7793,Z631⟩,⟨(R u28 Z1408 28),(R Z5101 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2230,Z5711,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7052,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3056 121),Z7138,(R u1 Z12 1)⟩,⟨Z683,(R Z4150 u84 84),Z683,Z683⟩,⟨Z1490,(R Z5141 u84 84),Z1490,Z1490⟩,⟨Z2258,Z5749,Z2258,Z2258⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3439,Z7265,(R u7 (R u1 Z206 1) 7)⟩,⟨Z866,Z4540,Z866,Z866⟩,⟨(R u100 Z1752 100),Z5271,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2454,Z6059,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z365 71),Z3632,Z7407,(R u71 Z365 71)⟩,⟨Z1076,Z4810,Z1076,Z1076⟩,⟨Z1951,Z5417,Z1951,Z1951⟩,⟨Z2658,Z6794,Z2658,Z2658⟩⟩,⟨⟨Z535,Z3824,Z7629,Z535⟩,⟨(R u121 Z1270 121),Z5005,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5601 u32 32) u96 96),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2863,Z6933,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7180,(R u65 Z29 65)⟩,⟨(R u7 Z723 7),Z4244,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1576 u32 32),(R Z5164 u84 84),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2281,Z5778,Z2281,Z2281⟩⟩,⟨⟨Z293,Z3475,Z7293,Z293⟩,⟨(R Z914 u84 84),Z4616,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1793 100),Z5305,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6529,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3674,Z7458,(R u65 Z422 65)⟩,⟨(R u94 Z1116 94),Z4859,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1995 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z6834,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z560 28),Z3860,Z7684,(R u28 Z560 28)⟩,⟨Z1341,Z5038,Z1341,Z1341⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5619 u32 32) u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6978,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z7203,(R u65 Z62 65)⟩,⟨Z773,Z4350,Z773,Z773⟩,⟨(R u1 Z1663 1),(R Z5191 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5805,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3525,Z7323,(R u7 Z316 7)⟩,⟨(R Z964 u84 84),Z4748,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5343 u32 32) u96 96),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2551 121),Z6717,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z472,Z3719,Z7490,Z472⟩,⟨(R u71 Z1163 71),(R Z4911 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,Z5488,Z2046,Z2046⟩,⟨(R u62 Z2774 62),Z6888,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z590,Z3883,Z7729,Z590⟩,⟨(R Z1388 u92 92),(R Z5078 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2211,(R (R Z5642 u32 32) u96 96),Z2211,Z2211⟩,⟨(R u57 Z2944 57),Z7030,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,Z7233,(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,(R (R Z4446 u32 32) u96 96),Z811,Z811⟩,⟨Z1712,(R (R Z5237 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2427 u45 45),Z5855,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u71 Z333 71),Z3575,Z7352,(R u71 Z333 71)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨(R u109 Z1902 109),Z5377,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2634 u52 52),Z6755,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z493,Z3776,Z7582,Z493⟩,⟨(R Z1207 u32 32),Z4959,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2071,Z5540,Z2071,Z2071⟩,⟨Z2836,Z6911,Z2836,Z2836⟩⟩,⟨⟨(R u109 Z641 109),Z4062,Z7808,(R u109 Z641 109)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5106 u84 84),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2235,Z5715,Z2235,Z2235⟩,⟨Z3018,Z7060,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3060 121),Z7153,(R u1 Z16 1)⟩,⟨(R u94 Z692 94),(R Z4166 u84 84),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5148 u84 84),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2269,Z5755,Z2269,Z2269⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3447,Z7271,(R u71 (R u65 Z232 65) 71)⟩,⟨Z882,Z4562,Z882,Z882⟩,⟨Z1756,Z5275,Z1756,Z1756⟩,⟨Z2461,Z6213,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z369 71),Z3642,Z7425,(R u71 Z369 71)⟩,⟨Z1088,(R (R Z4827 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1973 u118 118),Z5424,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2694 116),Z6806,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z544,Z3828,Z7638,Z544⟩,⟨(R u121 Z1277 121),Z5009,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5605 u32 32) u96 96),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2868,Z6939,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3233 u64 64),Z7189,(R u65 Z33 65)⟩,⟨(R u71 Z739 71),(R (R Z4264 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R Z5177 u84 84),Z1591,Z1591⟩,⟨(R u100 Z2285 100),Z5782,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z297,Z3500,Z7298,Z297⟩,⟨Z921,Z4663,Z921,Z921⟩,⟨(R u100 Z1799 100),Z5310,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2507,Z6633,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z430 65),Z3690,Z7464,(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z4869,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5457,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨(R u28 Z565 28),Z3866,Z7701,(R u28 Z565 28)⟩,⟨(R u28 Z1347 28),Z5052,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5623 u32 32) u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u116 Z2910 116),Z6988,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z7216,(R u65 Z66 65)⟩,⟨Z788,Z4408,Z788,Z788⟩,⟨(R u1 Z1675 1),Z5202,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2364 62),Z5810,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3531,Z7329,(R u71 Z320 71)⟩,⟨Z969,(R Z4754 u84 84),Z969,Z969⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5348 u32 32) u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2582 u52 52),Z6731,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z479,Z3752,Z7503,Z479⟩,⟨(R u71 Z1171 71),(R Z4919 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z5500,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 Z2783 62),Z6893,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z596 u92 92),(R Z3903 u84 84),Z7777,(R Z596 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5087 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2217,(R (R Z5646 u32 32) u96 96),Z2217,Z2217⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z155,Z3385,Z7241,Z155⟩,⟨(R u1 Z828 1),(R (R Z4451 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1735 u36 36),(R (R Z5242 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u109 Z2431 109),Z5862,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u7 Z337 7),Z3589,Z7372,(R u7 Z337 7)⟩,⟨Z1049,Z4780,Z1049,Z1049⟩,⟨(R u109 Z1914 109),Z5383,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 Z2643 116),Z6759,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z514,Z3784,Z7587,Z514⟩,⟨(R (R Z1230 u84 84) u96 96),Z4977,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u100 Z2075 100),Z5547,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2848,Z6918,Z2848,Z2848⟩⟩,⟨⟨Z653,Z4096,Z7822,Z653⟩,⟨Z1458,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1458,Z1458⟩,⟨Z2239,Z5734,Z2239,Z2239⟩,⟨(R u57 Z3022 57),Z7068,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3092 u52 52) u64 64),Z7163,(R u65 Z20 65)⟩,⟨(R u7 Z707 7),(R Z4176 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5154 u84 84),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u100 Z2273 100),Z5768,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z267,Z3454,Z7277,Z267⟩,⟨Z897,Z4586,Z897,Z897⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨(R Z2475 u64 64),Z6337,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3649,Z7435,(R u1 Z389 1)⟩,⟨(R Z1101 u30 30),(R (R Z4832 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R (R Z5432 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6813,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u28 Z549 28),Z3832,Z7656,(R u28 Z549 28)⟩,⟨Z1288,Z5015,Z1288,Z1288⟩,⟨Z2147,(R (R Z5610 u32 32) u96 96),Z2147,Z2147⟩,⟨Z2874,Z6945,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3257,Z7194,(R u1 Z37 1)⟩,⟨(R u71 Z746 71),(R (R Z4318 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1598,(R Z5182 u84 84),Z1598,Z1598⟩,⟨Z2291,Z5786,Z2291,Z2291⟩⟩,⟨⟨(R u7 Z305 7),Z3506,Z7302,(R u7 Z305 7)⟩,⟨Z938,Z4691,Z938,Z938⟩,⟨(R u100 Z1848 100),Z5322,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2535 121),Z6661,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z452,Z3707,Z7473,Z452⟩,⟨(R u7 Z1141 7),Z4896,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5461,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,Z6866,Z2758,Z2758⟩⟩,⟨⟨Z574,Z3875,Z7711,Z574⟩,⟨Z1358,(R Z5062 u84 84),Z1358,Z1358⟩,⟨Z2194,(R (R Z5634 u32 32) u96 96),Z2194,Z2194⟩,⟨(R (R Z2928 u118 118) u128 128),Z7004,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,Z7221,(R u65 Z70 65)⟩,⟨Z799,(R (R Z4431 u32 32) u96 96),Z799,Z799⟩,⟨(R u65 Z1694 65),Z5211,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5815,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z325 71),Z3546,Z7338,(R u71 Z325 71)⟩,⟨(R u28 Z975 28),(R Z4761 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5363,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2590 116),Z6743,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z485,Z3757,Z7518,Z485⟩,⟨Z1177,Z4941,Z1177,Z1177⟩,⟨Z2059,(R (R Z5512 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u62 Z2790 62),Z6897,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z620,Z3990,Z7782,Z620⟩,⟨(R u28 Z1398 28),(R Z5092 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2223,(R (R Z5650 u32 32) u96 96),Z2223,Z2223⟩,⟨(R u121 Z2961 121),Z7046,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3405,Z7247,(R Z165 u36 36)⟩,⟨(R u65 Z847 65),(R (R Z4459 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),(R (R Z5246 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2437,Z5868,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z341 7),Z3595,Z7382,(R u7 Z341 7)⟩,⟨Z1060,Z4794,Z1060,Z1060⟩,⟨Z1926,Z5404,Z1926,Z1926⟩,⟨(R u116 Z2647 116),Z6764,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z519,Z3801,Z7602,Z519⟩,⟨Z1235,(R (R Z4984 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2852,Z6924,Z2852,Z2852⟩⟩,⟨⟨(R Z673 u30 30),Z4114,Z7827,(R Z673 u30 30)⟩,⟨(R Z1469 u30 30),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2243,Z5740,Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z7075,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3047 121),Z7119,(R u1 Z5 1)⟩,⟨Z679,(R (R (R Z4140 u32 32) u84 84) u96 96),Z7845,Z679⟩,⟨(R u94 Z1479 94),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2252,Z5745,Z2252,Z2252⟩⟩,⟨⟨Z194,Z3427,Z7261,Z194⟩,⟨(R u65 Z856 65),(R (R Z4466 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1749 100),Z5265,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u109 Z2443 109),Z6029,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u71 Z362 71),Z3611,Z7392,(R u71 Z362 71)⟩,⟨Z1073,Z4807,Z1073,Z1073⟩,⟨Z1948,Z5412,Z1948,Z1948⟩,⟨Z2655,Z6789,Z2655,Z2655⟩⟩,⟨⟨Z526,Z3821,Z7615,Z526⟩,⟨(R u57 Z1254 57),(R (R Z4989 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5586,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2859,Z6929,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 Z3181 62),Z7175,(R u65 Z26 65)⟩,⟨(R u7 Z719 7),(R (R Z4203 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5160 u84 84),Z1571,Z1571⟩,⟨Z2278,Z5774,Z2278,Z2278⟩⟩,⟨⟨Z289,Z3471,Z7287,Z289⟩,⟨(R Z911 u84 84),Z4610,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1790 u36 36),Z5300,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2487,Z6515,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z415 65),Z3666,Z7443,(R u65 Z415 65)⟩,⟨Z1108,(R (R Z4837 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6825,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z555,Z3854,Z7668,Z555⟩,⟨Z1322,Z5020,Z1322,Z1322⟩,⟨Z2161,(R (R Z5615 u32 32) u96 96),Z2161,Z2161⟩,⟨Z2881,Z6968,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3263 u125 125),Z7199,(R u1 Z42 1)⟩,⟨Z762,Z4343,Z762,Z762⟩,⟨(R Z1604 u96 96),(R Z5188 u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5800,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3521,Z7319,(R u7 Z312 7)⟩,⟨Z954,Z4741,Z954,Z954⟩,⟨(R u100 Z1853 100),Z5333,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z467,Z3715,Z7483,Z467⟩,⟨(R u7 Z1149 7),(R Z4905 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5474,Z2030,Z2030⟩,⟨(R (R Z2769 u118 118) u125 125),Z6885,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z583,Z3880,Z7723,Z583⟩,⟨Z1385,(R Z5070 u84 84),Z1385,Z1385⟩,⟨Z2206,(R (R Z5639 u32 32) u96 96),Z2206,Z2206⟩,⟨(R u57 Z2940 57),Z7021,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3359,Z7227,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z808 u96 96),(R (R Z4441 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1703 65),Z5231,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2423 u45 45),Z5849,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u71 Z330 71),Z3566,Z7348,(R u71 Z330 71)⟩,⟨(R u28 Z984 28),(R Z4767 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1897 u45 45),Z5373,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2629,Z6751,Z2629,Z2629⟩⟩,⟨⟨Z490,Z3763,Z7567,Z490⟩,⟨(R Z1203 u32 32),(R (R Z4953 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2068 100),(R (R Z5518 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2830,Z6906,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z632 109),Z4042,Z7795,(R u109 Z632 109)⟩,⟨(R u28 Z1409 28),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2232,Z5712,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7054,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3057 121),Z7141,(R u1 Z13 1)⟩,⟨(R u94 Z684 94),(R Z4152 u84 84),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),(R Z5144 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2261,Z5750,Z2261,Z2261⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3443,Z7266,(R u7 (R u1 Z207 1) 7)⟩,⟨Z875,Z4547,Z875,Z875⟩,⟨(R u100 Z1753 100),Z5272,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2455,Z6089,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z366 71),Z3633,Z7414,(R u71 Z366 71)⟩,⟨Z1077,Z4811,Z1077,Z1077⟩,⟨Z1954,(R (R Z5418 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2659,Z6795,Z2659,Z2659⟩⟩,⟨⟨Z540,Z3825,Z7631,Z540⟩,⟨(R u121 Z1271 121),Z5006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R (R Z5602 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2864,Z6935,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3211,Z7181,(R u65 Z30 65)⟩,⟨(R u7 Z725 7),Z4260,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u32 32),(R Z5172 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u100 Z2282 100),Z5779,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z294,Z3489,Z7294,Z294⟩,⟨Z915,Z4618,Z915,Z915⟩,⟨(R u100 Z1794 100),Z5307,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6581,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3675,Z7460,(R u65 Z424 65)⟩,⟨(R u94 Z1119 94),Z4861,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1996 7),(R (R Z5442 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2738,Z6835,Z2738,Z2738⟩⟩,⟨⟨(R u28 Z562 28),Z3861,Z7697,(R u28 Z562 28)⟩,⟨(R u28 Z1343 28),Z5040,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5620 u32 32) u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6981,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z7204,(R u65 Z63 65)⟩,⟨(R Z779 u32 32),Z4362,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1666 1),(R Z5192 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5807,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3527,Z7326,(R u7 Z317 7)⟩,⟨(R Z966 u84 84),Z4749,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1857 100),(R (R Z5345 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2556,Z6719,Z2556,Z2556⟩⟩,⟨⟨Z476,Z3722,Z7492,Z476⟩,⟨(R u71 Z1165 71),(R Z4914 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z5494,Z2050,Z2050⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z593 u92 92),Z3884,Z7769,(R Z593 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5082 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2212,(R (R Z5643 u32 32) u96 96),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z7031,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,Z7237,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z4447 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R (R Z5238 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u109 Z2428 109),Z5857,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z334,Z3581,Z7363,Z334⟩,⟨Z1032,Z4774,Z1032,Z1032⟩,⟨Z1903,Z5379,Z1903,Z1903⟩,⟨(R Z2635 u52 52),Z6756,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z499,Z3778,Z7583,Z499⟩,⟨Z1212,Z4960,Z1212,Z1212⟩,⟨Z2072,Z5542,Z2072,Z2072⟩,⟨Z2838,Z6912,Z2838,Z2838⟩⟩,⟨⟨(R u109 Z644 109),Z4064,Z7811,(R u109 Z644 109)⟩,⟨(R u28 Z1418 28),(R Z5111 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2236,Z5716,Z2236,Z2236⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3069,Z7155,(R u1 Z17 1)⟩,⟨(R u94 Z695 94),(R Z4170 u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5150 u84 84),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u100 Z2270 100),Z5756,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3449,Z7273,(R u71 (R u65 Z233 65) 71)⟩,⟨Z885,Z4564,Z885,Z885⟩,⟨Z1757,Z5276,Z1757,Z1757⟩,⟨Z2463,Z6245,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z370 71),Z3644,Z7429,(R u71 Z370 71)⟩,⟨Z1089,(R (R Z4828 u32 32) u96 96),Z1089,Z1089⟩,⟨(R (R Z1974 u110 110) u118 118),Z5425,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6807,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z545,Z3829,Z7639,Z545⟩,⟨(R u121 Z1279 121),Z5010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R (R Z5606 u32 32) u96 96),Z2136,Z2136⟩,⟨Z2869,Z6940,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3234 u64 64),Z7190,(R u65 Z34 65)⟩,⟨(R u71 Z740 71),Z4306,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,(R Z5179 u84 84),Z1592,Z1592⟩,⟨(R u100 Z2286 100),Z5783,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z298,Z3501,Z7299,Z298⟩,⟨Z924,Z4666,Z924,Z924⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z6641,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3691,Z7467,(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5458,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2744,Z6852,Z2744,Z2744⟩⟩,⟨⟨(R u28 Z566 28),Z3868,Z7704,(R u28 Z566 28)⟩,⟨(R u28 Z1349 28),Z5054,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2189,(R (R Z5624 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u116 Z2911 116),Z6989,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,Z7218,(R u65 Z67 65)⟩,⟨Z791,Z4418,Z791,Z791⟩,⟨(R u1 Z1677 1),Z5204,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2365 62),Z5812,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3533,Z7331,(R u71 Z321 71)⟩,⟨Z971,(R (R (R Z4755 u32 32) u84 84) u96 96),Z971,Z971⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5349 u32 32) u96 96),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩⟩,⟨⟨Z480,Z3753,Z7508,Z480⟩,⟨(R u71 Z1172 71),(R (R Z4924 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z5504,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 Z2786 62),Z6894,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z597 u92 92),Z3976,Z7778,(R Z597 u92 92)⟩,⟨Z1393,(R Z5088 u84 84),Z1393,Z1393⟩,⟨Z2219,(R (R Z5647 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u121 Z2955 121),Z7042,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨Z162,Z3386,Z7243,Z162⟩,⟨(R u65 Z840 65),(R (R Z4454 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u36 36),(R (R Z5243 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2433,Z5863,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z338 7),Z3591,Z7377,(R u7 Z338 7)⟩,⟨Z1053,Z4781,Z1053,Z1053⟩,⟨Z1920,Z5388,Z1920,Z1920⟩,⟨(R u116 Z2644 116),Z6760,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z515,Z3786,Z7597,Z515⟩,⟨(R Z1231 u84 84),(R (R Z4980 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2076,Z5549,Z2076,Z2076⟩,⟨Z2849,Z6919,Z2849,Z2849⟩⟩,⟨⟨Z654,Z4102,Z7823,Z654⟩,⟨Z1459,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1459,Z1459⟩,⟨Z2240,Z5736,Z2240,Z2240⟩,⟨(R u57 Z3029 57),Z7069,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3120 u92 92) u122 122) u128 128),Z7166,(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R Z4178 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5155 u84 84),Z1553,Z1553⟩,⟨Z2274,Z5769,Z2274,Z2274⟩⟩,⟨⟨Z268,Z3455,Z7278,Z268⟩,⟨Z899,Z4594,Z899,Z899⟩,⟨Z1779,Z5294,Z1779,Z1779⟩,⟨(R Z2477 u64 64),Z6359,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3651,Z7436,(R u1 Z398 1)⟩,⟨(R Z1102 u30 30),(R (R Z4833 u32 32) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2703 116),Z6814,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z551,Z3833,Z7657,Z551⟩,⟨(R u28 Z1290 28),Z5016,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2151,(R (R Z5611 u32 32) u96 96),Z2151,Z2151⟩,⟨Z2875,Z6950,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3258 u125 125) u128 128),Z7195,(R u1 Z38 1)⟩,⟨(R u71 Z748 71),(R (R Z4319 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u96 96),(R Z5183 u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u109 Z2332 109),Z5787,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨(R u7 Z306 7),Z3509,Z7303,(R u7 Z306 7)⟩,⟨Z940,Z4712,Z940,Z940⟩,⟨(R u100 Z1849 100),Z5324,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2538 121),Z6675,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z453,Z3708,Z7474,Z453⟩,⟨(R u7 Z1143 7),Z4898,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5462,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,Z6874,Z2761,Z2761⟩⟩,⟨⟨Z576,Z3876,Z7713,Z576⟩,⟨Z1367,(R Z5064 u84 84),Z1367,Z1367⟩,⟨Z2196,(R (R Z5635 u32 32) u96 96),Z2196,Z2196⟩,⟨(R u57 Z2933 57),Z7005,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7222,(R u65 Z71 65)⟩,⟨Z802,(R (R Z4432 u32 32) u96 96),Z802,Z802⟩,⟨(R u65 Z1695 65),Z5216,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2407,Z5816,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z326 71),Z3547,Z7340,(R u71 Z326 71)⟩,⟨Z976,(R Z4763 u84 84),Z976,Z976⟩,⟨(R u100 Z1866 100),Z5366,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2602 116),Z6744,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z486,Z3759,Z7521,Z486⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨(R u100 Z2061 100),(R (R Z5514 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z3998 u32 32) u96 96),Z7787,(R Z621 u45 45)⟩,⟨(R u28 Z1402 28),(R Z5093 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2224,(R (R Z5651 u32 32) u96 96),Z2224,Z2224⟩,⟨(R u121 Z2962 121),Z7048,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3413,Z7257,(R Z166 u36 36)⟩,⟨(R u65 Z849 65),(R (R Z4461 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),Z5258,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u109 Z2438 109),Z5869,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u7 Z342 7),Z3596,Z7383,(R u7 Z342 7)⟩,⟨Z1062,(R (R Z4800 u32 32) u96 96),Z1062,Z1062⟩,⟨Z1928,Z5405,Z1928,Z1928⟩,⟨(R u116 Z2648 116),Z6775,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z520,Z3803,Z7604,Z520⟩,⟨(R u57 Z1239 57),(R (R Z4985 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z5573,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2853,Z6925,Z2853,Z2853⟩⟩,⟨⟨(R Z675 u30 30),Z4116,Z7829,(R Z675 u30 30)⟩,⟨(R Z1470 u30 30),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨(R u57 Z3033 57),Z7078,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3048 121),Z7121,(R u1 Z6 1)⟩,⟨Z680,(R Z4146 u84 84),Z7847,Z680⟩,⟨Z1485,(R Z5138 u84 84),Z1485,Z1485⟩,⟨Z2254,Z5747,Z2254,Z2254⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3428,Z7262,(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R (R Z4467 u32 32) u96 96),Z859,Z859⟩,⟨(R u100 Z1750 100),Z5266,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2444,Z6031,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z363 71),Z3613,Z7394,(R u71 Z363 71)⟩,⟨Z1074,Z4808,Z1074,Z1074⟩,⟨Z1949,Z5414,Z1949,Z1949⟩,⟨Z2656,Z6790,Z2656,Z2656⟩⟩,⟨⟨Z529,Z3822,Z7623,Z529⟩,⟨(R u121 Z1265 121),(R (R Z4990 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R (R Z5598 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,Z6931,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u62 Z3182 62),Z7177,(R u65 Z27 65)⟩,⟨(R u7 Z720 7),Z4232,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),(R Z5162 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u100 Z2279 100),Z5775,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z291,Z3472,Z7289,Z291⟩,⟨(R Z912 u84 84),Z4611,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1791,Z5301,Z1791,Z1791⟩,⟨Z2489,Z6519,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z418 65),Z3670,Z7456,(R u65 Z418 65)⟩,⟨(R u94 Z1113 94),Z4855,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1992 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z6830,Z2719,Z2719⟩⟩,⟨⟨(R u28 Z556 28),Z3858,Z7672,(R u28 Z556 28)⟩,⟨(R u94 Z1331 94),Z5036,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2162,(R (R Z5616 u32 32) u96 96),Z2162,Z2162⟩,⟨Z2888,Z6973,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7201,(R u1 Z44 1)⟩,⟨Z765,Z4344,Z765,Z765⟩,⟨Z1605,(R Z5189 u84 84),Z1605,Z1605⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5802,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3522,Z7320,(R u7 Z314 7)⟩,⟨Z958,Z4745,Z958,Z958⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5341 u32 32) u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z469,Z3716,Z7485,Z469⟩,⟨(R u71 Z1158 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z5476,Z2038,Z2038⟩,⟨(R (R Z2770 u118 118) u125 125),Z6886,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z585,Z3881,Z7726,Z585⟩,⟨Z1386,(R Z5071 u84 84),Z1386,Z1386⟩,⟨Z2207,(R (R Z5640 u32 32) u96 96),Z2207,Z2207⟩,⟨(R u57 Z2942 57),Z7027,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,Z7229,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z809 u96 96),(R (R Z4442 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1704 65),Z5233,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u45 45),Z5850,(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨(R u71 Z331 71),Z3569,Z7349,(R u71 Z331 71)⟩,⟨(R u28 Z987 28),Z4769,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1899 109),Z5375,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2632,Z6752,Z2632,Z2632⟩⟩,⟨⟨Z491,Z3764,Z7574,Z491⟩,⟨Z1205,Z4955,Z1205,Z1205⟩,⟨(R u100 Z2069 100),(R (R Z5519 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2833,Z6908,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z635 109),Z4046,Z7798,(R u109 Z635 109)⟩,⟨(R u28 Z1410 28),(R Z5104 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2233,Z5713,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7055,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3058 121),Z7144,(R u1 Z14 1)⟩,⟨(R u94 Z686 94),(R Z4154 u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5145 u84 84),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2264 u36 36),Z5752,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3445,Z7267,(R u71 (R u65 Z221 65) 71)⟩,⟨Z877,Z4554,Z877,Z877⟩,⟨(R u100 Z1754 100),Z5273,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2458,Z6127,Z2458,Z2458⟩⟩,⟨⟨(R u71 Z367 71),Z3635,Z7418,(R u71 Z367 71)⟩,⟨Z1079,(R (R Z4813 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1957,Z5420,Z1957,Z1957⟩,⟨Z2665,Z6801,Z2665,Z2665⟩⟩,⟨⟨Z541,Z3826,Z7634,Z541⟩,⟨(R u121 Z1274 121),Z5007,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R (R Z5603 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z6937,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3231,Z7183,(R u65 Z31 65)⟩,⟨(R u71 Z733 71),(R (R Z4262 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R Z5173 u84 84),Z1579,Z1579⟩,⟨(R u100 Z2283 100),Z5780,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z295,Z3495,Z7295,Z295⟩,⟨(R Z916 u84 84),Z4619,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1796 100),Z5308,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2505 u128 128),Z6585,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3677,Z7462,(R u65 Z427 65)⟩,⟨(R Z1125 u118 118),Z4863,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),Z5454,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,Z6836,Z2740,Z2740⟩⟩,⟨⟨(R u28 Z563 28),Z3862,Z7698,(R u28 Z563 28)⟩,⟨(R u28 Z1344 28),Z5045,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2186 u122 122),(R (R Z5621 u32 32) u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2902 u64 64),Z6983,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,Z7206,(R u65 Z64 65)⟩,⟨Z780,Z4366,Z780,Z780⟩,⟨(R u1 Z1672 1),(R (R Z5195 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),Z5808,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3528,Z7327,(R u71 Z318 71)⟩,⟨(R Z967 u84 84),(R Z4751 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5346 u32 32) u96 96),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2560,Z6720,Z2560,Z2560⟩⟩,⟨⟨Z477,Z3732,Z7496,Z477⟩,⟨(R u71 Z1167 71),(R Z4915 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2051 u36 36),Z5495,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u62 Z2780 62),Z6890,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z594,Z3885,Z7775,Z594⟩,⟨(R Z1390 u92 92),(R Z5085 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2215,(R (R Z5644 u32 32) u96 96),Z2215,Z2215⟩,⟨(R u57 Z2946 57),Z7033,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,Z7239,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),(R (R Z4448 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1733 u36 36),(R (R Z5240 u32 32) u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u109 Z2429 109),Z5858,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z335 7),Z3583,Z7365,(R u7 Z335 7)⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨(R u109 Z1905 109),Z5380,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u116 Z2640 116),Z6757,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z503,Z3780,Z7584,Z503⟩,⟨Z1224,(R (R Z4966 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u100 Z2073 100),Z5544,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2839,Z6916,Z2839,Z2839⟩⟩,⟨⟨Z646,(R (R Z4071 u32 32) u96 96),Z7814,Z646⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5113 u84 84),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2237,Z5719,Z2237,Z2237⟩,⟨(R u57 Z3020 57),Z7064,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3071,Z7157,(R u1 Z18 1)⟩,⟨(R Z700 u110 110),(R Z4172 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5151 u84 84),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2271,Z5758,Z2271,Z2271⟩⟩,⟨⟨Z247,Z3451,Z7274,Z247⟩,⟨Z888,Z4582,Z888,Z888⟩,⟨Z1758,Z5280,Z1758,Z1758⟩,⟨Z2469,Z6273,Z2469,Z2469⟩⟩,⟨⟨Z386,Z3645,Z7430,Z386⟩,⟨(R Z1098 u30 30),(R (R Z4829 u32 32) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5427,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 Z2697 116),Z6809,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z546,Z3830,Z7642,Z546⟩,⟨(R u121 Z1280 121),Z5011,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,(R (R Z5607 u32 32) u96 96),Z2141,Z2141⟩,⟨Z2872,Z6941,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z35,Z3254,Z7191,Z35⟩,⟨(R u71 Z742 71),Z4310,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,(R Z5180 u84 84),Z1595,Z1595⟩,⟨Z2287,Z5784,Z2287,Z2287⟩⟩,⟨⟨(R u7 Z302 7),Z3503,Z7300,(R u7 Z302 7)⟩,⟨Z926,Z4668,Z926,Z926⟩,⟨(R u100 Z1846 100),(R (R Z5314 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2512 57),Z6649,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z436,Z3694,Z7469,Z436⟩,⟨(R u7 Z1137 7),Z4887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5459,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2745,Z6855,Z2745,Z2745⟩⟩,⟨⟨Z568,Z3873,Z7705,Z568⟩,⟨(R u28 Z1350 28),Z5056,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2190,(R (R Z5632 u32 32) u96 96),Z2190,Z2190⟩,⟨Z2914,Z6991,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z7219,(R u65 Z68 65)⟩,⟨Z795,(R (R Z4427 u32 32) u96 96),Z795,Z795⟩,⟨(R u65 Z1689 65),Z5205,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z5813,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z322 71),Z3534,Z7336,(R u71 Z322 71)⟩,⟨(R u28 Z972 28),(R Z4758 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1862 100),(R (R Z5350 u32 32) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2586 u52 52),Z6733,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z481,Z3754,Z7513,Z481⟩,⟨(R u71 Z1174 71),Z4935,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2057 100),(R (R Z5510 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 Z2787 62),Z6895,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z3979 u84 84),Z7779,(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2220,(R (R Z5648 u32 32) u96 96),Z2220,Z2220⟩,⟨(R u121 Z2956 121),Z7044,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3388,Z7244,(R Z163 u36 36)⟩,⟨(R u65 Z843 65),(R (R Z4455 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),(R (R Z5244 u32 32) u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2434,Z5864,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z339 7),Z3593,Z7378,(R u7 Z339 7)⟩,⟨Z1056,Z4783,Z1056,Z1056⟩,⟨Z1924,Z5398,Z1924,Z1924⟩,⟨(R u116 Z2645 116),Z6761,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z517,Z3787,Z7598,Z517⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z4981 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2080,Z5552,Z2080,Z2080⟩,⟨Z2850,Z6920,Z2850,Z2850⟩⟩,⟨⟨Z657,Z4104,Z7824,Z657⟩,⟨Z1461,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1461,Z1461⟩,⟨Z2241,Z5738,Z2241,Z2241⟩,⟨(R u57 Z3030 57),Z7073,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u57 Z3125 57) 62),Z7167,(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R Z4184 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5156 u84 84),Z1566,Z1566⟩,⟨Z2275,Z5770,Z2275,Z2275⟩⟩,⟨⟨Z269,Z3456,Z7283,Z269⟩,⟨Z908,Z4595,Z908,Z908⟩,⟨(R Z1787 u36 36),Z5296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2478 u64 64),Z6405,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z3661,Z7437,(R u1 Z401 1)⟩,⟨Z1103,(R (R Z4834 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6815,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u28 Z552 28),Z3835,Z7659,(R u28 Z552 28)⟩,⟨(R u28 Z1291 28),Z5017,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2154,(R (R Z5612 u32 32) u96 96),Z2154,Z2154⟩,⟨Z2876,Z6955,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3259 u125 125) u128 128),Z7196,(R u1 Z39 1)⟩,⟨(R u71 Z749 71),(R (R Z4320 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u96 96),(R Z5184 u84 84),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u109 Z2334 109),Z5788,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R u7 Z308 7),Z3512,Z7304,(R u7 Z308 7)⟩,⟨Z941,Z4719,Z941,Z941⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5325,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2541 121),Z6677,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z456,Z3710,Z7479,Z456⟩,⟨(R u7 Z1145 7),Z4899,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,Z6875,Z2764,Z2764⟩⟩,⟨⟨Z577,Z3877,Z7714,Z577⟩,⟨Z1378,(R Z5066 u84 84),Z1378,Z1378⟩,⟨Z2198,(R (R Z5636 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z2935 57),Z7008,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨Z87,Z3353,Z7223,Z87⟩,⟨(R Z805 u96 96),(R (R Z4434 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1698 65),Z5218,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,Z5841,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z327 71),Z3548,Z7342,(R u71 Z327 71)⟩,⟨(R u28 Z978 28),(R Z4764 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,Z5367,Z1871,Z1871⟩,⟨(R (R Z2611 u118 118) u122 122),Z6748,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z487,Z3760,Z7535,Z487⟩,⟨Z1189,Z4945,Z1189,Z1189⟩,⟨(R u100 Z2062 100),(R (R Z5515 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z3999 u32 32) u96 96),Z7788,(R Z625 u45 45)⟩,⟨(R u28 Z1403 28),(R Z5095 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2226,(R (R Z5652 u32 32) u96 96),Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z7049,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3422,Z7258,(R u100 Z182 100)⟩,⟨(R u65 Z851 65),(R (R Z4462 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5262,Z1743,Z1743⟩,⟨(R u109 Z2439 109),Z5871,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u7 Z343 7),Z3606,Z7385,(R u7 Z343 7)⟩,⟨Z1067,Z4802,Z1067,Z1067⟩,⟨Z1931,Z5408,Z1931,Z1931⟩,⟨(R u116 Z2649 116),Z6776,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z522,Z3805,Z7607,Z522⟩,⟨(R u57 Z1242 57),(R (R Z4986 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5576,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2854,Z6926,Z2854,Z2854⟩⟩,⟨⟨(R Z676 u30 30),(R Z4124 u84 84),Z7831,(R Z676 u30 30)⟩,⟨(R Z1472 u30 30),(R (R (R Z5123 u32 32) u84 84) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2246,Z5742,Z2246,Z2246⟩,⟨(R u57 Z3034 57),Z7081,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3055 121),Z7124,(R u1 Z7 1)⟩,⟨(R u94 Z681 94),(R Z4147 u84 84),Z7850,(R u94 Z681 94)⟩,⟨Z1487,(R Z5139 u84 84),Z1487,Z1487⟩,⟨Z2255,Z5748,Z2255,Z2255⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3430,Z7264,(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,Z4532,Z864,Z864⟩,⟨(R u100 Z1751 100),Z5267,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2452,Z6057,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z364 71),Z3620,Z7396,(R u71 Z364 71)⟩,⟨Z1075,Z4809,Z1075,Z1075⟩,⟨Z1950,Z5415,Z1950,Z1950⟩,⟨Z2657,Z6793,Z2657,Z2657⟩⟩,⟨⟨Z531,Z3823,Z7627,Z531⟩,⟨(R u121 Z1268 121),Z5002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R (R Z5599 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2862,Z6932,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3191 62),Z7179,(R u65 Z28 65)⟩,⟨(R u7 Z722 7),Z4240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1575 u32 32),(R Z5163 u84 84),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2280,Z5777,Z2280,Z2280⟩⟩,⟨⟨Z292,Z3473,Z7291,Z292⟩,⟨(R Z913 u84 84),Z4614,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1792 100),Z5302,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6521,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3672,Z7457,(R u65 Z421 65)⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2729,Z6833,Z2729,Z2729⟩⟩,⟨⟨(R u28 Z558 28),Z3859,Z7678,(R u28 Z558 28)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5037,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2166,(R (R Z5618 u32 32) u96 96),Z2166,Z2166⟩,⟨Z2894,Z6976,Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,Z7202,(R u1 Z45 1)⟩,⟨Z771,Z4346,Z771,Z771⟩,⟨Z1659,(R Z5190 u84 84),Z1659,Z1659⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5803,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3524,Z7321,(R u7 Z315 7)⟩,⟨Z961,Z4746,Z961,Z961⟩,⟨(R u100 Z1855 100),(R (R Z5342 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2550 121),Z6716,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z470,Z3718,Z7487,Z470⟩,⟨(R u71 Z1161 71),(R Z4910 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨(R Z2771 u125 125),Z6887,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z587,Z3882,Z7727,Z587⟩,⟨Z1387,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1387,Z1387⟩,⟨Z2210,(R (R Z5641 u32 32) u96 96),Z2210,Z2210⟩,⟨(R u57 Z2943 57),Z7028,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,Z7231,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z810 u96 96),(R (R Z4443 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1706,(R (R Z5236 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2426,Z5853,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z332 71),Z3570,Z7350,(R u71 Z332 71)⟩,⟨(R Z993 u52 52),(R (R Z4771 u32 32) u96 96),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1900,Z5376,Z1900,Z1900⟩,⟨Z2633,Z6753,Z2633,Z2633⟩⟩,⟨⟨Z492,Z3775,Z7579,Z492⟩,⟨(R Z1206 u32 32),Z4956,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2070,(R (R Z5520 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2834,Z6909,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z638 109),Z4056,Z7802,(R u109 Z638 109)⟩,⟨(R u28 Z1414 28),(R Z5105 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2234,Z5714,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7059,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3059 121),Z7145,(R u1 Z15 1)⟩,⟨Z689,(R Z4162 u84 84),Z689,Z689⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5146 u84 84),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2267 u36 36),Z5754,(R Z2267 u36 36),(R Z2267 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3446,Z7268,(R u71 (R u65 Z231 65) 71)⟩,⟨Z879,Z4556,Z879,Z879⟩,⟨Z1755,Z5274,Z1755,Z1755⟩,⟨Z2459,Z6183,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z368 71),Z3639,Z7419,(R u71 Z368 71)⟩,⟨Z1082,Z4822,Z1082,Z1082⟩,⟨(R (R Z1971 u110 110) u118 118),Z5421,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2693 116),Z6802,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z543,Z3827,Z7636,Z543⟩,⟨(R u121 Z1276 121),Z5008,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5604 u32 32) u96 96),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2866,Z6938,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),Z7187,(R u65 Z32 65)⟩,⟨(R u71 Z736 71),(R (R Z4263 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R Z5176 u84 84),Z1590,Z1590⟩,⟨Z2284,Z5781,Z2284,Z2284⟩⟩,⟨⟨Z296,Z3498,Z7296,Z296⟩,⟨Z917,Z4659,Z917,Z917⟩,⟨(R u100 Z1797 100),Z5309,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6625,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3689,Z7463,(R u65 Z428 65)⟩,⟨Z1129,Z4866,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5455,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2741,Z6838,Z2741,Z2741⟩⟩,⟨⟨Z564,Z3863,Z7700,Z564⟩,⟨(R u28 Z1346 28),Z5049,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5622 u32 32) u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6985,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7215,(R u65 Z65 65)⟩,⟨(R Z783 u32 32),(R (R Z4371 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1674 1),Z5197,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2362 62),Z5809,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3530,Z7328,(R u71 Z319 71)⟩,⟨(R Z968 u84 84),(R Z4753 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z5347 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2581 u52 52),Z6727,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z478,Z3750,Z7497,Z478⟩,⟨(R u71 Z1169 71),(R Z4917 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),Z5496,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2781 62),Z6892,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z595 u92 92),Z3886,Z7776,(R Z595 u92 92)⟩,⟨(R Z1391 u92 92),(R Z5086 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2216,(R (R Z5645 u32 32) u96 96),Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7240,Z141⟩,⟨(R u1 Z823 1),(R (R Z4450 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R (R Z5241 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2430 109),Z5860,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u7 Z336 7),Z3585,Z7366,(R u7 Z336 7)⟩,⟨Z1046,Z4777,Z1046,Z1046⟩,⟨(R u109 Z1911 109),Z5381,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u116 Z2642 116),Z6758,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z506,Z3782,Z7585,Z506⟩,⟨(R (R Z1229 u84 84) u96 96),Z4975,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 Z2074 100),Z5546,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2842,Z6917,Z2842,Z2842⟩⟩,⟨⟨Z652,Z4084,Z7818,Z652⟩,⟨Z1447,(R Z5114 u84 84),Z1447,Z1447⟩,⟨Z2238,Z5732,Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z7067,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z3081 28),Z7158,(R u65 Z19 65)⟩,⟨Z705,(R Z4175 u84 84),Z705,Z705⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5152 u84 84),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2272,Z5759,Z2272,Z2272⟩⟩,⟨⟨Z265,Z3452,Z7275,Z265⟩,⟨Z895,Z4584,Z895,Z895⟩,⟨Z1763,Z5281,Z1763,Z1763⟩,⟨Z2472,Z6329,Z2472,Z2472⟩⟩,⟨⟨Z387,Z3647,Z7433,Z387⟩,⟨(R Z1100 u30 30),(R (R Z4831 u32 32) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5429,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6812,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z547,Z3831,Z7653,Z547⟩,⟨Z1282,Z5014,Z1282,Z1282⟩,⟨Z2145,(R (R Z5608 u32 32) u96 96),Z2145,Z2145⟩,⟨Z2873,Z6942,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3255,Z7193,(R u1 Z36 1)⟩,⟨(R u71 Z745 71),(R (R Z4317 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,(R Z5181 u84 84),Z1597,Z1597⟩,⟨(R u100 Z2288 100),Z5785,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨(R u7 Z304 7),Z3505,Z7301,(R u7 Z304 7)⟩,⟨Z935,Z4671,Z935,Z935⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5321,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2518 57),Z6653,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z440,Z3696,Z7470,Z440⟩,⟨(R u7 Z1139 7),Z4892,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5460,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,Z6864,Z2757,Z2757⟩⟩,⟨⟨Z573,Z3874,Z7708,Z573⟩,⟨(R u28 Z1351 28),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2191,(R (R Z5633 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u116 Z2923 116),Z7002,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,Z7220,(R u65 Z69 65)⟩,⟨Z797,(R (R Z4430 u32 32) u96 96),Z797,Z797⟩,⟨(R u65 Z1692 65),(R (R Z5209 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z5814,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z324 71),Z3545,Z7337,(R u71 Z324 71)⟩,⟨Z973,(R Z4759 u84 84),Z973,Z973⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5351 u32 32) u96 96),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2589 116),Z6739,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z482,Z3756,Z7514,Z482⟩,⟨(R u71 Z1175 71),(R (R Z4939 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R (R Z5511 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z599,(R Z3980 u84 84),Z7781,Z599⟩,⟨(R u28 Z1397 28),(R Z5091 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2222,(R (R Z5649 u32 32) u96 96),Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z7045,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3390,Z7245,(R Z164 u36 36)⟩,⟨(R u65 Z845 65),(R (R Z4458 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1739 100),(R (R Z5245 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z340 7),Z3594,Z7380,(R u7 Z340 7)⟩,⟨Z1058,(R (R Z4786 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1925,Z5402,Z1925,Z1925⟩,⟨(R u116 Z2646 116),Z6763,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z518,Z3789,Z7601,Z518⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z4982 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨Z2851,Z6923,Z2851,Z2851⟩⟩,⟨⟨Z663,Z4108,Z7826,Z663⟩,⟨Z1464,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1464,Z1464⟩,⟨Z2242,Z5739,Z2242,Z2242⟩,⟨(R u57 Z3031 57),Z7074,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u57 Z3129 57) 62),Z7169,(R u65 Z23 65)⟩,⟨(R u7 Z714 7),(R Z4186 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1568,(R Z5158 u84 84),Z1568,Z1568⟩,⟨(R u100 Z2276 100),Z5771,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨Z286,Z3458,Z7284,Z286⟩,⟨Z909,Z4596,Z909,Z909⟩,⟨(R Z1788 u36 36),Z5298,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2480 u64 64),Z6491,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3663,Z7440,(R u1 Z402 1)⟩,⟨(R u94 Z1104 94),(R (R Z4835 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1986 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6817,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z553,Z3837,Z7660,Z553⟩,⟨(R u28 Z1302 28),Z5018,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2157,(R (R Z5613 u32 32) u96 96),Z2157,Z2157⟩,⟨Z2877,Z6962,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3260 u125 125) u128 128),Z7197,(R u1 Z40 1)⟩,⟨(R u71 Z751 71),Z4326,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u96 96),(R Z5185 u84 84),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u109 Z2336 109),Z5796,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u7 Z309 7),Z3517,Z7306,(R u7 Z309 7)⟩,⟨Z942,Z4727,Z942,Z942⟩,⟨(R u100 Z1851 100),Z5326,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2542 121),Z6685,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z459,Z3712,Z7480,Z459⟩,⟨(R u7 Z1146 7),Z4901,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5468,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6878,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z579,Z3878,Z7715,Z579⟩,⟨Z1381,(R Z5067 u84 84),Z1381,Z1381⟩,⟨Z2200,(R (R Z5637 u32 32) u96 96),Z2200,Z2200⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3355,Z7224,(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,(R (R Z4435 u32 32) u96 96),Z806,Z806⟩,⟨(R u65 Z1700 65),Z5220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,Z5845,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z328 71),Z3550,Z7346,(R u71 Z328 71)⟩,⟨(R u28 Z981 28),(R Z4765 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1893 u45 45),Z5369,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2613,Z6749,Z2613,Z2613⟩⟩,⟨⟨Z488,Z3761,Z7557,Z488⟩,⟨Z1195,Z4947,Z1195,Z1195⟩,⟨Z2064,(R (R Z5516 u32 32) u96 96),Z2064,Z2064⟩,⟨Z2826,Z6903,Z2826,Z2826⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4000 u32 32) u96 96),Z7791,(R u109 Z629 109)⟩,⟨(R u28 Z1404 28),(R Z5097 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2228,Z5710,Z2228,Z2228⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7050,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3424,Z7259,(R u100 Z185 100)⟩,⟨(R u65 Z853 65),(R (R Z4463 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z5263,Z1744,Z1744⟩,⟨(R u109 Z2440 109),Z5872,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 Z344 7),Z3609,Z7388,(R u7 Z344 7)⟩,⟨Z1070,Z4804,Z1070,Z1070⟩,⟨Z1937,Z5409,Z1937,Z1937⟩,⟨Z2651,Z6784,Z2651,Z2651⟩⟩,⟨⟨Z523,Z3806,Z7613,Z523⟩,⟨(R u57 Z1248 57),(R (R Z4987 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),Z5582,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2855,Z6927,Z2855,Z2855⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4138 u32 32) u84 84) u96 96),Z7836,(R Z677 u30 30)⟩,⟨(R u94 Z1475 94),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2248,Z5743,Z2248,Z2248⟩,⟨(R u121 Z3045 121),Z7098,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41822 ok41822)
