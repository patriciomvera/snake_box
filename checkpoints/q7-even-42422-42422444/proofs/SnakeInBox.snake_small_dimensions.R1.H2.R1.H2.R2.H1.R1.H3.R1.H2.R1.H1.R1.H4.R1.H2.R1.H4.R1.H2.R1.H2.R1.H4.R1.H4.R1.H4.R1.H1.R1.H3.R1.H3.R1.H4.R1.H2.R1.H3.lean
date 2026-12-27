import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 9150620983040286703660) (lf 10805829789) (lf 10805829789)) (node (lf 14295801989) (lf 1130484879725854732) (lf 14295801989) (lf 14295801989)) (node (lf 128108608413863) (lf 8191237151226128269324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31338833158153) (lf 8043744286519220420662) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980293) (lf 1130491477735243802) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929895) (lf 8191327236412815376420) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925139) (lf 8412490002516081475612) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112869924) (lf 1026932871938179148) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834291348) (lf 1130507971215212582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523800663)) (node (node (lf 120407194837147) (lf 963870381587218472) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 1117012562812010586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 1103509466550960216) (lf 14832803997) (lf 14832803997)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 837768495193604148) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 1103500665357533196) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498665) (lf 8560009908611962896406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385055) (lf 126452897726504) (lf 385055) (lf 385055)) (node (lf 128655344107682) (lf 100064014630966) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449731143) (lf 1130525562596212762) (lf 7449731143) (lf 7449731143)) (node (lf 131957436268750) (lf 7969903258232626429990) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10256777044238822162438) (lf 837755301054070812) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 9150566961834990714964) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1103490772168654896) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543862660726840)) (node (node (lf 18143888187405) (lf 1117009263874179112) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070564040734) (lf 8855473108646722584676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610177982622) (lf 8560027915313891016712) (lf 122610177982622) (lf 122610177982622)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 981883683269722164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637979273) (lf 1103489670777962516) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 8191264178321450680342) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 117656200593419) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 918836587021303866) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 1103492970118201376) (lf 1679505) (lf 1679505)) (node (lf 974931) (lf 8560181064089500958776) (lf 974931) (lf 974931))) (node (node (lf 10805764233) (lf 1026906483659112476) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 1117009264277127252) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956297302) (lf 1130525564609478712) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1941693)) (node (node (lf 8117414157133615939732) (lf 1035953265466703912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222547104) (lf 1080992561886003306) (lf 104466222547104) (lf 104466222547104)) (node (lf 15504007363) (lf 8781695088973470040072) (lf 15504007363) (lf 15504007363)) (lf 3326247))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 9150666023434607001652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1130500273559961622) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943843) (lf 8560036937906308562980) (lf 16040943843) (lf 16040943843))) (node (node (lf 10134659219) (lf 131950456062064) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8634112156672061128762) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8191327257303536304202) (lf 2056403) (lf 2056403))) (node (node (lf 828750302433935496) (lf 1116978477951549468) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 1053959969005453398) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 1103503967650562116) (lf 122610379350219) (lf 122610379350219)) (lf 3219847)) (node (node (lf 12819112095) (lf 9150404810258172526636) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1130500272620437512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 7305586270103599759372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 1080958477025542188) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 1130488178260787212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 8781695091172493295628) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 3473785) (lf 95118293049477) (lf 95118293049477)) (node (lf 57728186064937) (lf 963870384271835190) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793849541) (lf 1130500273828397082) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856897103) (lf 6789194543922755797030) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10537312389) (lf 7527082315773431414812) (lf 10537312389) (lf 10537312389)) (node (lf 1387139475112755220) (lf 1117004865827766348) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 120407194820755) (lf 100064014286888) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 1117018059967332448) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 1103512766159634536) (lf 53332690034775) (lf 53332690034775)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3539277) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 918833288486420532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630405) (lf 1103464382010146836) (lf 1630405) (lf 1630405)) (node (lf 66528037642341) (lf 6494001593950499291158) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 164929965760548) (lf 8855473083357955145782) (lf 164929965760548) (lf 164929965760548)) (node (lf 1827023) (lf 1103472079396962336) (lf 1827023) (lf 1827023)) (node (lf 62129856913457) (lf 8781650069469870669862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159251) (lf 7896161312436369653788) (lf 12282159251) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 1117009263874277460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1103500667773452336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9187586568371679461560)) (node (node (lf 88521223397517) (lf 1117010363385823272) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 9150639028225121796196) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338137) (lf 8191102041038283653128) (lf 6510338137) (lf 6510338137)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1116991671688233012) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 1130525562193559572) (lf 15638143113) (lf 15638143113)) (node (lf 16712081641) (lf 6789149501329412243482) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879456909) (lf 131950455947360) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 963872581281824826) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8560199078488010473528) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 1116978477548699676) (lf 14563860617) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 8634058128869695373398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 1130511271360757822) (lf 16711885015) (lf 16711885015)) (lf 8523735103)) (node (node (lf 2214846491) (lf 1080990361923141672) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (lf 3440941))) (node (node (node (lf 1188959098322862084) (lf 3457387) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31338833174565) (lf 837769592691966006) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314768067) (lf 1103489670912180246) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177963) (lf 8560081973902582349860) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 810733698323644444) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8855491099955487916090) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (lf 1728691)) (node (node (lf 972878685320429704) (lf 1116987273641295912) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1515701) (lf 1026940568519573594) (lf 1515701) (lf 1515701)) (node (lf 122610245066907) (lf 1103500669249847366) (lf 122610245066907) (lf 122610245066907)) (lf 3285391)) (node (node (lf 14966579355) (lf 918828888426643500) (lf 14966579355) (lf 14966579355)) (node (lf 11953868503918561476612) (lf 1130507969201946632) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616135) (lf 6125057699778824273932) (lf 61029942616135) (lf 61029942616135)) (lf 3408183)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 8043600170231632674868) (lf 6644097059) (lf 6644097059)) (node (lf 12027736550504384708614) (lf 1103473177566429196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394278) (lf 6789140490831622602772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 89464347826474012186542088) (lf 8634058111277509328950) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14832738445) (lf 1103489671180615706) (lf 14832738445) (lf 14832738445)) (node (lf 110621361578709332299202606) (lf 7305739406784581795878) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295408773) (lf 9150395794262824747036) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 9150666036628746534988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1130525563401519142) (lf 122610110881991) (lf 122610110881991)) (lf 16577781943)) (node (node (lf 981871590655615122) (lf 112156629106728) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058221) (lf 126452293746784) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 6051198663690790535176) (lf 52232909938767) (lf 52232909938767)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 954862085505450036) (lf 99517413499043) (lf 99517413499043)) (node (lf 1908935) (lf 1130491477332590612) (lf 1908935) (lf 1908935)) (node (lf 13282196222757368004648) (lf 7305703369191469744150) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1695879) (lf 963870384875814966) (lf 1695879) (lf 1695879)) (node (lf 11879686285) (lf 1053942376819408950) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 1103478676466827296) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 8191237171017337569328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429905047) (lf 954848891365916700) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 9150611997831264501844) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1103509463866605616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 103914654638229) (lf 1117012562409111592) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819308721) (lf 1117018060370149476) (lf 12819308721) (lf 12819308721)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483)) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 9150611980239078457396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50032947060803) (lf 1130488178931875862) (lf 50032947060803) (lf 50032947060803)) (node (lf 199018987479138) (lf 8191093047033168429088) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 1187977) (lf 8456503307) (lf 1187977) (lf 1187977)) (node (lf 91882494582086001678942224) (lf 9150566947541339553850) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 1103473179177041956) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8781695115361749106744) (lf 2007267) (lf 2007267))) (node (node (lf 14563942549) (lf 8634112140179386712092) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651826838) (lf 1080981565830070358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 1103500668712976446) (lf 1777877) (lf 1777877)) (lf 1040505)) (node (node (lf 2080595991) (lf 128651317035048) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1130488177992351752) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 7010429357724455305228) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178801))) (node (node (node (lf 1122437) (lf 3260783) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 918834385984782390) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 1130514567211335702) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175177957) (lf 8560118002699601379364) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 85768349745180) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1116994970625966138) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1103509463061299236) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007253)) (node (node (lf 50029725442067) (lf 963869282075574312) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 1026940570264436826) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1130531063107223622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 954857687458938924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 1130514566271811592) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 8560027917512914272268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 9150404814656219037748) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 1103486371706159116) (lf 14430036163) (lf 14430036163)) (node (lf 9076870067985174806694) (lf 8191237155624174780436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 100064618266664) (lf 253969) (lf 253969)) (node (lf 15772115107) (lf 1026920777310273590) (lf 15772115107) (lf 15772115107)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 8560118003799113007142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230220957683957892) (lf 8633895967397272535068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 8412679184486756958292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1103486374122078256) (lf 122609976631495) (lf 122609976631495)) (lf 8121147481)) (node (node (lf 1286173) (lf 116554675683368) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 1117024657037197408) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099727) (lf 6125057697579801018376) (lf 122610245099727) (lf 122610245099727)) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3342681) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 9150548929844295155764) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777861) (lf 1103478675661520916) (lf 1777861) (lf 1777861)) (node (lf 136904835916005) (lf 7453376400973216923670) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 918836585008037946) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695949) (lf 1130507970812559392) (lf 1695949) (lf 1695949)) (node (lf 132507057856689) (lf 8781695110963702595632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805764245) (lf 8486484144393913319452) (lf 10805764245) (lf 10805764245)) (node (lf 135802102669463) (lf 9150639019429028773972) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 1130507972423172152) (lf 66526963769431) (lf 66526963769431)) (lf 2007277)) (node (node (lf 103914386137229) (lf 128649974775848) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685025441) (lf 9150666050922397696102) (lf 12685025441) (lf 12685025441)) (node (lf 15772459235) (lf 8191237149027105013768) (lf 15772459235) (lf 15772459235)) (lf 3162407))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1035926878798266420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1130493676490096662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245347) (lf 6494001601647080685604) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1204243) (lf 128651317035015) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1053944574500405306) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 1103483074781839396) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 8191327254005001420868) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 9150638988642703196188) (lf 12416458889) (lf 12416458889)) (node (lf 66524279136309) (lf 1026938371241181270) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 1130531062570352702) (lf 52232909840411) (lf 52232909840411)) (lf 991329)) (node (node (lf 6375596055) (lf 810742497369554988) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1130493675550572552) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 7969660049559096819724) (lf 128108474179749) (lf 128108474179749)) (lf 3309873))) (node (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 57727112241161) (lf 954863183003811894) (lf 57727112241161) (lf 57727112241161)) (node (lf 182524098199620) (lf 1103509462121775126) (lf 182524098199620) (lf 182524098199620)) (node (lf 15906676909) (lf 7969885242734605287460) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 1116978477548240924) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 954875279644983372) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1130500274633703462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147495)) (node (node (lf 85232590831888008332066826) (lf 1080962874132037672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325107) (lf 8855491117547673960538) (lf 12819325107) (lf 12819325107)) (node (lf 14832853205) (lf 1130525565817438282) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 10625756950164884652048) (lf 1116987273641721900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 1103509461182251016) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 7231952416195958210572) (lf 131407277777095) (lf 131407277777095)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1319071) (lf 1035922480751755308) (lf 1319071) (lf 1319071)) (node (lf 15369543813) (lf 1103464381473275916) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 7969885229540465754124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999397) (lf 963870382258569270) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832738507) (lf 1130493676758532122) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574827) (lf 8781623046772594769956) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295408787) (lf 8486276978811053899804) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112869908) (lf 1035940071327137868) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 1103489671985922086) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 102814874558611) (lf 100062001020968) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548475) (lf 1035953265466703968) (lf 1548475) (lf 1548475)) (node (lf 14832738461) (lf 1103512765085892696) (lf 14832738461) (lf 14832738461)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 1859747) (lf 918833286473154612) (lf 1859747) (lf 1859747)) (node (lf 127008023044291) (lf 1130525561656688652) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 7305649325995941199894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647199) (lf 126450682626059) (lf 647199) (lf 647199)) (node (lf 15704998050) (lf 9150611981338590085174) (lf 15704998050) (lf 15704998050)) (node (lf 7449862223) (lf 1103509462390210586) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 8191264187117543702566) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777044239291965446) (lf 918820092333621276) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1026937269984690260) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1130512369932877872) (lf 135804653068439) (lf 135804653068439)) (lf 1121531563521933528)) (node (node (lf 1279039888305635348) (lf 116556688949288) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 9150621013826612281444) (lf 12819325111) (lf 12819325111)) (node (lf 122610177917086) (lf 8781388844198808289288) (lf 122610177917086) (lf 122610177917086)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 1026919677798645812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908953) (lf 1103490770289606676) (lf 1908953) (lf 1908953)) (node (lf 136905372803301) (lf 8560262110191096102934) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288604689) (lf 1035947770123173978) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 8634031091878768312378) (lf 4228259887) (lf 4228259887)) (node (lf 16174915729) (lf 1130514567882424352) (lf 16174915729) (lf 16174915729)) (node (lf 974899) (lf 8781541992974418231352) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 1035913683048071196) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322663) (lf 981902372954128470) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 1103509464403476536) (lf 14564384981) (lf 14564384981)) (lf 1810621)) (node (node (lf 8117414157133615939724) (lf 1080989262411497512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104465954111648) (lf 1117021358905032810) (lf 104465954111648) (lf 104465954111648)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (lf 3408169))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 126456052375686) (lf 1080962875072053300) (lf 126456052375686) (lf 126456052375686)) (node (lf 129206375243971) (lf 1130504671606538262) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943819) (lf 8781397866791225835556) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 136348502573176) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8855473085556978401338) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 1103490771363348516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 8781623067663315697738) (lf 2056371) (lf 2056371))) (node (node (lf 972865490509791368) (lf 954857684640038952) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416639157) (lf 9150666042126304673878) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 1130525565414785092) (lf 122610379350171) (lf 122610379350171)) (lf 3227907)) (node (node (lf 14966595743) (lf 819749698637578284) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1103483072902791176) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 7969669056758351577100) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506485)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 1319057) (lf 1116987274044571692) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1103469879031496716) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7969669061156398088212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128457) (lf 981884780768084022) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1130504671874973722) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 8560081975002093977638) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147990677) (lf 810733701276532764) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 112158642536524) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 1103500667102363686) (lf 47834326425623) (lf 47834326425623)) (lf 16712130775)) (node (node (lf 120409073901723) (lf 102261024309288) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548469) (lf 125352782102624) (lf 1548469) (lf 1548469)) (node (lf 69825498701915) (lf 1130534363923857512) (lf 69825498701915) (lf 69825498701915)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 7896161325630509187124) (lf 55528357437477) (lf 55528357437477)) (node (lf 15637995717) (lf 1130485979774369812) (lf 15637995717) (lf 15637995717)) (node (lf 62129454227497) (lf 6789149499130388987926) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302673) (lf 9060728872) (lf 1302673) (lf 1302673)) (node (lf 164929764360204) (lf 1035927978309894198) (lf 164929764360204) (lf 164929764360204)) (node (lf 1958095) (lf 1130493677161185312) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 8781695105466144456742) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429642899) (lf 954848889352650780) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091763) (lf 116556689047636) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 1130522265537675312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1121530463204868280)) (node (node (lf 86322065875085) (lf 117656200593448) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844192414) (lf 1053967665586847844) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018337) (lf 8560036922513145774088) (lf 53332690018337) (lf 53332690018337)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 98964503003188) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874094915720) (lf 1103509461987557396) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1117024664621465828) (lf 7969903251635556663322) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1187981) (lf 136348502524000) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 981886979791339578) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1103509462792863776) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 8781560007372927746104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139159) (lf 85770363469852) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 9150566962934502342742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777879) (lf 1103490773108179006) (lf 1777879) (lf 1777879)) (lf 8523604031)) (node (node (lf 2214846487) (lf 1117019159478976552) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1130484879457419272) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 6124985642184786214924) (lf 57731139264581) (lf 57731139264581)) (lf 3457325))) (node (node (node (lf 9740061023700435124228) (lf 3506539) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 8486340043499488362550) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 1103490770423824406) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726117) (lf 8781442902787499622436) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 9150639005135377612858) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 1103500666968145956) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 9224480056518695862450)) (node (node (lf 972878685320413320) (lf 94566456066088) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622837) (lf 1080983764853325914) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1103503967784779846) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 12819095703) (lf 918828890439909420) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512599404548) (lf 1103489669972656136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616103) (lf 6789140486433576091660) (lf 61029942616103) (lf 61029942616103)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 819754094670823476) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 1130494775330652172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8781695141208057757862) (lf 6494001592850987663380) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550774947) (lf 8855419040162426601526) (lf 12550774947) (lf 12550774947)) (node (lf 15906480269) (lf 1130511268944838682) (lf 15906480269) (lf 15906480269)) (node (lf 110621361574202983892762670) (lf 7453313359374526644262) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295670933) (lf 810733703289798684) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 1080976069211586636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1103509463195516966) (lf 122610110881943) (lf 122610110881943)) (lf 16577650871)) (node (node (lf 981886983952629915) (lf 1117004865827602472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 1080992560946430048) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 6124985639985762959368) (lf 69825364451415) (lf 69825364451415)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 8043744285419708792884) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630345) (lf 1103472078591655956) (lf 1630345) (lf 1630345)) (node (lf 13282196226605860044840) (lf 7969786155846221561878) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1695903) (lf 1053942377423388726) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 9150666024534118629430) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 1130500274231050272) (lf 14966972615) (lf 14966972615)) (node (lf 16175194345) (lf 7969885249331675054128) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488019) (lf 963856088607408156) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 1026937271729553492) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130531061630828592) (lf 1777753) (lf 1777753)) (lf 2056429)) (node (node (lf 121506840682645) (lf 119855223881768) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819308705) (lf 8855491124144743727206) (lf 12819308705) (lf 12819308705)) (node (lf 7181475939) (lf 8781442887394336833544) (lf 7181475939) (lf 7181475939)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1026919679543509044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829040083011) (lf 1103469879702585366) (lf 58829040083011) (lf 58829040083011)) (node (lf 199018987479114) (lf 6789149504627947126816) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 11879587985) (lf 1117018060974129252) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 981886981804605498) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698586323) (lf 1130494776941264932) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 7969903271426765963326) (lf 2007251) (lf 2007251))) (node (node (lf 12416360585) (lf 9150620974244193681436) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 1117010363385905238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 1103503967247908926) (lf 16711885013) (lf 16711885013)) (lf 1040497)) (node (node (lf 4228112411) (lf 1117024657037197352) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1103469878763061256) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 7231790286609372577804) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3211569))) (node (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (node (lf 57727649128487) (lf 8486421108292781178934) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 1103500666028621846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177933) (lf 8781478931584518651940) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 1026906483658653724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 7896161338824648720460) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1103512761596231716) (lf 117112149942421) (lf 117112149942421)) (lf 2007221)) (node (node (lf 50031738724379) (lf 98962489376808) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627486793778) (lf 8634112174264247173210) (lf 172627486793778) (lf 172627486793778)) (node (lf 9224371956933029609626) (lf 1103512763877933126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 1318945) (lf 1026915279752134700) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 1103500665089097736) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 6789149493632830849036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 819754096684089396) (lf 1368227) (lf 1368227)) (node (lf 15503777987) (lf 1130507969470382092) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 8781532965983954173972) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 100059182333963) (lf 385041) (lf 385041)) (node (lf 12483657890) (lf 1053942375477149750) (lf 12483657890) (lf 12483657890)) (node (lf 6375989323) (lf 1103500666297057306) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 8781478932684030279718) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8855401042256591503444) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1130507971886301232) (lf 122609976631447) (lf 122609976631447)) (lf 8121032793)) (node (node (lf 18143888236565) (lf 1026937269984591912) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 131949851967584) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099679) (lf 6493992579054663139336) (lf 122610245099679) (lf 122610245099679)) (lf 3227927))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 963869284760207412) (lf 125906229436549) (lf 125906229436549)) (node (lf 1908933) (lf 1130500273425743892) (lf 1908933) (lf 1908933)) (node (lf 15638257893) (lf 8191246163922941165590) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 8486421110491804434490) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174932173) (lf 1103489671583268896) (lf 16174932173) (lf 16174932173)) (node (lf 16175177905) (lf 8560172056890246201400) (lf 16175177905) (lf 16175177905))) (node (node (lf 10134659209) (lf 8634058096983858167836) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841255) (lf 1053958869493825620) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1130511270958104632) (lf 66526963769429) (lf 66526963769429)) (lf 2007261)) (node (node (lf 121506572181645) (lf 131948912312360) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416589985) (lf 1080990362862747750) (lf 12416589985) (lf 12416589985)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 8855491096656953032756) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1103473178237517846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 6789149506826970382372) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 128651921178730) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 1080966172667281466) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1130504672546062372) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 8781695121958818873412) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 1053928083168247836) (lf 14563942537) (lf 14563942537)) (node (lf 66524279136297) (lf 9150621006130030886998) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 1130534361105285182) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 925793)) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103473177297993736) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 8191020978444014092300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 31339370061861) (lf 8634031089679745056822) (lf 31339370061861) (lf 31339370061861)) (node (lf 182524098199564) (lf 1130531059885998102) (lf 182524098199564) (lf 182524098199564)) (node (lf 15906480301) (lf 7969903257133114802212) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931262867980292) (lf 85770363011100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 963882476886474828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406036) (lf 1103483074916057126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147479)) (node (node (lf 85232590957989897410068490) (lf 1116991671687872552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 9150639022727563657306) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 1130534361910591562) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 10625756950164884652048) (lf 94566456492076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295867589) (lf 1130531058946473992) (lf 14295867589) (lf 14295867589)) (node (lf 131407277777063) (lf 7305739392490930634764) (lf 131407277777063) (lf 131407277777063)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 1053936879261270060) (lf 10805813393) (lf 10805813393)) (node (lf 125908377247941) (lf 1130485979237498892) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 7969903243938975268876) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112224777) (lf 8634040096878999814198) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480331) (lf 1130494776270176282) (lf 15906480331) (lf 15906480331)) (node (lf 62129856929871) (lf 8560289139485441769508) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626131) (lf 774704906270769180) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 1053954470105055308) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775721031) (lf 1103490771497566246) (lf 52232775721031) (lf 52232775721031)) (lf 7986798647)) (node (node (lf 120409073885339) (lf 1026920777309929512) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 1053967664244621408) (lf 12685107381) (lf 12685107381)) (node (lf 995415378645057692) (lf 1103509466953613406) (lf 995415378645057692) (lf 995415378645057692)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1103509461450686476) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 7969732112650693017622) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647215) (lf 131950455947304) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1026920779055136822) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1130531060154433562) (lf 1695947) (lf 1695947)) (node (lf 131407344877774) (lf 8191327237512327004198) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84023517546408279781031942) (lf 9150503880653881835548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855654) (lf 1035944469373648980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1103492971191943216) (lf 135804116066455) (lf 135804116066455)) (lf 1121531563521933496)) (node (node (lf 1279038238836817932) (lf 117654187327528) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 1035953267077333092) (lf 12819325087) (lf 12819325087)) (node (lf 122609909481630) (lf 6494001586253917896712) (lf 122609909481630) (lf 122609909481630)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1053941275965521972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777801) (lf 1103500665894404116) (lf 1777801) (lf 1777801)) (node (lf 16175145189) (lf 8781623039076013375510) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940489) (lf 119855828156506) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 954865384040333370) (lf 7449485359) (lf 7449485359)) (node (lf 1974417) (lf 1103500666699710496) (lf 1974417) (lf 1974417)) (node (lf 811091) (lf 7969903268128231079992) (lf 811091) (lf 811091))) (node (node (lf 14563942551) (lf 1053928081825988636) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322647) (lf 8412697199984778100822) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 1130534360702631992) (lf 136903762043093) (lf 136903762043093)) (lf 1126034063100707004)) (node (node (lf 8117414157133615890572) (lf 1117018059967332392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103366442483872) (lf 1117024657439916144) (lf 103366442483872) (lf 103366442483872)) (node (lf 15772442819) (lf 5682263784414951669772) (lf 15772442819) (lf 15772442819)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 1116991672091082804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 1103486372377247766) (lf 129206509461699) (lf 129206509461699)) (node (lf 15772442827) (lf 6789194542823244169252) (lf 15772442827) (lf 15772442827))) (node (node (lf 12013707411) (lf 136347898544139) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9150620990736868098106) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8781695125257353756746) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429716) (lf 94564442800168) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515703) (lf 1080981566769725526) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 1103509465208782916) (lf 121510733373595) (lf 121510733373595)) (lf 3252619)) (node (node (lf 10671579287) (lf 8633913990591875072044) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1130504670667014152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8191029985643268849676) (lf 1892455) (lf 1892455)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 7527091336166825705524) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1130491476795719692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 6125057704176870785044) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999369) (lf 8412697182392592056374) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738501) (lf 1103486372645683226) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291535) (lf 7010591501604692099110) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295474325) (lf 8412526031313100505116) (lf 14295474325) (lf 14295474325)) (node (lf 103916265447589) (lf 1026932873683042380) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1130522264866586662) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 120409073868947) (lf 1035930175722176552) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548461) (lf 1080990361923141728) (lf 1548461) (lf 1548461)) (node (lf 69825498701911) (lf 5460866824533992112136) (lf 69825498701911) (lf 69825498701911)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 954862083492184116) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277897) (lf 1130488178797658132) (lf 13356277897) (lf 13356277897)) (node (lf 66527500738601) (lf 7969741119849947774998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695889) (lf 1116991672695062580) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 8855491097756464660534) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 1103473178908606496) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107241) (lf 7305739412282139934768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 8412670146501176623132) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 8486529211176512684116) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1103503966308384816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056427)) (node (node (lf 103914386186389) (lf 119853210615848) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819341497) (lf 9150666049822886068324) (lf 12819341497) (lf 12819341497)) (node (lf 6510338081) (lf 8781397851398063046664) (lf 6510338081) (lf 6510338081)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 8486529193584326639668) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1130531059751780372) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8781623041275036631066) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 136347495694347) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8486484160886587736122) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1130531060557086752) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 8191327247407931654200) (lf 2023669) (lf 2023669))) (node (node (lf 10805747849) (lf 9150611967044938924060) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 1026938369496318038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 1130512370872401982) (lf 16711885015) (lf 16711885015)) (lf 69826438225983)) (node (node (lf 4228128799) (lf 126452293746728) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1103464381204840456) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 6493920523659648335884) (lf 57731139018789) (lf 57731139018789)) (lf 3506477))) (node (node (node (lf 1188972292462395396) (lf 3539307) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241189) (lf 8633913996089433210934) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 1130512368188047382) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726093) (lf 7231952429390097743908) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1053944575842664506) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 1103503965503078436) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2040053)) (node (node (lf 1269787) (lf 819754091852234792) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1117012562409160794) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1130525565549002822) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 14966579351) (lf 954857685445673004) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 1103490769484300296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 8412535051706494795828) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1130500272888872972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 6789149498030877360148) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918828892453732493) (lf 3539327) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15772000419) (lf 9150566945342316298294) (lf 15772000419) (lf 15772000419)) (node (lf 8707854107422429315212) (lf 1103490770692259866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090855) (lf 7969822193439333613606) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 8043600157037493141532) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1117004866230616140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1130531060959739942) (lf 135804250415303) (lf 135804250415303)) (lf 1117028512710705334)) (node (node (lf 981886983818403986) (lf 112158642372648) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12684992669) (lf 1117021358502264928) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 6493920521460625080328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 963869282746941492) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143175) (lf 1103473178103300116) (lf 15638143175) (lf 15638143175)) (node (lf 13282196226605860028456) (lf 8191183113528157863958) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 113260302041222) (lf 1053944576446644282) (lf 113260302041222) (lf 113260302041222)) (node (lf 11611185293) (lf 1080963974583681078) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 1130504672277626912) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 7969903263730184568880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 9150548916650155622428) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9150621005030519259220) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1103512762401538096) (lf 53332287348821) (lf 53332287348821)) (lf 2056413)) (node (node (lf 103914654638221) (lf 125351037239336) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819243169) (lf 9150639029324633423974) (lf 12819243169) (lf 12819243169)) (node (lf 7181492323) (lf 8191183105831576469512) (lf 7181492323) (lf 7181492323)) (lf 3244321))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 88859811120682653817520134) (lf 8634112153373526245428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1130491477466808342) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018786078794) (lf 7969903254934091546656) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1319057) (lf 126452897923174) (lf 1319057) (lf 1319057)) (node (lf 11879686289) (lf 1026922976333529146) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 8191246189211708604484) (lf 2007219) (lf 2007219))) (node (node (lf 14563844233) (lf 1035913684658733084) (lf 14563844233) (lf 14563844233)) (node (lf 1515577) (lf 117656200675414) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 1130525565012131902) (lf 2040025) (lf 2040025)) (lf 1040481)) (node (node (lf 6375596059) (lf 131949851967528) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1130491476527284232) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 31338833174537) (lf 9150503894947532996662) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1103503964563554326) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 7453367401470543560740) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 1035913683047612444) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 954875277631717452) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 50031738740763) (lf 1026919677798285352) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 8855473103149164445786) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 1130534361642156102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 53328528777233) (lf 1053936877919010860) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543875) (lf 1103503963624030216) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777123) (lf 8191102043237306908684) (lf 131407277777123) (lf 131407277777123)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 837768493180338228) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 1130512367516958732) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243941) (lf 7969903248337021779988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 116557292929064) (lf 647185) (lf 647185)) (node (lf 15704883362) (lf 1080963973644025910) (lf 15704883362) (lf 15704883362)) (node (lf 7449731147) (lf 1130522264061280282) (lf 7449731147) (lf 7449731147)) (node (lf 131957436268774) (lf 8191237165519779430438) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10256632915856606773254) (lf 819740902544556060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638441930791) (lf 9150548947436481200212) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1103489672657010736) (lf 118211661586583) (lf 118211661586583)) (lf 8121032761)) (node (node (lf 18143888236557) (lf 1035944469373550632) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 136347898544224) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610177982670) (lf 6789140484234552836104) (lf 122610177982670) (lf 122610177982670)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 981883681256456244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613961) (lf 1103486372243030036) (lf 1613961) (lf 1613961)) (node (lf 136905372803303) (lf 8781541974282720559126) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 1080981567373705302) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 8633995063081749282874) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974479) (lf 1103490771094913056) (lf 1974479) (lf 1974479)) (node (lf 16175145137) (lf 7453376419664914595896) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416376981) (lf 9150566931048665137180) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841239) (lf 9150666041026793046100) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549291054346977364) (lf 1130512370469748792) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2007229)) (node (node (lf 6936696433977169445004) (lf 136347495694376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104466222612656) (lf 1117019159881777254) (lf 104466222612656) (lf 104466222612656)) (node (lf 15369789603) (lf 7969903241739952013320) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 1122439) (lf 3178857) (lf 1122439) (lf 1122439)) (node (lf 100066766635142) (lf 9150639001836842729524) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 7969741127546529169444) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812111379) (lf 128651317035019) (lf 1812111379) (lf 1812111379)) (node (lf 131953275011216) (lf 1116994970223116346) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 1103486373316771876) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969903275824812474438) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 9150666010240467468316) (lf 14564139169) (lf 14564139169)) (node (lf 66524279119913) (lf 1035945570495938646) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558297154224275482) (lf 1103490773510832196) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3187075)) (node (node (lf 10805829787) (lf 810742499382820908) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1130494775062216712) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 8559955859918876213260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 1130534358420930582) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855504637150434525356) (lf 8191264186018032074788) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981046450943836164) (lf 6641602571436743295004) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 9150548943038434689100) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130504672680280102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147447)) (node (node (lf 87421711769747) (lf 98964502642728) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325083) (lf 1053962168028708954) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 1103503968992739416) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 1297089471455674384) (lf 9150611975841031946284) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369609413) (lf 1130534357481406472) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 8191183108030599725068) (lf 135805324288199) (lf 135805324288199)) (lf 3244351))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 1319069) (lf 9150666019036560490540) (lf 1319069) (lf 1319069)) (node (lf 125908377182341) (lf 1103466580496564236) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 8781623033578455236620) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339370061833) (lf 9150548930943806783542) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980237) (lf 1103478676064174106) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574823) (lf 8781695104366632828964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 1080976068271931468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1130512369261789222) (lf 52232775720983) (lf 52232775720983)) (lf 7986667575)) (node (node (lf 102815008776339) (lf 1116992771199516712) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 1080989262411497568) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1130534363252768862) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 9150503893848021368884) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486466157489704943750) (lf 1130534357749841932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 8191093041535610290198) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 131948911853579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8634112154473037873206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1130534358689366042) (lf 1695943) (lf 1695943)) (node (lf 1974385) (lf 8781623047872106397734) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 918820094346887196) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 1080980466318442580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1130514568956166192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121531563521802424)) (node (node (lf 88521223397525) (lf 1026938369496236072) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 8855491123045232099428) (lf 12819292319) (lf 12819292319)) (node (lf 1004422578034032798) (lf 6789149491433807593480) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 1080962874132398132) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1908873) (lf 1103503964429336596) (lf 1908873) (lf 1908873)) (node (lf 16712016101) (lf 8191093043734633545754) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715085) (lf 126450683084811) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 8043744288718243676218) (lf 4228243495) (lf 4228243495)) (node (lf 131955221430416) (lf 1103503965234642976) (lf 131955221430416) (lf 131955221430416)) (node (lf 811059) (lf 8191264197013148352568) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 1080949679992864796) (lf 12416376969) (lf 12416376969)) (node (lf 135801968320663) (lf 8486484176279750525014) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 1103489673596534846) (lf 14564384981) (lf 14564384981)) (lf 8523735135)) (node (node (lf 1302559) (lf 125352782102568) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1130480481410842632) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 5903624713299868942348) (lf 15772442787) (lf 15772442787)) (lf 3375405))) (node (node (node (lf 9740061023700435124228) (lf 3441003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 8043618185729653817398) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 1130507970141470742) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234498250) (lf 8191147092427720228900) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161191059) (lf 774704900767809564) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 1035930177333149754) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 1103492970386636836) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 8781695132953935151192) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 1035922479140667432) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 1117010363788755030) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1130514570432561222) (lf 122610245066955) (lf 122610245066955)) (lf 3260675)) (node (node (lf 12819095707) (lf 837764097147093036) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565911115702338) (lf 1103486371437723656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 57731273482311) (lf 6051252709085342334988) (lf 57731273482311) (lf 57731273482311)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 7896026217641687826484) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1130493675819008012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 89464347826477860678582308) (lf 8486484158687564480566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13758931085) (lf 1130507970409906202) (lf 13758931085) (lf 13758931085)) (node (lf 110620845065368920025317422) (lf 7231952430489609371686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925125) (lf 8486313007608072929308) (lf 12147925125) (lf 12147925125)) (node (lf 103915996881045) (lf 1053954471447314508) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1103503965637296166) (lf 119311441748167) (lf 119311441748167)) (lf 16577781975)) (node (node (lf 837756402579759250) (lf 102263037575208) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548445) (lf 1117019159478976608) (lf 1548445) (lf 1548445)) (node (lf 69825498701903) (lf 8190984947447971807240) (lf 69825498701903) (lf 69825498701903)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 9150539922645040398388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777863) (lf 1103469879568367636) (lf 1777863) (lf 1777863)) (node (lf 66528037642281) (lf 8191102048734865047574) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302663) (lf 98965107228724) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 9150639002936354357302) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 1130494776672829472) (lf 14966972619) (lf 14966972619)) (node (lf 16175194349) (lf 8560118009296671146032) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429708439) (lf 9150539909450900865052) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957911) (lf 8855464092651374805076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1130525564072607792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 88521223348365) (lf 1035947767908483112) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819341473) (lf 1080989263351119972) (lf 12819341473) (lf 12819341473)) (node (lf 6510288929) (lf 6789194527430081380360) (lf 6510288929) (lf 6510288929)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 8855464075059188760628) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1103466581167652886) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 6125057710773940551712) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 9060728928) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 8634058113476532584506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1130534359092019232) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 8781623057767711047736) (lf 2056437) (lf 2056437))) (node (node (lf 12416458901) (lf 1026906485403975708) (lf 12416458901) (lf 12416458901)) (node (lf 9076626847213796245654) (lf 1053959967663194198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 1130514569895690302) (lf 16711885013) (lf 16711885013)) (lf 14093884494345342271550)) (node (node (lf 6375612447) (lf 1117021358502264872) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1130485978969063432) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 6789068428839538032652) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522861))) (node (node (node (lf 1188972292932182022) (lf 3162479) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 31339370061863) (lf 9150422830154240180278) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173398221003) (lf 1103492969447112726) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726061) (lf 7305739405685070168100) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 981870486713860124) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1080966173606936634) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1130525563267301412) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007269)) (node (node (lf 50029859676187) (lf 954862082686615592) (lf 50029859676187) (lf 50029859676187)) (node (lf 2039993) (lf 119855223930970) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 1103509465343000646) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 14966841503) (lf 9150539918246993887276) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565911115702276) (lf 1130512367248523272) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029808136231) (lf 8191093036038052151308) (lf 61029808136231) (lf 61029808136231)) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 8486322028001467220020) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1130504670935449612) (lf 13893165251) (lf 13893165251)) (node (lf 9076870068535266164902) (lf 7231979442191768993812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 819740903148535836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772115117) (lf 981884782781349942) (lf 15772115117) (lf 15772115117)) (node (lf 1695823) (lf 1130512368456482842) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 8191183122324250886182) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136348821) (lf 8486322014807327686684) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 963886874932985940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130534359494672422) (lf 119311441649815) (lf 119311441649815)) (lf 2039929)) (node (node (lf 981886983952621714) (lf 963886874261880872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 128651317035104) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 8191029983444245594120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 8634040095779488186420) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 1130494775867523092) (lf 15637995657) (lf 15637995657)) (node (lf 132506789404901) (lf 8191237156723686408214) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 1026937272333533268) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 1116992771602710582) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103486373048336416) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 8781623053369664536624) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026205551422750854) (lf 963856090620674076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 1035944470984310868) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1130534360165761072) (lf 66526426882133) (lf 66526426882133)) (lf 2056381)) (node (node (lf 121506840682637) (lf 126450683084840) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685090993) (lf 1053968765098475622) (lf 12685090993) (lf 12685090993)) (node (lf 15504023779) (lf 8560117987306438590472) (lf 15504023779) (lf 15504023779)) (lf 3277089))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 9150620987438333214772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 1103472078725873686) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 8781623044573571514400) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1450129) (lf 126452293746699) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 1035930175722487866) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 8191264203610218119236) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 8855491083462813499420) (lf 14564139157) (lf 14564139157)) (node (lf 31339772813353) (lf 9150611998930776129622) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 1103509464806129726) (lf 1794139) (lf 1794139)) (lf 991345)) (node (node (lf 4228112407) (lf 136347898544168) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1103472077786349576) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 7453151215494289850380) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3260721))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 57728185999399) (lf 918834387998048310) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 1130525562327777302) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8191237164420267802660) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 1080949679992406044) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 9150539935839179931724) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1103478676869480486) (lf 121510330671253) (lf 121510330671253)) (lf 8523817079)) (node (node (lf 85231410240267290920763402) (lf 1035926877187244072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285393434) (lf 1035947769519194202) (lf 172627285393434) (lf 172627285393434)) (node (lf 9224371956382669815962) (lf 1103500669518282826) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 1297054836638056464) (lf 1080958476085887020) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289283) (lf 1130525561388253192) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 8191147079233580695564) (lf 135805726957799) (lf 135805726957799)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8633913994989921583156) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 1130514566540247052) (lf 15503843527) (lf 15503843527)) (node (lf 66527500755045) (lf 8781623037976501747732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 117656804573224) (lf 385035) (lf 385035)) (node (lf 15704998060) (lf 1116992771199860790) (lf 15704998060) (lf 15704998060)) (node (lf 6375989319) (lf 1103503964831989786) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 8191246172719034187814) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10256777031044682629126) (lf 8633913981795782049820) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930775) (lf 963886876946251860) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 1130511270421233712) (lf 135804653068487) (lf 135804653068487)) (lf 66527500640313)) (node (node (lf 15944730714125) (lf 1080980466318344232) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832476190) (lf 8634112179761805312100) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1004422578034032798) (lf 8191093033839028895752) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 8634058110177997701172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564237449) (lf 1130507970007253012) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 7969903249436533407766) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731785) (lf 117656804900950) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 9150503897146556252218) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974477) (lf 1130512368859136032) (lf 1974477) (lf 1974477)) (node (lf 1085498367919587504) (lf 8191246182614638837816) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563860629) (lf 981870489130188828) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 1080980467258097748) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486510676) (lf 1130522266074546232) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1941725)) (node (node (lf 8117288054694580748428) (lf 8456503336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 104466222612640) (lf 9150666053121420951658) (lf 104466222612640) (lf 104466222612640)) (node (lf 15772475619) (lf 8191327221019652587528) (lf 15772475619) (lf 15772475619)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 126455045701766) (lf 1053941277307781172) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 1103478675795738646) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 8191102056431446442020) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 1117024658043895920) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 102263037886522) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 8781623065464292442182) (lf 2056419) (lf 2056419))) (node (node (lf 14564139145) (lf 1080949680932519964) (lf 14564139145) (lf 14564139145)) (node (lf 1405189058262908968) (lf 9150639020528540401750) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1558295504352788506) (lf 1103500669115629636) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195139)) (node (node (lf 10805829783) (lf 8633895976193365557292) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 8781316788803793485836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565))) (node (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 954863185017077814) (lf 57727649128485) (lf 57727649128485)) (node (lf 182524098150412) (lf 1103469879971020826) (lf 182524098150412) (lf 182524098150412)) (node (lf 1957999) (lf 8560199067492894195748) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 774704904257503260) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 963882478899740748) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1103486373450989606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800679)) (node (node (lf 102815008792731) (lf 954863182198259752) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824091) (lf 1080983765792981082) (lf 12550824091) (lf 12550824091)) (node (lf 14832804045) (lf 1130525566756962392) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 10805829789) (lf 1026915281496997932) (lf 10805829789) (lf 10805829789)) (node (lf 15369674949) (lf 1103463281961631756) (lf 15369674949) (lf 15369674949)) (node (lf 135805324288167) (lf 8560117989505461846028) (lf 135805324288167) (lf 135805324288167)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p33726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407644087ba9fcf030405e8bc69f87099c1388bd89f5f1ed47ccc8810ee91d9602c82711f5d11267d182c51f6a40943b28fc3089207ac7ba83b3190a32bc0e48147027a2f7461b805503363e62224cfb51f861d943978c5d0892072c0ec9021195d3f0e398872d00ee32140f38fe68ecb030c80e8cae88933f0c7da8c5d00ae3e8c81282c5014e1e2c3b2879b202e015c398872d05460854669827d04fe2f7468a8449086e34346838509023d3f0e7da8c5d00ae3e8c81282c50e621cb414f82a3201a0a940128215195e3e3466980c30396321403b8fc31ed62f743549029888e3452813c19903ed4096397872d093a1284811cd091e42341a810cf031a21407e02b80a71f9a049280ec0c1203705645ee501781b2037c80b501991261fc26b8c5eb0bde35c280bcf8d1909405605983aaa0271cbc3968f2108de121c60e5011818603045ea500f839607446404aad8e5a2ac45568687154d1f763ee8300a01b1cc437186d703c20ecc1a783aaa01734242f78d66a013223c3bf4f6b9ed60b42803c72f0e5a321464c85ef1e42325a802c75115d5400e2e88f7d8d963df442550018092023a7e5cfcb0f753c662598f189fff07240ce80a701023ff63c3888d0ef93fee05e82a705a13f1e01f808e95c31cc43968ae70d062b823b5c49d0942359a3aec7b90f7e1d743b58771102e3f1a7fcc78b014d3fde05387870f161d743b2877110263f1e7e3806a9feb029c207878b1fe722044094ff1856a0a7a7f7c7bf108a205a7f6c05900b6341a7f5c20d05453fa61e6850d08293c663978f189fcf3d3c7f2c02505453f8e7d88cb29fc31cbc396849d09423f7e6938f211a453f767d08f728ed3015c3b44fdb992e3c8464c4fd980ce000c08e4fd78e5e3c0a7eac05702393f4e25280b49fa33f3405347698ed2029a7e7c8810f353f363cd8fcb91021e2a3b4c7690f191f663b587d89f93322c1438bd09f8f001c2074fc5911a1e5a7e1c057006602fc7e0c0671ecf029c7b387709f7f1cdc1e24fbd80c20cc412e47a990e61ea27ddc20707893ed6398872d1ee13e8e398872d0ec23dc610d82a29ea33e743d847619f6a33d468b876104d609b45fe84471b151d867da8cf51a2e083c02c8f73054a1cc43b080990142071c7b88ccf076a34dc1d58d4586363eb23b0c7611ee635141588d368ed31da43ce811c9a8b3ed467a8d17041e3dcc15287310e5a0b0415180251f1a329c03b8fa31f72030c0608ccf17fa07841d98f511a893e8e398872d054600847d184971ec602d40f78d869f730b047dbc0591ed93ed63b082b51ee53e2e12e831b02393e0e7c187b89ea301640a08c7d1ea20c840e88f8a9f67074408e4fb183523e527d7c03100cd3eb61678f1f04a13eae44687b89f531cc41d58fa786ca0f123d2c88f0f491d867b98fa10e621cb415782a3004a3e3467a8f731f420ed41528c270072333c05d8f7100ea329c0ce807f0efe1d847d2c7b303ed3e8639b87330e621cb47d04fa39ee61cdc39987310e5a0b540658fa1857e3e7e10a82a29f3b22344074f9b814e1e9444787889f3307dc7cbc0a71ece1ec27cac7310e5e064a7c9c73107553e4637186d700be01841a78f609f1f1d743b880669f1b079c7a74f8b823a09447c4c79d10e61ef27c3c11d00ce3e163cb8f83911a1dc27c0c88f0f293dfe35e82dc9efb224c43c4f7b890e11ba7a8c0d901be3d427bcc76b0f7d219644888649eef1efc053876b0f1d3dd6398872f1edd3dce398872d053d08fe11f801b048d3dc60e387310e5e07240e58ca718fa3dbe07481969edb0b3c7b5c0a71ed31f447b3c88d0f0d3d96023808e9ec71cbc396849f093635d47908d7a9ec31cc405783aa9ebf1d444b54f5d8e623d6e05583aa9eb301847abc21304b93d56030821304bd3d4e00e802904793d467a78ca6940f282c3a98a069e9f1cc439781969e9b1c4c1b2813105e60d323f6c6f107f615fc27c476d8eda1fb243dc87b0fe13d2e37885450e4d3d2610e821f0dd5021e1c78583010d3d1e098834e9e8b22147a1c8910fb93d0637982e906253cfe38686ed06ce1c9a79ecf0d00550db61c4810b06d91f9e44987e686db1bb4175836d06253cee37884d10a8e160408684fa90f7224c3ed484190f61b2a3d5c7ab105b221c416483b81aa0f123b7c76f1076156a3fbc84110921fda79cc89310753cde376863d0e453cd639883811e670bdc14e4f318f561f7e44387de9e5f0b6c05a4f2d84460a72043c209010e070a795c38f0e893ca626584ea9e4f085414e4f25842a0acc14d4f238a421464079452f87ae14ba790c4ad07ae11ca78fc7b9111a1f4278ec0ab015a168a78dc4b303da3c66290859e8ff722343fd4f17871a1d1278ac8151e2721cc3ce4f11870a0bac1884f0f816200aa786c21704321baa785c4b701693c2625481e30b3d3c1e38487288e571bb43954f058e5a1cc45764231820208c4015452f895a11aa294c52f0db614a277fcbf10ab22fda2d0c3d11dfd16762d080b30b393c0e0f18f018952168a77fc4811dfb12942354efb847608d40154ef98cf61b843698ef78b060e543a24ef58b061d12779c21b05352136448884c9de31ba436d81e503ce0d32777c4550abd3bb630682649dd71b9436d825d0c292c6e58d8b270a6e2d4258dc5390a762c6a774c4d509ae00aa132c21b04c9) (ReplayFast.packedGroup 6 0x7ec7a7802504ba07cc396836906de297c3f88bc319a608a450282d7209d07ee191839b03e622cc39b87350e5e1cb439881fb038a256c0ca802504ba30dc0d08c1283f707a4055832307363dd439b839703e60f0445986cf0e5e1b8c36f87330e5a1cc40fd895b032a009400c825d011e024461b82b9062e334c52f822d01ee2eac59d84050bc107ee191872d0736236446e8737072e07cc1df81cd0332098c61b8a551a22036c0af8bdd017e07dc0fd87b51f9e047a131c32307360b9439b839703e60f0416683bf06aa22cc36786e30dbe1ccc39682631eae0c5c52f8a8513be08a467783010fc20dbc5bd88770f8a0a3c30d862d0bba2eaa542c8b31eae0c8c1cd82e5059a1cb416b8bc1150a2eac116862b06020a3c3f088770f892a1636786df0e6618ec2ee4a7b8c72296c53d8c811eea31541918fb5195d29ee46d86390e9e22cc53d8c2d1eea07747a78c2b004a0c8c12e8c3694f71cbc39890570e9e18e41cd88db14f61cd4367872d0dc2081c4ad836902ba297c27d80f7167529ee4e887370d9e1b8c396831319160d5c52f4a5b8e5e1cb43988ab115222254103820303262a6c2c58f031941225639b8639072e0efc396889491b718e43a7872f0e62236c7ba80e3032a3d3c0d381e914b516463968a8507362d820fdc72f0e5a0e641cd8b7d0b1216447cb81fa94b71cdc1cb83bf0e5e1b5c39686e1021a0dbc0ab852b14b60e6c5be8b3b17862d845cb85370b1235fa52dc72f0e5a2ac45488a7b155e2a142c985371afd295636b86e10a561cb462e8caf1a22343428385ab169d236e31c83970e6e236c1de814f0781236e31c83970fd62f443a788b313a2236c13a828114a9236e31c83970fd62f445678c510e9e22cc645836f14b522ce39688db073622ca52dc72d14b6411c5584a5594aa320a52dc74f0c722744396839b06462f0c6428f5719060a1465286bd209d1fae39b814d02a60efa3a7c639072e1d3c52d8c510fd62b3e39b813d02720efa52dc74f0e5a1cc47828639072e1cdc3978f7514b6247c0c98195015602cc0f481dd0032038c63b83c118aa30ac3a681a118fa301435082d7011d296e7ba874f0e5a3c1431c83970e6e1fac07181a71e9e0f0405981e918ee1d3463e8a1f8d6e1a823f5c7310e5a1cdc36786e30fd6287c1b48312916b108429847eb8e9e1cb43988a6d1e0a27441ab8acf18c51d3e396873114da3c1431c8397063e2b3c39b872f0e622e9c64546398e5a1cc431c8f0514da1fac3a788b514b52b0e215852c94b72b6469c48b58e5a18e439887eb143e29b4782874f116a274452d904915852b6639687311e0a2b3e1b7900495871cbc3968731159e3c1439b87350d9e1b846458c2d0766070448f80f7158613ec2a3904315b1296e8188c8b0762322452d8c8304ce3ed46424a5ba0620ec46448f57190a09c40a98bd08fd71cb4398863914da1cdc36786e306d20c4418987eb14b6323a3f5c7310e5e1faa31cc6390e5a2ac43aa8a9a974f415c1df489595621d441b78aae8c7318e482f87370d9e1cbc3718731112a296c6478d39077e07743a7819701c60c4a5cfc1e10755296e7b08f9303ce07ac6458c51064229567ab8c84912b1cc444a83ab112a417c0f381ef14aa328244ac3690c72417c64788951a360eec3f881e91aaa29561b7875116f51fc63978731032e064c39b8735004a006407187f10479225639b872f0e620b3482b83c08fe716ac28385870a562d3a3f8c2b9038918e639b86cf0dc618e41b483108fd7040408581948c73417c31c874f93a21cb41ab86438eaa291231cd05f0e060b944e886cf0dbe1ccc39687510e9e0dd43f887f31126221c3ed87eb06020c94116826d04ce093c31c8ba9176a177431b8753177d18e636786d70e5a1d4c31c87251ab20ec469946398c722e7c3218bb28c7318f431c8ba68e9f417c3a8872d14ba1c0c17289d10dbe1b5c396875306ea296c3f987f9110e20143f58895064a0924127906114aa1d3c31e867f0c214186397872d147e162c522505f85ca274436786df0e661cb482f8bc30dfa0d6c8308a5f06ea1fc43f98893110e1f6c3f58301064a0894116824f17562edc2ee87570c6e2f02830c3690e6e1b3c3719060a0bf1cb43978b7d13a21cdc36786e30dae1cc482f835506ae1c9c52f854d06262d842ce8b970202042c2c481951941418669c8c8b20620c4a82fc73106de34e48248c8a96f71cb45e1872f16f6162c5ca505d82720d3282dc78f014d41666478f7518cd415e0ee82070325410e2ce904298c7318c7ba8c8a9057224441549d18e5a27443aa89b893cb0b8c18149df8e5a1cc44ef89e4a0ab0164829c72d0e6241467f5825093bf28141cd89dea09f1d5c5e0504d85c60c02825cd4f093a356a824c1e70755411e3a88aaea08b07747d850438b1632827bac1e51ee940fe3978731207d41063978731005e00c460d8c3f207f038c0d58194a07b123c049503b8e5a12ac35986a08f2b1e5444787729dff3bfc5e8503989561a9281bc4ab016940d625b85a2a047127c24d9022a06709f46694fc7818a3f1a818c0e31f1940be0558f64986330c48178c0103363022817c1a1033a30b2618cc311902067c606502d8e620d941d5502b894a11ca807d00f18a2072462a4fb98e621cb414f82a51f714086397872d08de404c23a802f0101)) (q (ReplayFast.packedGroup 6 0x3ef46a44fc98e5a1cc47f54fbd891e02423d3c72f0f4e22043cd8faf823e3e96281859c9f2700bc7c94255817e114c0e380b300aa1cb4135820f195632fc1648845194e1efc12a4f97817e09c41608caa84ab09542f286a49f27067403f4f8793be33d27b0c0bf038e01546558067058200cc54d8ace9eaf01540344a3f943e356a229c45303d228fc7da8d10947f114c0ee81e7038e02cc02a872f0e5a1cc47da8a3f1a0232bc66b8f051ee60a8c1528025005208540ca847319a6066468480791f4a223c3bf807f18262a6c67c82c304fa3db27a2c6b719f13c160178031182640fc61b4f0180aa00d40344cd78e5e1cb48114ba781820b4a558c1c7176d114e0ee81e903ce3dd40e3805508a62ac462a8c6718ee02fc1638b6119ae2e9c053878b11021eec829826b1ab3277c62c4cd783ce077459dc73707812ac60ee806515622cec05f901119652cee5588b3b04e233361358ace9677114c0e38b3b058e32ae02a8cbf108a1efc128800f000a3e1a558c453038e0154396873115622cec1638cab197e21143df9050997f01543bc879f1fb132ae0ee80bf0172303654d8c0c994b128c7b14c2b9f96095a5a7ca1f199d2cee2298f7503ce1b8c36b824906a607740f481c700aa1cbc39890411972355405f80670ee21dd43bb888d110221cc3cb87b5169e04740918a9701b2163459d4c1799863c8465f4b4f8f6e1e740e380550e5e1cc408e812301b2162459dc195033207e2558c1dd04d609e45a7845303d2071c05980550e5a1cc459d82c713be33bc7b98a9b05460b5c607820d0d4201d45588cf5176f1d341d04bb390e61ffa5d4c9df19552d3e05580bf017232ac6668c0d05723dfa59dc1e71675114e0f3845306462d3c138826b1a362cee4ef8cde88a707740f3873707823dd459d8c05005e07a463b8b6103ce319c16381dd18aa02fc0e38055174e029c3c4888f0ebe1e1c44687b10ee21df40b684050e5e1cc4033824b08a6409c0ca44539eea077462a80b30e5e1cb401380d901c611cc00a8c2b18e2114c0d0808096773dd40f48c7716c2079c63382c703ba315405f81c700aa2e9c0538787111a1ec43b8903f185600c4033826b18b22cec2c84ba780ea2dee54d8c0496c31cbc396849b093e31c47908c6c969f07740f380550e5e1cb43988323208232e405f80670ee21dcc446888f0f0e1e5c3bf8b4f013e0b0468d8f7315360a8c1528c1b004a01fc0cc8194969f079c0ee8cb9017e07a46aa81c700aa1cbc3968b4f187e036c08f850d1a9a3c846a780790936029a5a7c1e703ba32e405f81e91aaa071c05980550e5e1cc481f80e31836065403a8199014e126c24f90211a9d2d2668d832318c12cee0cc81dd1eea071c0fb8c5496731cc48244ad99f9e1e9a567c72d0e623e7c66b4ab18e5a1ff44008881108a1eec3c78259014e179425186a51ec5277e10a89de955f11cc693480b9102202a40cc80310312a6e396873105620a7a542cf45209929ee7fe80a694bb012415a8a5b842a08f252ac789014d28fe05f80b9195e41146094a37833206742c88c1693bf1cb439882af054127467d781f691bb0cc41e048db84263ef246cc751175d22ce02a80b900fe01a444acf990f01224606f811c8fe7133c2c4855c8fe316245c547dd91221f723e2cf4f01c60712202c247080a1d3e397873120ad18e639b87350e5e1cc400c804d009206540cb81dd038910160fd824700ca0d947ba86e30dae0584818834c84c7015405f81cb03ee04747e787b4848f098c6448247185a2744202814f029a3f22202c263048e30b439b8639080a2f4231cc9d103f6098c644828706ca322a202c1530789098e1238c2d0dae1b841318155029a04ec64e8c8118a2101465082ff086614b2202c6d70e5a1b843f9426383f60c6c4e8872f0dae1cb43708bd100aa098c1d383b1076a322c7c88c81050209d414680bf1906321465282130682097c628900f0c02325c2028ca10a6214340918b490f2e22343d88b610b1607f2202c72f1e010bfe397859c84c707ec37186d704c60d941a64263848e2b3c616424783f60d940fd89d10e6e322c123835d04c610141e287370e6a03d44e881fb048e322c1ae8263080a070417f8c830e5e1cb431c854d0b3a32842c88c3112b624ec2c589448c731cdc39a81c10e5a2564618859181920ae4800440599161b8c36b815b028a2f441a68287051f0ed4644426381ea1cdc39a86cf0dae1cb437084fb0e4e2ce407b8959040e0702123c0f50dc61cdc36783130e5a091c52e875114bd091e397872d147e297c36786d70e4e153451b859d0b2632820fdc73714f607cc39a88db03f60704396874f0c72296c1cd895b0e5e2df46168397077e1b3c370836914be03dc59d84fb0a8e2e5c2ce85910b1232820fdc9d10c721d3c46d8a7b03f607cc44a41fb9eea07ec1238fb518b9091e7ba81fb051e02ac1cd8737072e07cc1e087350e5e1cb4398824f176e10140ca81c504c61cdc1cb81f307820efc36786df0e66012415c82dd01260da4123863707fa176a202c0ab1eea30ac396801902fa098c4ad81a1180a0ae4047428f9eea07ec1cd8737072e07cc1e083bf11661cb47a7802504ba31741278bb704c60da43f842638e6e1b3c371872d062e316452f822d04da2eac31d8c7a83f70e6c39b839703e60f041df88b30646) (ReplayFast.packedGroup 6 0x3f02557cf8f0f0d28fe25184350496077c0e3805500ee029c3c3888d0ee228fc65787d7175128fe2518435038e015403b80a7147e1e1c44687710efa092c0ef81eb08a61cb43988aaf169e1d345a48559053e2a6c1528f93183d2d3e03b872d0e620a7c54d82a51f26306a5a4c4350496077c22987370e6a1cbc54d89df038624fc0ce87d7181d2abe39b87350e5e3404684874d0ab22a6c0e18c13033a24fa51fc0b30e5e1cb4398847300520a8a21ac24b03be02fc06080b9181a32ca125c7850496114c0e380550e5a1cc46288c5d18ee01dc7e48b61054600a410a8c5904d628fc63e82c9086a2b3c06080b916f6318221ac0b3015e1b5c37085e50bde17ac6368c7b084e10d42954a3f8496114c628878518ee02cc39687310546317410a8c5904d62d847e48077038e015435286a10bca2abc56782c1147d2b3e7bb8252955f030451fc6b718c11e1612581ed18ba1e14138826b1ab231823c2c24b03da31747e4845318a201dc0f78c67058e078c62a80bf038e02cc02a872f0e5a1e1412985e5155e1a946308c7d0bde31b47908c71093a029c3c3888d0efa28fa557c737059a0f023c2c1ef03c61cdc1e0824b0f7e21143c28a3f88a607b4628807703c6315405f872d0e620a7c54d82a51f2630123cecd2f1536308a126c1c70e5e1efc3dd884511021e7c3fe8125074216342c98a8a8497092c126879d058e0c8c51f8aaf058e114c0e380b30e5a1a1482a87b90f76223444087d10ffa0e843a68ca70d421a9c2248ba7191128fe1358271147e2ea46594a3f84d609c413a8acf0776277c66d479d849a092c5a78cb90f3a09d41388d390776346a3cec453169e323c1258cb9049a046c548879d147e0c8469c8453191e01dc7e481c700aa1cb439883bb169203041608d2b1ab6128c6248f6c9a570b04059872d0d4a1a842f286a704a6347e78f82d2969f046c1258a910f3a0934059872d201a347c69582c105922d3c6594d2b88a6320403b81c7016601543968731155e0c8465a83b1196603046958ccf0d4a1a842f286a705a61f5444087bb1fd6094a695ccb309463ee268fc27504e232d41d88cb29523078c0f78cb8947f3f240e38055147e2a441284a3f81661cb416082c9147e346a557c055038e414c548c7bf108a1e7c448479d9aaa403466446859942078c64043998a5610bc298424d8496080c657424b88a602cc39b87350e5e1cb439881f3073207bc1258c851a2209341d88cfd05462a6c4ef80291826070c6698473033a0a04684855911dd112605982558e5a287a126c39903de092c6889017017e07cc0e3805519f23efc224903b1a2a0a2c03787710eea223444087970f6a047c54881fc849707bc05f8453038e02cc02a872f0e5a0954342879d0f6a1edc44088730ec61dd43cd878d1a3e019c138824d04963224697807701be029c00a849b078e2aba68fc0bf038e02cc02a8001000600bc08f8c3b04e2093469780a70a1a126c8098d26987702fc61bc05500dd1e763428255017e071c02a81f7033230dc3cb879d111a21cc3b887d10f1a1ef461d8067005a0004002802f006a347c0e380b301561cb416082cf05a6029c12982a50d4e1a2404786a1184d347e0558c151f7a347a61dc0bf08a6071c02a827104f209346448d3300ee029c7f0903b1a6d30de0e380bf03ee07f439b81f30d0a0f140f78453186e09c46448d2f033616ac61d81571a5530de0e380bf03ee06640fe8d490e6e07cc34283c503de114c05580551ec2037c0ce8c37023e1f545488881184633bc3ba80490122019c01a848f1ac53d8665085ab1522327408f80db02ae30b26a4c7310d0a02fc22981c700aa1cb413587d70ee21dd444688810f2e1ed43ea81fd03ee30dc64482c1059e3126152829e986f06640f781c701be066c0ce811f152234bc6118c4905820b3c152902e95231cbc2c4858d13651a1612a832103de02fc22981c700aa0ec46458d4101be277c66d87d70ee222343cb811f0a1a141c69e842f1a7d095622981c71f2e1a1412a8a908d0b071c7cb80bf00aa037c44882630f2e06640ce888d0ee21f5c56783b10d091f5e02a826b0066019a342c68513be303a342c5911ec209d466d4399817e114c0e3805507321f5c7cb8685191e346c06f889104c61e5c0cc819d111a306c3b880690b2200cc66f46858e5a1cc414f87d7038e0e6405f82c7195609ac7cb811b0dc61b5c1a984530d0a2a4664489df19051a160e380bf058e32ac13581f30166015439b872f0e5a01dc06f889104c61e743cd887311021e343fe83c105ae029c1ce86a102e63e1c548868515251f5e1cc8453017e321468080df1f5e098c3eb8c12873307cc08d845303e202fc6a48c851a023ebc60983990faf06640cd8c37205e0a9402a8a9b056a33e466982c304fa00cc16780670f4f3e643ea43999f5e304c2298c85017e071c02a872d0e6207dc3d387b7073221cc3eb82a3053e2a6c10a82a519f2334c13e82ce9f5f114c6428077017e071c3968731033a07dc3db88730f060a7c152802f00fd1e9e06f80770f4e05da6a4c1f308a602fc0e380550e6e1cd41918faf033207040e181f7008e0f043da88810eea01a40558033006a337c6a482b920793ebe1918453191e037c0f9811b03e202fc0e380550e5e3f2c0348771111a1e5c7d74fcb815600b401780351836))) (q (q (ReplayFast.packedGroup 6 0x10d6250840b0e5e092c2d3850300aa10d41e383cd19ae402c2094cd78e5e1cb42394aed947e2ba61d880d715c73e4405a4435894210d2570cae115da1a1c5744ae18e622b845714c27858a0b2467c4ac18e5a1cc455e8ac10d162aea0b8c6ab02e202fc06080b90fa229b25bdc061016929b63978f0319651f463978f0318191e7654d8c2688af1b7c36b872d08ad1ad625486aa88af1a8435286b50c2905c635581710e5e12bc12585a282e3074c355824b0e5e1e7422b81710ed612740318f191f6a335c78190250646330c7cb8c1d1a4d05c67da8170886b092c02a872f14d905c622b82cb03a61aac0b884350d56074c165807700aa029c3c588810f361f4412580550e5e341c78c84b318ba2dec2d347d185960154053824b0e5a1cc414f82a50fa212cc7b047d18f0e22343e882cb1a4609c41674435859601dc0e98055014e1e2c44087bb0f0e22343b8840b19d234248058d2704e210d41294ce980ee01540538451143e33e2536c5a70a06103250fc787111a1dc402a872d0e620a8c10a8a1f19a511461e68055014e1e2c44088130e5e29b20b8c07700aa029c355824b0e5a1cc44ef8a9b053e0a8c1528021041a05c460e84511acd30762598c0f81ae02d2228c789111e1d7c3c3888d0efa01dc02a8ce5183a00cc228417180ee01540538789111e1d7c3c3888d0efa303c0198ccf1a12304c1e68170999f01542f7826b159d303e3c4888f0ebe1e1c446877d00ee01546748c0f079a00bc0b8c17100fd29b62f78fa50829115e355879d072e092c39786e30dae1cb43988d7b1f6a345c67a876b08ae3c641a98c7d1e06037c1918ccf14da05cc1314cf59f6a345c1cb8a3f03a601dc02a80a70f0e22343b88c491a6e09c402a872d0e6201ac0178033184e3fc467a4c498f0e22343b88fb51a2e1f5c7c34c2384e22abe1918caa8f730b0c1638cf88f3b092c3ce84b71ec11e7625b82548d573d8c5578d870e5a1cbc3558f211ada128403b8fb51a220b242f787b90f1e35540e9879c8f733ef4355479d9f6a3444396872f1e4235b47e58b4904e234ba355caaf0d56030405c879c8d573d8c5578d871af212743558d550f1f01dc12580550e5a1cc47da8f731a220a8c1d582a50592083410a831b19de09ac12887bf0f722114446878f0fa2029c16781c91a5e0ed466446ab9f6a2abc6888f631b0e127403b81d300aa0b2c0538c231a5e09c435582cb1891308e3c4888f0ebe1e1c446877d155e01dc02a872d0e622a6c14f82a318460a94106802f08a3307c03f845102e305c400a4fd9898202d27bbc72f0e5a3dda7e5c72d0e5e092c7bbc4a501ae3ddc23949518e5a1a0c3438ae102e625426adcfa31ab53ef6125872d0e6202dc15180211fa52abe396872f155e1cc47d7c2a3005240aa60fc02f01052b9e6bd86df0dae1cc45734aaf9ec615646bd8ca503aa01dc55780c10172349c54d8c1e95cf18648058ae6955f015439687311f6a0a8c6848215059233a4053826b00662aba7c7c24b0e5a3e3a5b0c0c109322d8260ac0c1017230527c9c0c1093e17b45b04f8f8d421adc7b0c72d0e620a8c01087370e661cb4398829f054602d410a8f609ec71cb43988f691ec53dde01180b49ed300841514f6384961cdc399872d0e620a7c151821509561a8405a86b71ec3032c15f4f458e621cb415180290e5e12c42394f1f8d42358e35286b30c2935666c3850d18f9352621781688f231e440534d3998ee15646384cd798fa1274638476391021d8a60bc055023d2ea60ce81f6974f1cbc3a68559127d2dee28180df023d2a465488d5503c23322125cfb504952d861458b4980aa3fda50fc03304fa019a3eacf211af11dae3b58d75093235ea3c2cd5503da319a3bac787014d114e3ba888108931f541694435800a01aa125c453038e02cc02a872d0f0a092c0ef84350d421a9c5a48449190a32bc6888cd700ee02fc0538787111a1f4450f8cf905a60a2c3598d14943f02cc3968a1f0869112639684350496077c3c280550e622dec66480bf16c211245d48d2e96f72d24059872d086a1a942f2824b03be114c0e380550e5e1cc45b08b7b190202fc5d382a3005208342398acf00f232625d3c72f0e5a126c24f8fda96f72d845a480b30e5a10d435285e50d42092c0ef81c700aa1cbc03b8b7b1f922e9c567849b093e305a5d3c0c10d6e32ca5bdc07716c22d24059872d086a1a942f286a1038e015439786df0dae1cc405f8b7b0c3618547908feb0d4e2b3c129849b0f72223435b87d105a6349a5bdc0bf00ee2d845a480b30e5a10d435086a7038e01542248ba716f631260538f6905a52e9e059872d0d4a1cc424f8ba717533fac6954ba79a6617e46914b6181661cb421a86a104e209e45b04b7b81661cb421a86a116c311243598d32969f3c846a64b4981661cb421a86a1049607ac5a482c705821adc68d4b4981661cb421a86a1049607ac68082c31e8910d612581eb086a28fe51f82c90596340251fcd17058e356a21ac4350f0a114c0e380550e5a1cc451f8d17194e361c7b18077014e1e1c4468771054608543eb8cf4947f10d43c28a3f1a22114c6508077038e02cc02a872f0e5a1cc41518029042a11cc6778d7904d600cc24e8fc0947f092c0ef81eb0e6e0f04251843508a628fc6428453038e015454d89df1812320c03a802f04d6) (ReplayFast.packedGroup 6 0x2b8c1258a1f02de10141258055192e329c6428c9900c601e424e89df15360b6460e8c8318121aac650820f04d602e43a68acf0d02275246acae30e5e092c2d188d48f7f102c3b5816f00aa329c6428c990bde0f344ef84151906205c107826b108a1efc12948d584aa2b8c1258a1f0dae1b7c205861902de092c6538c851942035c3a685ef11aa02d250fc7370e6a1cbc3988a1e95c73ed40b784a904961cbc396873115c61d842538c9695c7092c7bb816f0d56095451f824b0e5e1cb43988761092e05bc3968731194e321464c807913be2a6c1518c831812083405c8cce95970c8c08e4a6d8e9a0c8c5554a1f9f2a065c00f80e3118702d406480d303891f467ce877084ab12ac12a479d82de092c397872d0e62323c3b0cfe5032d1aae0eb81db18ee3dd4650416f849605bc3b080b7017e0304355879d196632d425583b315c51e763558761017202fc1da8c0c8d5705bc3b080c11ec602fc39786ab14da346c69b8d2f1f6a1d3467c8b751a46287c4d946ab8ec202e40b88fb50ec202e421a80bf0fa23d8c3ce824b02de1aac4618c1b00c6303a461c72f0dbe1b5c20585ef0c32230c60746ab82de3d8c36f86d7094e186435585ef0e5e1cb45b98b770d0612f45694a1f8ec2030413c84311a65204e3d288108fab1cdc3978d871e060f023b0c7610faa092c3c7c4971ec11d863ea824b1ec2204c3ea8ca51f6a1d847d1807700aa12a450f80a703aa1e3a50fc24b10261cc41d5831b19861f546528fb50ec2287c02a8271159533a625586a090273ed44094ccd8e6e0ef2615c2a1054a3daa409cca5102601dc02a8a3f014e330c50f8ca5102628fc661872d0e6230ac14f481383a60724576881298570a946154cc38faa05bc1258ca5196b32d469184a71ec132d67da8cf91a6e1cbc36f86d7081617bc30c8ccd135d32963ea8b7989562de2624c72f0e5a3f7a615c077184f01541388f6c96f3092c7b04b7588161b5c36f86190e5e346c67c8d371a5e2ba63a685ef16ed2b4e397872d16fe2de43458b748ec328fc613876095971cb439882a3053e08341528fac8fab3ed43ea4ac78e5e1cc45698acb0b1a2b1a409c1d303aa3552037c0550ee201ba3eac24b0dc61b5c39887d507560ec41a78813146f31247d18ca5093a3ddc3b58f191af1204e40987d504962ba2409c7d5076a28dc2548812946f1f542558fa3076201dc51b8c2b196a129c6834cb584961cc41d5831b00aa0b240538b4f8f0e1e2c44688810ee21eec5a74c2b894e34f25a7c055169d28de3ea83b1076a05bc0b687370e6a1cbc51b8caf19fa277c54d8cd31826070c140819d11dd28de25587d5146e3e8a5a7c27500ce00141284a3784961f5439883ab06360ec41da807700aa0b242f780a7118a1e1c13a826b111a32d466d87b1146e07da462cc2b014d204e0ea81c919911f560b7824b0e5e1cb43ea80d71026125c12a904b19862d3a409c7d501ae05bc03b824b00aa1cbc4628d5515da12a40e482550b4e28fc6618503014e35343c58f191102319c3cd8812918b1f5406b816f04960754462825519863534672c0630169330e6ad8d010e5e1b7c36b840b0bde186446180b4918b1f54680807700aa129425384ab1a9e353451f8d5b079a17bc7fa47d582de092c39788c5092e168c24b872f0e5a31246528d87094212743ea8c1a9893125c12a48c5918a12a4125872f0b452b3616b829e918b05bc125872f159a09546248d111a2e1d3406b88c5016931260e9807700aa2b3412a8a3f014e3124031824b181d2e9e0ce8ba6989305bc125872f0dbe1b5c3968619183631242f788c316e62ddc34182d916e92b362558a3f159a129c3554acd83a601dc02a80a70f1a21cc421816f0e5e1b7c36b840b0c322b346888d170e9a165c5bb85050bd234342218d14959b074c03b8055014e1e2c44087bb02de1cbc3968731198617bc5668b7707363fac12c4cc383a601dc02a8c49014d2076408888f1039306e39786df0dae1cb46b68d750c321d345bb8b7d118a1a0416c8b7e8d6b0154035c0a70f0e22343b8806b000a2b3a16cc72d0e620a7c16c80b48b2f1d342cb46ab82de1cbc6b68d071aea1d344ef8ce504d626ca21aca9b182505c654d8c1a82df092c355817102de02dc05f80c115da29b41d884a915c505be7da872f0d5605bc21a8f030d6a3efa4c6c7b103f9204e06f8c168d6b092c816443582de1cbc355824b0d6a169c37186d70e620eac1d88f4682df204c33f816f02e21cbc3968d4d086a3c84825481382e2204c6ad491f84961cbc39b8f031f51204e35a8f8e886b28fc0b786ab0e5e092c35a85a70a0605c403b80551a9a3c6463380df03a205d60538fcd023d05be7da816e80d3029c3c3878b111a22043b8881300d2001c206416f82de102c35a81710d5601dc02a872f0dbe1b5c398891f1ab618642508435184e204c440878b014e07240ba8a6d1e0632bc2f7827113192bb63978aec923f102c35a891e95db3c0c65c491f8dbe1b5c3968f1e82df3ed40b7480f81ae2dea0b7c40b0d6a05c435580770496015422b8d5b09422bb421a881311021e2c05381c902de3f5c7bb8cc282df05c420586b508ae356c250807704962bb402a86ab086a204c440878b014e05bc0ba81c9101e22343be816d0e6e1cd4397872d0e621f4403d802f0102115448f8f030385)) (q (ReplayFast.packedGroup 6 0x9540b8824b03be07b4219816f0e6e1cd45fe8bf717aa2a6c0e18ba7178d05c603b824b038e02cc7f684570ed628fc21a8d4f1a02356c6a68fc9079a17bc2288c6701be05c44ef8cdf007200543af888f0f1220440538fe901762a42228cd010166115c6ad8d4d0bde1b5c36f86190e6e1cd4397811b03be1e1465c855902e22a6c0ce81c3127110d636b824b0166115c36f86190dc61cb439884351a1235ec80584510166115c6bd900b0dae1b7c30c87370e6a1cbc0ef81ed1af21d345738b7702e6255454d81c2886b092c0598457147e1b5c36f86190ed63fb403b81c70e6e1cd4371872d0e621e5c1a9879b03c61e744ef8a9b053e0a8c0e182a5041a228c46a8d0718ba32bc21a8cd3079a037c0ce8039017600543b1807e91ab05bc1918bcf18da315462c8c05088e17bc05d8c7b04da2b3a451c16f11aa228c6838bdd0bd240a2451c8d51146111c6b848d58e5e1cc45358a8f02e6245a451c16f17de2f1c5ea85ef033a245a3cec6d70dbe18640b787370e6a1cbc3988bfd1a2e31f46ba84470646362c2f68a6b151e05cc54d81c3122d1e6e3cb824b040607c23cbc24b0166115c39b81df03da1e6c0a383be88a30d4c6388323154e2aac3418acd1551092e39687310546008444087310e5a0a8c010816f04962f4406780b504aa329c6428c8f0dc61b7c36b8619192e17bc228835318a20c8c555874d09523282228c24b0f3a323a125c7310e5a0a8c0108881049605c44ef8cdf0072340402c82552096356c6a78077147e1cc439682a3041a35341e685ef0f2e319c06f81d1002a1d7c44787891022029c7f480bb08a11e5e0b78be90e621cb415180210f7e1e5a125c7310e5a0a8c010888104950a3e1478aad0d161a0455a488181ae101625380b484971cc439682a300421efc125428f8e5e1cb45478aa708aa29ca125c6e30dae1e741a982550dbe18641258d0918e235ec8058a6d1af1092e398872d0546008414f825511021b5c22386e10f3a14c437183530d9e1cbc147840505ae1114125872307362e043ab8b7e851f1b5c36f86190e5e0a3c68b8d071a2234542ac85e9151d0a3e37086d70a621cbc1478a8f150235c46ac8d74851f15646c38d71051d22063df879a8f3b1cc439682a300421e743dfc0d70f7712a405a479d84aa1cc439682a30f2e1e6e36b86df0c3205bc3978bdd17fa2fbc77f8ae917ed1d8e3b187808f2f009401086e30dae1b840a3834b026e0524293478b94f6020a202c5591a720c8c68842d98e9a2a5a147c7491555092e397873114ce2b1c688832318ed05be7da816f05b2092c7ba84050e620eac806831b123e1cbc398824b032e03647ca81991eea0a3c3c5826303b233223c5cc55039e31da0b7c405051e026405082d902de092c02a872d0e62321464482711ee60a8c15283ab041a3512202c28f01420b640b7824b0e5e1b8c36b8731076a3f2c1d583b1069e3dd464081cf19423c6464b84051f4a1efa202c4b708ad0a3e1478fbd1f6a23541478fcb0e5a1cbc79082d902de1b7c36b8c85192e32241388f451f46186425085ef11463ee2147cfb505b21b8c36b8405051e3dd450f878796721d861d8834e851f030405f82d902de0a3c640440584961cbc3968731080a1d840b78c8505820b246448255194d101646a84048ecb1cb41514405880a0b640b78c89193232143b2849b123e32823b2c27102de326403c8fb8880b0b640b7824b00aa1b8c36b873107560ec418d834f02363dd46318c99190a01e45a78a37014d0b660b7824b0e5e1cb43988405191e065c013879d080a0b647da8d008d57015405380550f1622043cd8f8a85b305bc202905905b207640e5845195da355216cc2d9080a346c0b79059191e1cbc398824b032e038c61f8a1f0eca1dc444687970f0e0b0403c80d900aa029c08f84970936140c2d38d54880b3ed4202816f08a21aac2578ae288a30b643dc872d0e5e1014790844d02de11446248c971a0e03047ba8c1488a30b64202872d0e5e092c3988451032e009c81544518f723d14226816f00aa329c6448c85200e128406082710d6a1d740058252880b3ed42288b7905b205bc125872f147e10147ba87bb03ae1aac63687d58966168a3ddc2d916f2114451f8405143e3dd43dd8b7518911eee5bc8a3f05b2114420287bb093612743ea47bb9ee60a9403c872f0e62092c0cb80d91f2a066450f8f7500aa029c3c3878b111a22043be87710f361eec5658f0500fe304c03382b520652b2e03c8c1a8f7701546308acb19f110160b7824b194e322464c8c97190a01e424e840503ae1aac78c8c50880b09c4060816f080a01543968731014e1e1c3c5888d11021dc43dd8c1d18a20c8c46282510d0208346154c1d84e203040b78c1d01c21d946164c1d80c605bc02a87d700ce320c0168035042a00ac1e78c9288a33ed45bc8a3f05b2114446ac72f0e62092c0cb802511a9306e1528c2691ab1cb439882a288a3102c36b86df0c321dac0b7872f194e326464288d50bde01e40b78c8904e203042288ca10e9a27325bcc2d916f130566118c6c981b02d406a80cb03892dd66848c2318e12b8e0b7824b0e5e168c3554a1f849602fc0608fe3182923560e686ab1e0632023ced02b1a9d0b663ce8fb515c605bc125872f0e5a1cc446a82d91e4211cc64b8027032d0b6646a8255147e) (ReplayFast.packedGroup 6 0x213a3bac88d0ee9206e446886e900b223440d47f9900a1fe23f2c8050fc91f3e40287ce8f5f20143d74831909220c2413c849104d1eb642487ac90c721dc434482590ee2092428c87710a11d9e449876690c3224c43148579126215a401c80310c1211e40188469073200c41c480d90062032422c84510e9217e422885e908721cc421483790e620da3f7c8730fdd1ede43987b68ebf223c3af4809911e2022365c87f0d9521e643e86ca8ecf21e436540158ece00523afc75f00291ee605f80550f7123be06f80571f6523ae3858f4a91ab1bb478345dd8dde177218ac6f306290c5e379831691470184776425d80c20972130c06104c1097e030825e87031cc41c044fb8de213ea2b8c72f0ae115ce39785728aeb1cbc2ba456f8e5e15ba09bc05f026d176e37785da8bc71bbc2f145df8dde177a2f0c6ef0bc11406378850089fb1bc427e44f98de213e227fc6f109fd199e396866686271bcc18943198de60c62188c6f306211c9637687248e531bb439447278dda1c9a2bbc72f0aed091e226824691231c2479b481f8de63c42132c06104c920060b78bf68fff05bc5f847fd82de2f923f5c16f17f51f2e24987448f73274403347a38b8a00aa3cec2ab0f371f843c7c8770f9506fe33b8744837b06fc3a181bc8e47152438587228f1b0b0c06182ce8f13074c02c832311211e1e3ad81fc884f018c213449584e212523becfcf0ff91dae4228800892b030465542ff8e860ef2147c3211955091e05386e30dae091c7ba8786848f029c1da80790e6e1cd4396873105fe0eac05981c703d607bc4ef8a9b1ee6070c15282d70d423e8c24a8789051e1e6c123428f814e0bfc39883ab01661cb47b982d70d4201e41da81c703d607bc4ef8a9b054a12543c48fa30e5e0a3c3b5449582de1df45e7428f814e1cc417f83ab01661cb47b982d70d423e8c39b8735076a2a6c0e189df03de07ac1d8816f1dfe115424a878915820a3c3c68c8518a20c84645478d82e61e723c4c6df0dae184421b861885ff029c1da87370e6a1b3c37186d70e5a1e3c1a7878913be2a6c0e1813b092a30c40a481310e4e0bfc3c686e30e6e1b3c18887a308aa1e74484892511d60d7464547a38e5e24fc3a8893c8f3b156422a8d111a8233bc13488ea8f371cbc396879b0f3a1cb40b9895b12a2255a3cec72d0e622b823cdcb7d15a61a1c5b947979006207a3b5cad30d061daa3c4c0a70dae1b8c3c7834f03d63e441da816f0e6e1cd43978bd117ca2f545ee89df15363dcc5ec81c3178e1e2416b82d504d2067405a88fb11de23dc77f8683096e2ff23c4c0a7076a05bc3c487bf1dfd1e3e1d880a68f1b256c3a889588f1305bc5ea82470e6e1cd4397872d03862f1c0ce893a8efb05bc5e88bd51dfe2f645e380df0072067405d807f02f21df40fdc88d0f45029e39b81fb014e0ef23bfc01f004a097224ac7350e6610f424a417180ea02f4153803900fd029e0fd817102de1e340ac8bf117d201e40ee8f95034e06647d88f7502de1cbc5f08bcf1fce2f1c5e582c300ae075c01b878f00fe1dfc4478789014e126c7818bf68f1f0a947b9478d8e6e07ec1e0411d81b604723c2c44502c91d8e223860e83f73ed40fd474f804e1022342c1e90f7d07ee0b8874f02e207ec0b7868517d107ee0b88f750dc61b5c1a981fb0d0b1cdc39a872f0e5a1cc454d82a3004a06543f581c488af29d412ac75114ed07ee0b681fb1eea05bc397872d0e622f745f88bd5179e01641638079039a0c8c12a8bfd093a3dcc4ef8a9b05460a945ec8bc7004a02ec01c878b1e9e11540f48a970e9a2fda228c1df01690936109824082e33ed40b8424b884214b20b8c451049a05c40b7824b17a109360b8824d08a21cdc1de816f02b22fa2126c72f08a23c0c12642d989661862126c45102e205bc39b83bd049a05645f8424d82e21cdc1de8451049a05bc80d84570d0a01643b1815902de3bfc5fb874d05b21cbc1b089b314ba3f0a3b1c49d0d0a1ee40e9807702b21d8a3b5c68116ed1d8e0b78bf71fce1d34053878d10e61ffc1d0831b05b3050c16c468582de05645f0445782de05645fe424d82e21cdc399872d0e620a7c1518021042a0afc34280c7206e05c4396873105460854342820d0f721b8c36f86d70166077c35286a106a617943b1845703c6077c0b78bdd17ee3f0c5e7805904a6037c191824c8d0b05c439687310546085410686df0dae1a1405986a50d421d8c22b816f17ba40447e180591a551d8e0b786df0dae115c5f046858e661cdc3968731053e0a8c10a82bf00420a943c787b903a601dc3b1868502de2f748088fc31f6d1d8e0b78be10d0b031481b44578c7e10cc30a445182e22cea21ac78d014d092e0ac8ccc82e305bc37186d70e5a1cc4370824b038e05c46478c9917a2321403c8059058e095465389df15360a7c24e8c8318120a9401c84350f1602ec3428c810b0e1d340ef815b06a6314464e852b0646141c544443582de2f4423b843d192505c621a816f17d210cc0b8443582e205bc21a843317e110d612a8a3f02e2092c39b87350dc61b5c21a835308a2078c4ef8a9b038610cc03b816f0e5e1cb45ee8bcf17fa2f545ec8bc700b20c8c24e8039033a02ec48c8fff08aa2452228c6e30dae10d41a9825502e210cc16cc16f0e5e2f745e78bfd1dfe2fdc19182d8886b)))) (q (q (q (ReplayFast.packedGroup 6 0x3efe258865f07be11b27dec863107d3ee643087da8b971f6c3f287671116172c3904fb78e620e0c3a24f4589a2274638986ea8d87274422546c18d821b0c7a24d0986c634227dac7410e7e070c0e0804701253e562db8f949f6711e47d8c82710a5041e1778107062d3eb61fa840300551d3e00c874e9f5316cc2e88ca5994a21527d2c5550e553e8e38486410e493e5e2a9872696ff2dfc0334f958c76176a7c9c38b062137f611585d69bcb37f46f283211be93e462aa87269bf30f946fc487990f220c42754f8f906221e27c5c6710e893e1e37887449f0717447bbc8510fc13dce17083029ed71c3c12546918d22211482d4f6384563d862d985d09e9f18ac2e84f4b88aa19527a2c4ed1e6f0c0c78fc7e510653c6610381c28beb17d43754f11845633e260bc499182d3c1e2c5855c912b13642ba4869805e3d5c44a88689e0b081c1df4f038e161c9a2a6c70b0a9a1c9a77fc21b04bd3bb67808ee39f0a3f521dccf5504260974388823d076a0ee4174905d06253b860258092958704c42688ac309f1088611082230dd5362e65383950121361e2d280ab098d35ee06b84c69aeb12741e685ef082935c606f81749adb11b4239857b1985359e16381db1ff10f6628e83d9084d356e06482b1012535660f3837d031d35560698d4f83c202d26a6c1e3016935161578d3d842a0a6a69ccd391b6209d47454d39851209bc1438daa9a6f1d443ab8bba98db13646364d338b6617525f2cbe5081934be2ac84589a57183413047cb807a1f2a693c5a11bad348e274853c81fb13a407e8f568f2b036c06f8dc481fb1e5407e44938926024c33a84c682eb015c0ba417783a205dc56c811e9a3701440154d178b821c443754d15894217a42074d1183ca03a409b4d0d83963f440914d0985d20e4c1894d0786fa0a6a680c0c90125293e2c1808d038925e64bc8a4f12f618ac5284a4f8c5e18a44ba497994c225e43168a4e99f316c42e84cf5899614d42764cef90ae212a66fc84d0ba1334e2d89002999f042c1894ccd822633261b48312998713642b848d781c6063a463c8d70eaa231a65cc4d309f132d6334874499670dbc3934caf9092219a655cc7708f9329e0658092994b1f9418048258dce178223dc82508f532862bc84d309f53276415884d0b9e1b142754c9989a613fa64bc6450bb5324e1b48318991f1c4c1a64c8b87fe322626884fc990b218c32a4c8389a213ea640c38b062531f63898131069931ee2be8c6c98ef21844104c718e2604c42a3852a98db06142b84c678b7a16ec0154c6389a615ba630c3870e89317608684fa8feb1e3c3fa4c5981ee069262ac2d7078131461718376989316cc32a4c3f899a157a618c37d209130b602c88171fe63de47fc800b04a530ae03c849d0ee9309e06380b49847006411e4c1f810e02d260ec57b0ae91ece0fb87b300fd306e0258090982f0f3460ac40f0fa2019a609c1e301aa1eea604c0570a1a21f478a8124980b0b0c1ce4bfd8de61bbc1214bfb806a0304145806697ef16fc3334bf18586416c3b5839c97df02f423b803b01052fa601a840f17cb1f447ab4be1807e02425eec6b709561a7a5ecc59909b215ba5eac1e501d2063a5e8c0ad0d4616fc3504bcf839a1ee25e5c1d706463f525e3c1370a2605aa3d1c23f072608fc12082ed062518262e387a28c07180c30486ea974f16043a243db87b60f643754b7f9f06094a5bec3230f123e241284b79806601b24d9c3b90e890af615e89b296ef21045bac83d0ab52dce266855a96c316240fc4b4f8f9e1b2a59dc479104e1f8a43bc02f10ed1f5e10787d71f06094259cc2e906212bb602f81eb01692ba61db874495cf3d5c571c89501012b860178f5695a716e42ed445180be1142567c0d705b91aee35d8744959b155c0bd4acb874a02d2563c1ef1e151fb62a184d10fd92b061e4840c955b1a5c05a4aa983de1efa553c0e1026d2a6e0f5805f206d1ece80487b2952f0c844774a918026103a547c4b70d452a2616085eb0d521a3a540cee309463b8253dc1fb02f129ce171837294db00a41214a6b823e3e2412c4015823e3c4c00a41b983721d120ddc0cb037612440484a67863623ba51fc6ed0e8928de28681248f9713a407e408f811e024c0dc81bb0f95287e2bf874493bf1d9c3ed49d1894e109a4d9c4930125255e254842692ab12d405a495183ee24fe3da8f991ead24ee7cc8c36927307240cd80310f71247e3b686ca922b032c81e49099e2623163bb8f5687ab06d40db874487a70f541e986ea9167019c7c288ee8fcf1f9c3ed435182820d261a486dd06a1224e7f7840e86bf1c7c1af46ab80c21aaa3c5c0750f15223e02c8ace911b0164462488780f22d82440c2c11f251d7602d875c8463043c118487f85860b4a2cbc4a30b2d21f624d8fe890ef01d4459411d8396047243ac063110121ce0e58c1690df072c7cb486980ea307a427c16f1dfd019e02a806680db0154036417780ee05da128c05904a1020e03a808282f301dc0bc417b80ee05ea208c05b0821103e02d840e80ff01d403f445b80f2116a206c05b0819105602d84148827016c209425980b20962129c05904a5095e02c8256824b015c092411f80ae047a090c0570241048e02b812288b301e422c408180ea020222ec07908b91c8e37687229083221c4204849910e) (ReplayFast.packedGroup 6 0x1952029c0530af615c4369857b0e5e3c5a522c5710da61cbc630489786b23dca3fcd04511c21d4446f47b383ba02d2029c0530af61cbc3d987f90dde3c5a3fcc45f182242c47b88bd502da113444b8a45097e300c3fc8c18987b2e2c3a88b888ff316cc32a886d0ff23144610cadf0ea22b7260ccb8b0ea62e1a601cb970ea22e52522c72f0af61bb478b495f972e1d4c5c94897943a290c52285b30caa21b43fc837705be0b9450983530e1a42da3d9c57b0e5e0e1c3a2805308be1ecc44b48af80ae34323d9c6ed200d1eae0b2843f02c111863d581a286ff405c278405380a612fc1bf405380a6306460184870902117c60890b10ada15ec230872f08ea12fc3d948ad888610bc30947b398222f54152838d0e8a1bb436686d10dde1a841518021043602d40e381dd073230f48578611084e1d6c36686ed115a1ecc22288af01ee25743a8895e915f2ffc6148057115d1ece6228c21198a03e407b87b2a15f10c430c864a987b1d6c61aca630ea2298260cc01b0545304605582a3004a063a601c0e3023122b629a90ae86ff1d543ad8b3e80a7121c2bd845f0e5e0a941c3818d06fe0df43a28053112f130485940538d9a1bb423a801700be018408c8353090222b485f806300c201740298897115e03dc85e48af988e30f46208c3518862f240ed803b058e127c05c878a912f018402f8c1917fe300c60880f70646225a456c8af0ea222b285fc759117142f6030805f00ba21dc44b8be717b60c8c5e650bb96521d4459550b98ea2252a85bca49216b1d4452550b3831602d2858cd5903ce007c05a50af8a6614ec2958b62a15b14ec29a8a38a1571d943a24bc783da2f1a82ec4b120b90a3e13a828e9fbf01d47ef4d6780b2359a854c0bf03f1361e2548d869587151c5614c0983b230225bec2c716f912561608494810700e40414e6584ea39927e8c1d51fa13d163788f448927032c24950a783c616920bbc0df02ed426606b8f7e90ff030c43f459783b6165a43ec05b10f9422e2be9098a05315e484548fd83d223f2667c393199d00de01b90289f2f0dbc7cb4ccd87163332852c61d19f1362e0658d8a98db15f463642bd81960af208ec0570239428e3978731032a009c3968193016611cc0f380a68ecb1cc401087649fb707a47ed4d0982163422850c36f0a9906ee02381ba9e5b198479650958cea19a43399091a12a424284fc4a508dd42762f7875ca1371ddc3db85ad03f142660c28572a12f12942365095815a424e14e802908d94246049908f80360a72155c22f055542362a884f8a1170614831508985e20d2a7a7c22d1e9d421e2a184f8a10b152c2944f118c423c425f2c0250032090a034c069000200345f250838dce1852840c5b90cd6177283fc0c10eb941f61e4803504ea0c8403687711f3a3eac20780a504ad41ee374834e979f00c45e7507985d60e141c0507787921042553caa702d541d60658094982b12c4331869e8ebb30543ae5073896e41c60f785a2a0df013408c506d87ca34ca835c7110b6e183a834c2af1e4d3f6e0788fdaa0cf083c163825097c303145f05065842a0902831c4d30ae1418637583d320bf170c015505d8cc635b282cc21b0539415e1998c309fff02fc033490d8bf60992480c5cd07d523f6257856b0b4523a61c88ffe91cf239c47488fd045a2402474c22904562432473c8e711e608bc47450558182019a829c21304c1414636c86d10dbe1b94827cf4904bd2b6656c817a9fd317bc7f4504b8b060712823c27105823f02275c4cd09d541163ab875311c5410e2ab859ea0831a54309503d8ad6064281dc1cb018605d23d9c0bb0f6540ce2438090a05f017c0b3502d83b240ae286811e861b0adc00b8021061a08f2814c1a101760202813c4770101409602f8162a0471b9427f502180c601843878614a0370c8c4374083854e020a80bc8330fca0c22809c77100cd4046117900f861240367bb85d68faf09ac3eb4ac38e262b0a805c01108291ffe12387fea00f232c802c751119d3b3640a8ff31e263fe4004811e9d7f1b9436c852c9b6336c46d54617858e2aba309c6170db2184a754c5030b493a9605880231c693a7e1e684589ae307446b84e358ce619a42364c158026001460a489986422262717c6710bb536fe01a8f571b770fac6dac8090ee5365e1c682d70789329638683670e492fa633c8744917f0f245f448bb93be0c02458cca519f122ae3d382d0914b0b8411685b119f21c147be489f86de1554031806100be01748028529113e36fc6da8d971b5236ec190850911621c34393489f8aaa1c9c2aa9005113e1cac384805f00c614a405880610c92229435182751d4a3a7c7178ea90a1222ec45f86871179229632488ab0ea6229244fc05f00c614a40308ecd1d7e38d474b85090e4e1c2438688bb1162093c44f5005816202bc78185a49b63099c6d84a4f872a293a801c383078140062be87449ccb09c41358e649fff19e411b882506213ff633c85e29fef16dc30a4c05839a30123aec75d04a53fc6151829d05e23fb61c383809fd7083c7f4c2c904a53f9e3008f549fcb1a6c2df860e9fc702b4352448b89163f861e8846a9fbf0b1405e8ff89fb715a40cb4fd79e92097277ac3891de93f462ac817a9f9b136c1ef86ea9f9715ac297412583ae04927e4c57b08be2f627e1c0e3032d)) (q (ReplayFast.packedGroup 6 0x19d43398a4d0ca60c0c39f90f71d4a1ce422688210ea2285c31e80f70cea2cea410c725089a014c39f865507ca194c07b86750ce6293418190f71d4a1ce450b89e31042282c448853318b2243c1bf482181ee225c86b87e08e4b208402946558e4a014a181c6710cea113439288210606240c473890486070f9433a844d01ee19543a889131f660f942d9867520da173c116861b0606219c32b896686071f7c41684f109de14cc364872b06aa0c0a489ca451401195607b8675089a280c32a8a0b120e278c48988550fca31647b94913a0da243e116896a920f0bc41d1870d06ce41641a5465587ca16cc30f8654904319cc33a89eb0eaa27a2392c6710cea27fc3aa89f28ca7014c33a8673149a194c48987551215194e22680530cea4254338867321da293452b8653120e1c9448783e50b660c6c03e847d10462084424886120da173c327822b0c3619fc309897d0e8e38041e8840900360972487c44d120e19cc51487510c7a289a392ca530ea2294431ec63d0e49241e33886752126241c4b68913121e239e32b88671092239a4b6c3e500fa11f4411882110922184836822b12fa195c4bb49078ce6288a329ca5700a619d43398a4d0ce211343298a59141a285448383e500fa11f4411884920da08ac4b64a5980a619d439f90f71d4a1ce450bc7110e6243ec2b6908f0442345c015465394ae014c33a8673149a19c42268653141a285450b8a1b120e0f94655865694af295c02947258e120dbc3924a578cea4402526c73f13d9194e0298675089a0bc452690fb0746061482c865310ce21ac4248827212643fc8758a590ea2295a87fc70d06ce0d2a875c5b521d60f942e7847d0c3e01f448850eb8ce642ee5148751144d424e33890fe949b19cc33890fb030a42ec5128a4d2126243a655c07d195542ee34590eb1452294c489886b07ca01f485d512585c20c02891cf7706114486388834ea23f42e43a5511da0b2422288dc713026214aa029c4bf00a5446631e8724a22f1364293511588fa3ec42ea482987ca01f441451138092025a888c22f07ca3ecc836510f94161d544fc4a019416195c500510d88f61f824b2c22d12c931661ab896a967727841708c5916760c0a62cc35712d120a607b847d104620a441687af09de3164264816d0ae126562e8862d132942d629b853b16993c663ac90b493db42441c481851e31249e4f8875513d9239e473906c9247249c3aa8922a213253c3aa8940a1731d6485c4b0f960a1d545874a71a2161d54538910913d1442e4f58a77221308bc1708306a20f2c243aa8b14a20b2ec43aa8b88a2072c043aa8b0ca20327743aa89d8944728a43aa8a22a1ff294c3aa8a42a1f70e0c17883a30701424e03e83e519563122029c053094a424a87ac029053942ee413847ca16719142ee47e780920242192c3250fce3dca7e6c85310aa1f944188fcd060d358e0248d629f9b1b242774d63819602422d4c63f0c25014e02983870e6216a46b18f0fa176386e3aa8759168116a602983870e6216a46b1ca3f0aca0a4c16b90b31ac6192487a45a98b52014c1498f0f05ae191487a45a98b52386670b8bc30eaa2e5270bc7590ea22e5a522c86b104e11e22d4c29300a62914252846d004e00741e8811921f643f42d480f70e9725843aa89488b5311b41e8844d0b522e245848b9d0b6631241f288671c321d2c3a38e171c360de4352837d07ba1cc42b890b30e762a7c17087031082132c5a9870f1f9916a63aa8bb1162a31241f288671c3220b42d484f0a1fb29943aa8a48a1f70a4c22687590ea2292c585894b17160f9407b8c491882219c63087df0aca225c8598aa09e1f3c3c01390969e1f16dc31b85dd0bb608e41e88f0f08d943e62db86370bb943de270818d0ae142c61168cf89ac743b431e8709216212c47df825d1ac543d635f84a50d4943ce5c4853516ad43c61f28f28a1df1c3c3074d178e620bc468b50ed87ae12b423650eb9892195c5294a458afa06145224faf8a6e24ca62ac38d18a931863988c609df31c3c30c4b458b1a2d12608c3d111c3154c27c48bd91c223242c688bc80a7014c6088faf072a160c39887450dda3be487343778fee0dda608cc111f5d43a687487530ea22cf2874cb3f0eae2d0286fd0df0ea61d5459350df967e1d6c5954c11870e1cc460890df21cf4384872d0e30ea61d445cc50e3a1c22e6c3ab8b9ca1c31d543ad87591789437e2418a3e92bf257c5e0c7550eb62f0286cd0d921bb291c86dc753149543663aa875b14c5300e2da8c02a1af218c62450d5803a090a869c4cb1081434609890849df33be425d802308e5433e0ff80b49df3160c25d84c31df205fc05a50cd89de432e4188852a193088c10a85dca18f137401550c587fa3e52861c34d2183079485fc0e9032142f64428f4310560c0c36484eca1670e8c7f850b1994a097430950af87520d32822c6830d162e3280bc02b05f2401e26e86ea8cab19542e74f178d9a1d12642cc85107d30461c382d7097611cc01180271822120c77cc7311e2e1b542618acb1fd930461be819103ba0f02029cc1100a532be55381689823304422f8207195d34363aa875915e132be7b4808d072a15ec0e1839503020a8c05a821505aa0afa43dcc5110f6413232accaf0ca930462bd81851df215c232bc5b50d16195a601c84110ce) (ReplayFast.packedGroup 6 0x3bd42d984cd09d61d4c5838b51153a11545ba44eb8b662d544fd8aa116161c1c11782e11efa41b222fc4eb172d0ab65e0890707121cc42c18a3f12be437c2d9845f1dea13341b690d906de081c1e282cd055a1d4c4fb8b51153a08bc7cb87c905510ab65aa89fb1542345c383822f05c21f2436582ad0fca01ec18380f50389117e39883890b0628fc86f895f1782061460e808709921b6c37286e907020a741d290591476117c84584b3096e18646088c7b10ce20b41b782070e4e3c1c0e04bc18aa62f02487c22f121d2f06850890706da239c3ad875521b22f045b28b3f14122ad411782e10b661c1c265876710963d8430d8a00a12b3ddc6994b758b262dd273ac3e508aa39d233ec6ed148215f47db867d21422962825c4210c252dd67cb8b7489d72dbc58584eb16554116012829c9a2f2a845aa90951495022e045904a982341146088b9a94b30e240c289950dd20e041d286ed0afa3edc3988a592126345c84545538b02154a84ac4cf1f2f0b8438388408aa73e5c36d8552921f243c4ee50938b0628fa2a4c5490e51154e086855309f528fe3398a3e98f716cc32849ed8afa06144f68572932b15f40c2838918f615d44ca8a56983b06141c48c1d18f6117c4ca85a4a11f08bc7d4508d8b6a1c143409089849e17c2830c41707c127d61fd89f4a05312bc2cf4fd989723f627decfbd0c9d3ee6031895489c700a4271482f845e4492275c45507ca13ac86b882e9f6b3ce44254fb387b6109a7c5d0cb0bad29067528a409e6f0bac64e4f3596de1d4444b4f0781ea14cc27647d58a561f542964ef596de1d4c5b54ea58c8e2802700c4cb10f137be6538c130385345e2d280ad040e3ed2667c4db1df532ae26d841907c132761b48cce992f12bc2374c6189b61baa62ccf81102128062aa8a0091ff0b8411488fe987f3eb42ed4c118d022e425d8c2130c292eae257846c973316dc5874b458ce2325a520cb45173229048704b99973a1d4c5208b98968b1d448718a418ce219145204b3b8b6e177a587c42121dd2c3633890f895ff19c42f14a8386ca2a0a555cb0914be2db47778b9494e329c461f8b1508aa2f0a541c3a307123c12538c4cd1e0d297e5b684cd165129660298a57895e1692520d0c9053928ee01080b494671bdc37e86f91555162e2c58a410b1228ea2c5c58d0b1628ca526c75514c5291606482dc94630e0417bc2f705f200aa511c0ad05b9285e37d86fd150528363778f8a94070f442364a0186de1caa23cc45508f127d62c0810d0aa21402489c10d122527ae1d18365211127a61148300932b07bc79a49858cee43124b6c3df0bb52596398802b05ee4182481c3d108e1014e02989030aa60dbc23d4903834a3862470c67518c106960d2805311c2240c84f49278b162d12481c57f094a11cc1ee8c1091c3014c2698579034a2384608909691c3014c0d284810af2134c470486d845e25920d2c1a510da427a44bcb6d0eaa2e02436c65700a521ae38885c30dd51ebe2c9858b16a51d1e1ac835d1309195e37886730afe3eda32ac581021a13fa23ec5931699069641480532052447c0d280530af21bc47db8675221e014c0d285790de23edc33a90950ce219cc26985710caa1ebc2d990ed02da1134117910700fa11f432b864f0eaa19fc3a38b8f1bde18fc49382450426184a3d7c5790de2225c7db447d90da21ac3d7882708f919562bc84d3089a282c58a8bb1045e01f42d9911507c642320d2c82900a6069481490b8834b014c3a884d30af215c43788fb70ce619c4752867502da43dc2268903034a285c3ac8b0b13f62a8403e822f0ca906962d986f11f6e19cc33a8759161627ec5c8807d045e187c88a8cf907c6214c27f87ad01ea069231bc6710b6e18dc2ed49678e1e1baa23ec07d08fa06941f180f509fd256e7c18308928b154427d49278af2134c028804d09fd248e2658b4a9227081c0e2490390422ec247fc357060122463988ef490533c6487e465387ca327223dc6490e55014e25f8053213d0c0e36686d10c1d014e02986750ce62934181847b12621d54495447b8ca6014c33a8303089a20a4448822f11fe3c3c48389130eaa01f4324847b14f21f841708902922701f453f864905c211ec3f0890386020d547d248ff8ce62be43aa8af4912319d449348298ce22ccc3aa8b228cab0b841ac910d0601194e1818a310eaa28b2181c0530ce619d42268a4d0606194c4ad87551289194e339873f0c86194c32a8829161d19563388bab0eaa2e12329c675140a1d544fa46438c86297a181c44d0ca60c0c32a91111121239e1b786491f49224602986750ce629343388891221113c679b84f09123194c0298675089a22443a88755112e241c31e867115322e0c17087030b6a195c324872310ce434c5a648978ce24412448c0530ca60c0c32a844d00fa03dc3388891176219243918b8b16b233d423d882e9123014c33888218eb22e2a32ac0530cea19cc52689230ca60c0c02986730ce2113407b86552206208431e8751220d20ce2658766904319cc33a8821120e1d545818a711f72195a410c7510ce6441a32ac0f70ce619c433a8b0d045e195458a86490e462c2c57f8cf51066241c3f2910a8e4b03dc7e68d328cab16cc226899510962184624430380a619d43398a4d060624143aa88fe8607195439283e500a6))) (q (q (ReplayFast.packedGroup 6 0x2ac25f8c1cd17e13b3602b8ecc912717bc4498fe8a1f3072c6b850f78f7a1ddc033800504a543be0218f3ca1d70b5405a50e3909a175a870c0f713c943761c88744a1af035481b50d3826a0d3a867cb0718214316212869921dd42ce36d86dd01e503160628092a12b16ec1fc85daa1271b9c36c834ca1171e943b9460b8c161baa82fc7110c29135e26984d7032d412e2de82330bb92db634a82a28b1b1ebc2c68b6ca08b07840de500d816611bc05350078b7a3c1a0c1c02b030628c27e4c4db07c13ed609580f298c31c4c6304f8d8426297a7bec04d0479222e3f2888b0e413d1e1fc84d509fd3cce38790069e0f19c48594efd83de0e0277ac4a90b49274626c89d08f8b1d143e281c2970b16e42ee8b851ddf01442ed4ea1842a0a82611c2eb06252d7e0f3819696970094611483f969620fc5af4dbd9d4236f41388eb49ceb0f440154e6587a23bf26f7c999049e2c926d7c0090ee935c606d811e9a730b5c15f4d17817e07da676cf0f099a3cd266bc029004a1cbc0cb8f8d0166333e66b80a699930f742354c858092329a590c6ef16421bbc6088cce8c7b02ac31e4c6d84be297a61ec50d1ae12c8617489d092470ab44918b20830306042b84c1f80623d5a51fca3f1b3a399472d4c1d84524132608c713200d2f062ee86e706210416082802a970b16e452d85dc96eb0bb4177802a960f0bcc583491580962452555c1ed02d128fe5558a3e960f0bd4015458d8b1a2d2a083c107062e0bb40154b01961611545b74ae595d61a2c5724aab84fa099c6d34a999b6e3abc1388e9882fb05f40de4a718e26137417a86ea94bf1c4c7a34a5982620d2218cc10b06312906374834a947f3a247328dae80d3016c0344a3b9a720a3414482771b49285e07280e70dd51bde337872d0e891b2e37b86ca840b081486749ed93da3a2413c8dae93ef26f41278b8e93db09cc1458da6802f005c011805d00c610242254485890a1d124f5d00d0601265636d84f8908308bc1168968907f115457e4833910a1c8238cc7110c211b2e3808703150d18f605685a6855b13342678b1c810f021c5208553055a30f22a9c7590aa5172e29c8b188aa7021c1568a41220911c684a8300810f3ccc04341179e5e0f12043c087055a3862043c0871e7611c43a885b3022e021c41985cb0aa627ea2e5c2ad21f605b48728b551e6a195c2678b0b08aa321477745538d9608bc23885b3022e021c41982ad142e1d445aa8f351542133c31e44bb840e0f02238c0871e761b2c08b82ad13f208bc043883316da16cc5a984cf09762a7c38384708977045c156808710662db45a984cf21f605b45ce90e50f5e195c2ae8b09107e115486b447185c2210222fc70f0dd6170482f4087855a386423886cb022e0ab42d9845f010e1d447878f350e3227ec4f584cd045e18f42a98aa0810f117c2388117010e1d444f5445f8b6611c43658117055a26543a88f0f21ca3cd422f836d099a12ec55086fd0b9526562d984710d96045c1568185010e43ec4ca8a1709921d4478785cb154127ae595896b8a6e2d52365c6cb0ea225aa419c087106525ae08b8c9d1495259e31689be8d97045c1568c9d1491045e3ac81168aa70e8c3898552822f11c479d8967055a045c87d905902da27ac388875516ce282c5de87f3107a212478889d6822f1d544b382ad022e41141c486cb14ca05b45b387f3107a2f0c26785b31f2e2ada365c5571e4e0e042ce8b6714ca2f0c5058ab7074a41642c484cf0b6608bc1708707026e397c3658e270fca0c841804967855a259c44b8087810e0a724b3c755055a11c45c0883389a6265208bc117106522ee2a18c82822f0e2408b8cc8910718fc82548338eb211c23b3c62d12d511c61568a41220a3ccc156847113f23cdc524822f172a16cc5ce876721ca20cc52f8883153e43ec0b688bb09770e8c25d488385c21c0c420c6cb0fca0c041ab89bc90670ab44fc822f172a16cc5ce818512ce43ec14e8b09153e021c83682e10e062d4c419884a88e30ab4238910e8b5b0b843818840810f0e240c2802907020e942be8c6d09b216642ba8a3b010e11b2238c7671e6e0ab423882df0daa0bc44148e190eaa43841178ab706da441c83688550fca0c041ab89d688e31d9c79b82ad105238643aa822f13da225c2388ab721f605b42d69107110629c22d6c3a3055a43841b684bb8d9a154a238c2ad13da225c87087551e6e20a43b38a4105c2081c238816d02fe08fc4eb835706021f6c25d8f3914e112ee1b68ca90b5a33b425d85a288e30ab44f688970eaa238c8708e190ece29041c483811e4e0a741d2801b005227dc8838471081239d24fbc4bb183d27b6156875511c643841c481850afa0a7400d89671bde27b24b3c389030a0a741c083a5010e0db451d86d31f922652483c2cd055122ee1b68b091556220e7da906c90f3136c2e089668ecf0ab478745cb85c20d643b388790b96220c18085cd0e4120b630f862d136d18f617083591175154e1b2911c86db19cc44842ada142154c156890714820e24398882d170a2a645a68b8b18322c8c265909316020db45218a5916d211542c9855b107a3e5c2da863d1705257e3849118905b0ab452087550eb6239c5d742ad8aa60ab233ec75315390ab685082ac89d73c7c27742ad920e2f04156836d0cfa239c86e895f21be) (ReplayFast.packedGroup 6 0x20dc47bc53d0eb214fa47ac44b11e7032c2478c1a91bf10a42188d64840b1bbc37682051299234e0eb8d7091871bb43798a390dda1bc458e80f7126922a637686f11e1d22764a480f7165107fe44e81ff0d9a1b4c8a680b4913b1b3436981e303be14aa102c6ef0de224b429d894083ff1b34369805f00c614b200bc5330dda1bc400b84e9113a07fa00bc6ed002e081445489a9116f14ec4d248a98dda22a45b3875516a522a6377853b0c5a2d32102c6ed0de207fe58c8b1c802f14cc44e801703fe14ec102889d0c361bbc37686f3115203dc4bc8975116e187c4bb48a98c361bbc47986290c3e23dc45b88f489cf25cc07b88f0840b1b3436984e70a5a017c3778205105a26d2273c6ef136a108441641ff802e14cc44e80f50dde1bb4379897b01ee23e4273861d03fe12f437688a92341139e3768533113a1bcc4bd80f711f222a4102c0f50e761b3439e86d3084214b42738526802f14cc00b8204916f1b3436884210c1e1b4c29384b70a5a07b426288b6917312dc29345e78e761cf446140178c362274310862d0c5603d439d86ef0d9a1cf437686f30da6005c46f861d12f2108407b852d0a4e2574273c12f0952303200bc6ef0dda1bc425e84c5097e005c27385e7171d07fe36686d3025e07fc4cf852c8bcf1bb43aa8bbc89cf1b3436984210a5a04bc05a42058a662274273861b01ea1cec37786d10d9a1cf437686f30da622e452888d301ee2534596852d0a4e046c0f681310bce183c25b88b7019608140e245e78dda1bbc3798a5115460b841ab8ba304ca093c3828d050652179c48f4b2d8dda1bbc29986d308422e8c596911b04ca2a8c12784291a052cb62908207133f10cc0b148b98a66227429d86270c5e22e4210899e91731b4c36685330a4e14b40f686ef117212a445b499f8dde1bb4378916c917313145c348b780be02d244ec61b0dde1b4436686ed0de21b4c44e88b9166222dc313862f165a467c8d18b2e9173186c36886cd0dda1bc436986210c5a18ac59a88b9234a2cf244ec61b0dde1b4436686ed0de21b4c44e899b134218a430f899f133a469621091a38a5a183c29381ed096e468626280b4a33f1bbc378842116592c6637786f1163218b44cb5133807a44ca499c6f10de624cc51a80f7162d467628485071ad5466e3888352a3330a5c14c8240a1131c148444ba78de20e545d35197845a0d5c1708fa8a32b011c04b519385da0c42867c6790bb93bf6867802a9d1712dc2578bf69cd307a477e4db19cd236c46d04e699d1609c41358e689d17398413e8e8aa3231cfc3a081c28f4f45f413e87a6a13b134438981310a59421e378872f0af21d12062c03f018931c62688c7087370e6c17283729fdf19dc2f14ca7890e011c65340e781c6039c2b84dbb89a2421a63fc69517ed302e18e8bac980f1cf439d81c0975b0b1c12b4ba184ae3fbc83b4a418db62902559c20d0cc60a724e5c4a12139272601a83cb08ee36ec4e1c0b900cd14062bf85009127224c63f81a1180d224e0cf819b1815188e6e98dcb1baa128410783c9112518763118ab3138a274c30e89ca92d327144bd822f12d12706114822b14a1188e5d089c91386188c4e049c98c3e18a44e44ba18c4e18b43178ba095672acc5d6862517452ace310862b17712986559835714c145f6019917ca31f0a2c61b518d84ca097c19b8f48a317037c08f51899fae18528c3c0df02f146161c781c2a30712bc7f05181839625428bfc22105351e9e3d382cea2fb09f4033517b86d61caa8bcc2790bda1d728bbc3cd0932103a501c4a514050dd61728374a2eb1f6443f5173841e094a8b8c043048608f433c85daa2df086c12e516d97062cb429d8ba2a2d712b41eb8426a2d308fc12682e906c20e2c0268312a2cf30b42079165801a004c447516387a22eaa8b0c4a30d253dce07b8f72a2bf04c40b4470b818222ac03345498e1615227c6cb750056040418947f786c60ba47c687f6a2bb044c2a884fca2b712bc23551598b7e18421e1c203074e0f0a59cc38b1671455e26e852ca2ab1834225515386ca081c1e14b3986c22ce28a8c86318f539d60288e748fef0d8c636455d8fee15728a7c5591c913b062f785eb1d8141fe160907ea29b304c2538526a297077406a8fd2a29307740c75147835606428a2c0551f81450e7a48260a11700c406e819b017e05e48458f56a28307642838d70a27f127c560513d8a122b0289dc0d100ba07bc3dd513989320f342064ae788ee2b9a89bc29f0536088c33350a98b56073c85440fd806203f289ac1d1023d0ebe1d78744946f076451b5133879213a41f451318cc61a82897c0cb094a121c048801d08d5418e2bc9062a25b07344a84f1f9e3e33d208ec0bf023a00c4484512b8eaa2322894c4a1041e224a62ec58118b9449e331846c8fe705cc3f949458b0204344a24951817e254288ec5511d2944662c08f2aa2230ffc5a247658eca02bc00f8fb70e8a0e3c0c751098aa24422886c06100be401637386d9069d232e67785f29193232480288e71195442e4328c7a919f19d416b86be919323243a988cea047408c2f0510987fe32e2881c67122030ffc7ca50ff8c1a097a87ec24304820e4424ac2e906c60c4a18cc321092902f61c98318810702f4041504b8cf2412a611c385184532e62bc8cb899af1cc466b4ab18596)) (q (ReplayFast.packedGroup 6 0x17bc1908259001e04828c1cdcf23060c7c1da8dd0a307033409181c703b22dec8acc4a91bb544b668f8509225945367ac821321f944b60ad8dd8a23701b413c82851b9642fe7ac8dc8a1073ecc6ea50579ee20df47dec8ef1b893da602c8791111e1e5c009845c9def03a46ac485d84ae22347d58001202511262238ddd0d523ec42f784a10892030c6e3815b02b237646e7871f0c6621747ce8fab1ded11262238ddd0d520b247d88f6908913ec613982711bba3e5e2238d8c9ed317bc2508ff3203a3bde20780131fd1280e2408a029a3f05046e14a898d5209cc1608a890946376c68f800522763634229c45300cd347e35485eb04e60b0468f825294f317ac5bf8a789bdf10cc6c64b7f8002002c5bf4aaf955e370a6d8c27d1b9136ae21e8dd29b3b19843524ceb8942377c5638fbf09862f4266ec4471bba09dc0a38dce8bef1aa443a8dcc8beb17dc2fa4cad872a02140e24515905203dc88f450f8a2a143c3754ca98a32147c7a44c57941627ec29d89f09847443c3a88c0d8eb227ea603c5250dd52f5e0978166830315f40c04ba399d6315c6718b2d18652d861e48d14969b072c59ec50902452cbe3ac89b4965b142400b4b2780a21022434c0b910d12c9602381189633013c08c4a998bda334253cc2c904f21ad2536c77700d9284e0e88f130f521edc08f8b6102f125e637686f10de629b44bc85350a7228ba4bcca6d0dda1bcc509897894db1bbc3768a6d12f214dc5c4822d137929b637786ed0de214d429c804a948714242828c749477141c00b4a2798d635a4621919d002d284e29b8a4893e7121c87649ed8d2a45624ecc0110819254e4a18e711d3209ac6db4943928609e41368d9c9287396c1428da6926724cc730828d1b3124ce14082831b55245651d89ed1531242e13682791b4523d6077818e917336c448588b911ea36c448588b91b35242e6d8827f050a09b46d248f584e63662244c4890ac2460a478c4290bb513b6265853709d9156e22a8fbd0ab5200e33d8ef68c6b00bc31a89c310061dea461c07d08fd22e613c828b050a39623cdcc1d0f360aa2454c6710d7d224e36e908290db37242e68dd290cf06740fc481390fa204c7e847e989b215da33bc6770bb5193e26784551f2e219c32747dd820604ac2a381668edb3da405a4703903e308c02691988bcf1d643ab8a9c86530ca451745538eb2284a273c21321fd10960a2834c86530f945134327883a14b2102caf70ea22be20ffc0db024103e635e8cd4802f005c10582070a6607fc49987591185012e598822d1341005e21280f90096081437986ed044a13a429980f51152058c02f80170d9a1cf439c86d311be0ca4856812f0a4e12a487582bf019602d2102c6ef0dda1bcc102853b14a225ec11589da840b1bbc3798973148608ac4ec404b884a13a400b86ef0de6012c11f8cf108763382025c53301ea22a40b1816b01f21094102832700960ca637986ed216d012e0cc853301ea058c376816b0de613a402f86cd0e7a1b4c29d90ad025e149c0258893217e166487590570781012e37986ed12f6066429986ef11ea0ca40258ce10b2201241218d1d0426154a025c6f30dda25ec0cc86ef009616bc6548591048632c4109827119590ca621d8bea864f13a437686f3064e242c29d8910864f1bcc07a873b0dde1cf437881c5180e293c04484e700622fac5eb8a6d08110816212801709d2237a07cc42509d214cc07a88a902c605ac00b873b0e7a03dc07c8b19040a071460383270652293c04484e68aa709c468144e78de6139c52e8ce089cf1bbc37886f3081200a4121905714f10ca637786f3047e245467043278a66058c6038d1103ca03a439e873b038a05ac02f86ef0d9a1b4c82b83c105620c9c46f85270bce1b4439c8599095e12dc0cb86670aa50c9e43689f3045226d2102cb190fba22a42128017164a0c9c07b83290de6081411684e686531bb429d8205045a23e2193c53301ea058c09782e10dda05ac07c80f709d2017c08d83550eda14ec10290e30fd20c9c3818960864f1bb447c86ef0da21b3439e86f30da60c9c19483970492093c1e08a791172254a3b6c0f712861db447849438dda25223b6c53301ea058c09782e102d61bcc07c80f700be046c1aa86ef0da21b3439e86d30dfa1db41938329072e092412783c114f2250c45cc23f08423be445c90ea964b1094461853b12652c6607a853311522c5e1b2816a954711fc7d885d68fbb1f742124a7997ae32a48968cdc8fbb1bb43ee853b134b1d5455b485b8d8e0c023eec6ed0be72a7c3a88aa0884b14cc07a88a902c61bb40b584250be61bc470d45f380be046c1aa86d10d9a1cf437686f10de61b4c5948b17145a25e409781310a4e29e417086fd0eda0ca419382491bde0e5c77c83c1096e3cbc87444258a6603d4454816300be046c0b58355002e1bbc39e86ed0de21bcc20589a5154604bc0988b1916522c8c516897914f21bf417085f3084a1db4193839707823cbc5958753164d1db63ee87e88be72c946f785b10be60ca43b6885a963316bc2188cca95471bc458b8431199616ac6c249a58a6603d445481630dda1bc42908b1d0eb22c5a4cfc0bf1ead22a645484e9002e111c21e8d64906b3e7441a49798dde1bc43798b23133208b451649778fa244e24aec6ed21cd24b63e8806c923f) (q (ReplayFast.packedGroup 6 0x3340b28dd91b8645bc18d8dc71baa14245a687a110320a0c6ed849f1b550a0e8b78337066201a40f4821b1dfe3fc48d185bf0ec501a603490fd1b8501a68b7806902360a0a099c3651b9d02be2508dde80d336340348f5504ca37248d391cf1b8501a60348ddd1b1a17942fd86010bfe377c6ea84a1115e370c0ef8dc7017e22fc6e9916f015e30045ff825b234e0cfc0998d1b1b9122be0348ddd0bf6377c3008dd5094247448e68ddb03de078c45751d184ba084c6e491cf9b1a0a046e7827d1b9a0eec1d888af915e371a8e6cdd50a1a17940e3831b02461e8440c8d2680d33634142828d051637246e78dcd1eb20cd41988dc300d2472e1dd8dc6a347097c2fd90ff1baa377412e812d1b86468c2868ddb03de078c6e3828300d1468e12e812d1b860c6c12f85e5038e048c3d08f1310321ddc8d18d8d00da001c20851a384ba04b4141512da0ee374a87ec12d22dd3bb642188149d9b12842178dd49a4f143420948afa33e01a46ee8d8d017e37448968ddf115e37543008efe915f071c16584a1115e14346ed81e91b8a1e5403b8768915f3b344578ba1801a1054303c5e51dfd17660348ddd1b1a02fc1098f591fce3d546ea85e50bf6377c25088bf1ba601442ec90fc80d3363405f8dd1038e02bc6008bff0c0e377c5d08285051a37246e782131eb23d542738337065a0c6c2f286051baa1bac0348ddb03d237143ca88ef1dda1e847898dd310321ddc68d8f5709c2001c20784991a4d2e868cf8d8d017e071c5d08dc9006622cc0338dc50ee207a47e28ddb024636be28685071baa347e2178dd89743181c6ef8d8d017e37442738dd500d230dc6ed877103d22ac67e28fbc8f4f36341458dd1058602fc7ac8dc900661e9c152821b1146099414e8dd50bca198c60b8dd68c0f363405f8ba11b8a07a46ed84a31a3e37440e380af00aa30045ff8ab1050a0a346e48dcf04263d640348f5506360cdc1968dd50c0e1bac0788d1b1ba63c047768daf0ee12ac68cf8dd11bb602fc0e38cbf0ed62ac2034c0bf038e02ac286849f00d20b2c1618ddf1b9a1adc809c2af05b92e8668f81c71b1a01dc5d08dd50bd212845a49013050a084c6e44ba18436037c6c691a3174146c635482d2a347071c6c68f5906363bb42148dd2a027037c03b81c70d55347e6c6809b05960b146e88dcd043607ac0f38dc31b8a0ea45d0cdc900660a144598b3d863609721d4cf590752351246ac775000a404a3f7c5e9125a104a3c2c4331ba91ca60f791a8877318341a8c4b5084d0c7e0f58136843f45bc10f8283819a0d943c2421f887a37741a383351b9e087c12f831f008637244368b3b050632944e2871f23450c7e12f834700c210cc0968129236600ac25585c10c1d087e6e78ddd043e084c6e4886d0bbe05241418dd90e521c7c4e24121896a1a7a066c159088e37742198dd506a2056c6ec8121019a37446e7871f077205046e18509063e261c2a489808773056c6ec84331baa10f46e98121019a374402e831b1a3e075c2848b3d0f42206489f91b086bf179412f43518242111c6ee81591b9e0a0c1448dc91b9a010c1098f551eb20ee487e82bb087a3e52090cdcb0242377c2238ddd0bd60b240ad814102b237646e18dcf04ee0c8412b87bd0fde0d7a090cdcb024237341a891cb1ba90d462238ddd04e6056c6ec82c10bda10f46e9814102b2370c6e7850906422e82090c15b1b9604841dd83b506a104862238dd91bba0eec39583b51b9e374418e82770e3e261a066c0cd1bba10dc0908dd4819b03340ad8dd90282370c0ac8dcf03c2017430d91cd0e3e02d46ea84970a12304c21e8dab1bb6421440a81d91e262cf418d8f5904ca21b459d88d516ad473602e80cd03c210128e5c4b5019a017410180b494d700240058a6aa2e709ac8b951c9839607348e3cdc3068237428ccc5030a1a46628e2c1231b85470e45182651baa179420951c1816e03442188d8d231e37728dfc1ef0b4946f61be8fdb03de0eac6008bff1dfe1c4419d86070dd546ee32682a29f130044009811f1f12094a8dcc815102e3c4c7bc811f001e094a8d9c05d019e02d204fcddb236614146ec81451b8e073c0a58dcf1f562c5c18d8055016e027c6e883411b9609d44a88775001609424a8c0ad015602a48d5409f839e1fec58b81290636015405b80ab013e46bc1cec0d71b99027e03b809f000237141ce8951236f0dc40cc818ea367376c7ce8b17016e10348d9800d000e373c7ab833506663e646e58d671ba146d62d08dd2a3672c5c7ce80d506aa01940b5840d079210e46e947af8ea21eba8d7c1cd05861dd258bc05f235e2c5c09690d71bbe128c8d8cc131bb546be24b8131025a10bc6ea849f235b16946ed51ab8582303c6e651a98956169258bd1a901a22c5a8d4c12d00be125c05a51a7850209ac6e783351b95346e1e98d1aa34b01846008bff22fa019c6e4802d042600d401583d31ba5468e0a48dd8a34305146ec5199826e370a805c49f201536ae5608daaa307206456041218242377c896c5fb1dfd048689681411b86460c6e681591b9e04846e584a10882374c56088151e2646648cfc31b22dd466609181d703b23744805d13b1bb5048616284a11f6217bc19082570f7a1f047898819201604828c1d12d094211046e98ac1102a205c7898f7902b2373c8c18dcb0592) (ReplayFast.packedGroup 6 0x2ffc4098ddb093e126c6ea8dd706a2197c603481380d230045ff86931baa204c24c8dd690271a8c2618fbf0dd6148c2d246938a420d422cacdd70cc6182a12cc01f00d202dc81b41f581d237140e983970252372c07580a101b2007c01280691bbe096405b80b5094e12a42528dd51bb6375c2f7874d0ab21a4c2828dd903ea21c440941f58952376c2528dd70ab202743d4884302f216540fa877f828a371a349cd751dda165a12ccddf0d2604ac0748dc500ee02840e981291b9601643bf905b108a09646ed89570bde17ac6ea8a91886237724abc74d072e03ac07480a1004a204e8b083a98c9a182a12cc1291b9601640748dc500ee02840e9877f1ff23fcc82d8f79004e255c6ea85ef0752373c18e8a9104b10ea60948dcb0bde01640748dc500ee02840e98ff91f323fcc0a383a91b191dfe07580e90946128424e8ddb1baa375c791916a8d27377c0948dcb00b203a4034877f0e1e204c3498497094646b2349c64d0bca377c6e281d3072e01dc05080270032007c012905b108a1a4c3a68ddb18223a2c3a0866f14620a6a608c0690b49204e074839701d60094305477f81d20e5c07680eb004a30045ff86eb0b7e182e1518fed053904a6094877e8c0b11741b891ba8143009468f825d1b5e377c0508dd51026347c06c806918022ffc18d82f51f7a1794302869b0c16304407684e11b86169c6ed8c090cc6375a7decd1f004a097a6d7c8131a3e009433f82cb1ba236bc12e825f1f2f2fdc33783a3053536be68f802504ba204c33282cb1ba219fc0508dd51a3e029404d802518022ffc17a83430dd6138412f85e50c1e3e5c45f91b4814336bc7de80a11ba13ef617a88131a3e009c6008bff0596377c306866118220d42050cdaf1a3e0d046e1831b0142036400f80691faa3c4c3bb8875094e37348e080b49dc743fc6ef4daf8efe347a409cd1f004a204c12e4d6d9fa2375a409cd1f1026377c7b882cb07463742409c4ab1025359e6048dc290270094151801f1a3e009c00c802518022ffc17b881304be182e302860a9027009c1b88d1f01b201a407684e101e213746e184731b8a375c35285e50c1a375440985a71bb5347e00f8dcb16fb0b246ef8069095646aa32fc4b10cbe35b2566c4a114db21d46ea490984e24152069c0d307760b746e782af050237223e0c0cd1b1a372c3e082750776373a3e0c67f0816184c6e585e5019a363425080071fd61e264368dc8800f1f047d588190ee2103c003806c8ec7198c35243a99eae001c207406980d2372c1d48d8d019a371c4848ddd14da09dc6e7815f028e376421987891b86375440a8f130ec529b61d48d8d019a371c6b38dd916fa1e845368dc30f0a1d8e0348dcb169a1d8c5664a6d875236340a38d1f121237741d48d8d00d2372c6e78daf1b8607ac6e88a6d181536be6b383a91b1a033408d81649acf0ea42228d8c9a3f1f045bec8190f1324246ee83a91b1a01a46e58445086610f46ec8dd51ba617b483b85050a121e246ed4a6d8bda1e12484c3a91f2d1e260f68dc287530ea46ee87891ba207840f581e703de371c6e187951bb602fc21d84311ba6375401a890920591e261d48ddd00d2372c0e382c70f12370c0f281ed03be37146ed8dc700ee02fc5be87b114d92df60348dcb00b2071c3ba849f14f310c46ea4a6d83fa16ac459c4431bb11e260348dcb0646071c4598789024637140f48daf1bb522ce0348dcb075237743cf8f7914da09ac13888b294db01a46e58323075237740e3861720ce0304459cdc91b9a21b61579098875301a46e5827910da02fc6e381df03ba07846e18dc51ba20c8c1d48b7d1e260014536486d916601a46e58279038e21b46ea85ed22ce0b1c6e882830ec521b64368dd700f201a46e582791dc6376c459842f1bb230dc3b88f991f8a359c6e881eb03ce370c6e285070f2a44d2436c0691b9609e477188b3038e10a46e98c37006a1dc43b9877903f6202442f8a791bbe347c1608dcd0cc621b45ee4d1f80d2372c02c81c71f8201dc6e281e503ce347a53cc279059229e2436c4210bca10a46e9842f1bb243b47908475090626147de821510da18c485a83ee9f7b155c0e382a3053a0dc40c58dc50ae205ec37480df1fda07ac6e14dab84420a8a459c0691b9609e46d58ddf013a3b8c6ed849f1baa22cc0374ee380d2372c0e381ed03de370c30b8dd09b57027405280691b96071c2518ddb03da07bc68fcaaf1ba12b361918dd091673eac0fd8fc5014a01a46e588b30bca094c12b820d001e2b346e183231ba207840f78dc71bb621cc2838d1e959b071c05981e503da37146ed849b1bae0f5c33182a308e60dc456648b39f8a02740348dcb038e36ac6e888b31bb607b430b8dc29b5707840f581e703de371c6e187951bb621cc24d850322d6375a459c09d014a01a46e581c70b0e126c6eb83d722d62abc0f2905c915f030c0608dc7019a36323b1c1c703d6079c0f78dc30f2a40ac6ed45d9858a46c21d4c1df03ba3ef46e14069a2de04b403442839e261ddc61b406980d2111414140698752370c0f9806902c50ea61018dc680d301a41d48ddf0436468a1d4cd8d017e071c766919f0ec6000400180330ed2372416285d9075237323b1c069233e02fc0e3876300ce0024771476380aa01a40e380bf233e22cc7e08dc50596079c6e842838866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ac30a86b3226111763498dd10f52373400f8069115e1e5c05a80ed1b86074403b816d00ae028406c8027003229543d2845d06360eac1b882f702f603cc2ab860488bb1ea422e47c182be3632349c7a91b9a17f46e580ed1b860c8c34947a9803e01a460787978bee12ac6ef46b58bee377c25580ed1b862ffc600806902da42cc2fb8ddf1b9a1ad418d85fd1b960c8c6e887a91bb6007c05a88af03a2028403b80570f2e29543d280d900d23f8c1d5866306e235b23d4c01f004e00640128d9d0756405c8df47978bee377c21a8dd5003e01a424b8499016a375c3318fe28d6b37342fe8dcb086a37540768dc3003e01a43498dd108ba125c80580b501aa36344378dc688bb3734457845c8d2722bc2fe8dcb08ba03b46e1801f00d2125c05a80d101aa363480d8dc68bef10d46ea85fd1b9617bc0768dc30bee22bc32f86931b9917de21a8dd5094217f46e580ed1b86074403b80570142416c7bc85f71b9a3ec42248fe911aa36322fbc0ed1b8617f46e585f70d270c846e783230d1f0ec46e845f7886a17dc6ea465f886a37540768dc301b2007c03480b7016a12a42528ddb1812375a2fec0250bfa097a305c4a90b3d181626e863c8bfb05b421a8dd501da007c01280690bfa097418d82f501e6138426e845d092e127c05a863d1bb517f62f284351baa03b46e180d9003e009403480b7016a12a4252825d1bb6375c18d8c088bef128422ec0ed1b8601dc0e880d901421da221ac43501da370c2fb8dcb06460c846e88dcf08ba072c1d98dc688bb03b46e184350bee372c1908dcf0646374422e84b58762373222ec4331b1a12d422e85e5014222bc1388b7f0d6917de0fa8434896b37bc0768065085e12d42fac0d502c512d624b801f00d202d222ec0ed1b86036401384a7084e140c2198d8d08ba028c04e811f1f0a12d222ec4a7086636340768dc3003e01a422e8ddb03b217d405b80b488bb129c21a80ed1b86007c034845d1b9a2aa406b8dd116f60c8c6e5445d894e10cc6c680ed1b8601a4457845d0beb009c25384270a06130e0768dc30142036408f81751e2600044624435894e10d47898777086636341a88dcd115e12d62148f011ba510d60768dc300d210d422ec1cb1b8e0354672443581da370c06c8fd486a301a443a41f5804a2cf2094c93b1ff103b600f806906a202d42ca85f51baa130c6ef801f00d20d4405a80ed0946376c2908fd9098a361a076c0e91b8a07240948dcb0bea37542618ddf01da17ac54840ed8252372c02c80e91b8a01dc050801f00d20d4405a80b720b6211421a87a90bea375425a8dd70986377c22e81f51ba203b407580d9004e30045ff888d06360eac1b8817b0aae11cc32686650d1e1bac2fb85251bba17f421345f58986377c22e801f00d20d4405a80b70252372c0748dc5014217bc25085f4896b130c6ef849d003e01a41a880b5016e07d46e881291b9601640748dc500ee03ac05080d90c0a375425a81351e460eac6ed837103aa3e6c7e844b58c0a37542618ddf093a117400f806906a202d405b81f51ba204a46e580e91b8a028406c8027084e179425a91ac8c0b130c6ef81291b9617bc30244c381da03ac6008bff0986210c1a8860b0d461a9c03480e903ea374426186631bae117400f80b5016e371405080d9068a0eac1b88f2f1b9a0b4c3e987a51fa2376c29191be8c172ffc60080eb01da130c3318dd70bca180c3028dd48987007c0348351016a03b4075802718022ffc35286a10bca180c6ea86051bae130c236460588ba007c0348351016a02dc0948dcb01d2371405084990beb459c0e4859581aa371a25ac05900ee0754446843506361ea41d583711fa11176034835103ea37440948dcb1f6237348d9845d1b190d461a881f51ba204a46e580e91b8a03b412c8ddf094e12a42528dd51bb615dc6eb85ef0ab212d42ca8d8d018202fc6e68dc7028a376428287c102562d1a2cacdc5094a375c2548ddb0ab2129c6ef8595088e184a2cacdcb094e37542f789ae896b3ec46e6845d19ba363222ec27507530ec46e7435181d237141a881d522b10d4625280e91b8a01dc05084970252372c02c84350f521e443cb83511bbe3fe47f980d9004a375c1d482a306e23f446ed84b31baa17bc1e6840e8753375c24b8077014201643c887971ff23e6432683a90ab245621d4c49708ba0f341e58dd51ba610b42158d8d1bba09e461b4351892e036401284b5096e12c46ea8ddb1bae15647e883cd0c0907d60948dcb00b203a46e2807701d60284012839703a607d412c8351092e12d425b84b10f2237546ed8dd70f2e15641e683a908b90d460fa825901d237140e983970252372c03b80ed01d60284012806918022ffc1a885e50c0617d46ea8ddd0b4e182c2ca864d0cc6376c6eb849f0ab23da22d3c06904e609e46e691b31b19165630586610dd61c3c2d2435183ea03a41cb80eb004a165401381f506a21a4c6ea825901d2371403b80a103a604a46e5805901d603b400f8069016a197c3c88797079a1a940348c0117fe193422e85570b4e210e33086ea8b4f148c2d3435183ea09640748dc500ee02840e981291b96016401380eb01da007c03480b50cbe1e443cb8397004a30045ff8ddb1086375c2ac860b0cc21934375845d079a375429283509087198c409c47308da15ec2b8465f9802) (ReplayFast.packedGroup 6 0x371c45790f720fe1edc05184c28ac735646e2451f9bba22cc6ee83a906be3734223845d095601a429990250169130e2d781fc88bb12ac03480cd01aa363422e827116f6372a22ec8af019a363406a86b3095601a486b845100c6370c6ea815d1bb2142461b87d12272375c60a86630bca280c89643a986be37344578ddd095601a46e784470862110c21d8d8d1baa37646e98287186e1dc47ce845d01aa12d46e590d708a20ea46e180a3227912d60348b7a88bb3774221844702d510d62fd86a28753017402f8d8d0632370a1afcddd061a17e46ea85fb1b96111c6c685e50876374c01a835f1b9e0eec1d88dc71ba2267c163877110da3eac8b98dc886bf01a483e8dc300be0362186cddd0d660aee25586a2851f0174817420f863600b46e5827504ad00b618d8341176e3742002c05f017e371c4578dcd013a026c05b8069206e21d43df820f1bbe37546ed88170bd23de442f8259051e37640a18dcf051a1c7c3f78631005a001401985c904a637248a68dca851f02fc3bf42598a0a4682003c8af1b9a01a443a8dd5017e371c04e809b1b860964284850d1bb2376c0ae87bf1b9e01841468dcb0bda0c84003825684b3370c4578dcd00d221d46ea809d0132026c12c8ddb0f7e12a40308dcb0b4e17b47c491b9081d09666e188af1b9a01a443a8dd5013a026412c820f1a4e01842f68dca84b3205440c8f130ef6048c816831b0006446a107c069016e22bc6e690371bbe21d405a8dd5094a34541e68dd683eb0d446ea825f0bca01a40fa8ddf159a22fc05f83b51b8d07d6030817b80d20362078cfc50cfe113410d916f1dfe0c6c1a08f9720ae370a077c4291ba600d42188ddd094e018c03480b510ea3f6405b80d51b9a43b40338dc70d5219343b8877910361f64544887f1ba103b60508ddb093e3754217811b02c5036606b90368143371c6c6809d01460294050806101b2372c6e6828f0d6e373c34780631baa12646eb809d014a028c0308dcb051e373c054849717fe0c8c3eb8dc905ba0c3415d90ab0906131a050c0690f7e028206cc06900c2018c6e58dd510de406c24c831b1ba2375c47e83ab0f2a37141b880d88143371c6c68dcd0142372c0768dd101de03c20bac7b51f32267a077c31b1b8e3634051849700d230045ff85a50b4603bc28187130aae13643ca8dc502463d243cc879f0f4a1f640bd8371054619848bf89d1054a0cb43c682871b9d03c63d3890d1bb903be24b806918022ffc07785a481db371c6c680a11b96125c0348c0117fe169407680ef91fa375c24c8dd50c1a32a412f40ed80d2125c2d28503013a007c3ca8dc501b20dc443983ab1e260cec1a183310eee373c14391a4814301a4437901b063637441d5837101421e546e280d98146125c2d290730a06155c56c88728143125c03480b518022ffc1bd88fd1bae12646ea85a520e6146428f85630c061bac7db86591fc5007e21a8dd508ba371400f849f0932376c47e8dd6803f11746e280ed1b86028406c801f00d203bc6ed81f501e2377c30284b7016a03543428dc720763732078c0ef1bb611746e2801f01e21a146e640f1886a37540ba8dcb0bde03bc6ed80f103ea03b46e180a1003e3ec410785f683eb03bc6ed80f101da370c0778ddb003e07d4107c1cb1826371a0fac50303ea03b46e181751b9609641908dcf06be374421a8dd50a1237640778ddb0752083c25a82710f81083e0ba8dcb08ba37140768dc300ae0284012888f041e0df46838dc91a8a0a947b68dcc8753140c03485ef2352377a12cc50304b10d7e0768dc30a0605d46e5832304b303b46e180a101b21da40fac0ef1bb611746e2801f00d201e46eb84af0ad618f405a417581de376c078845d1b8a03b46e180a101b2007c0128069182612a46e380b5039603446c684c30a06167c2b58dd700f21aaa078c01f00d202dc3dd40ef804a05d46e58b3d02ea372c0fa80ed1b86076421a8dd50a1a11746e280f101de028406c802518022ffc51b87a11032096480f8079001a375c20a837d0bca3dc4130866506861baa12cc02506bd07d60ba8dcb004a07d412c835f86be197a12ccdd104b210d46ea80d901da370c0fa8a370f4220640ba8dcb03b2143422e8dc501de0284012901f001a10542f2860504c2377c647874d1181096621a8dd501b203b46e181f5146e1e8440c81751b96076428680a104b22e8480f425988ba37140788c0117fe46342f2865e83eb05d40fa8dca82eb03b46e18175064609646e84175886a37540ba8ddf0bde03b46e181d90a1a028406c865f14d6407a12cc5fd1b9a03b46e18321075105d60768dc303b210d46ea850d0142036412c81750c0b11746e28027004a18122fec0ed1b86076421a8dd50a1a028406c88af0bfa36340668dc70efa377c0ba802500f2375c349866305451df645780ed1b86076421a8dd50a1a028435ac5ef1f6217da349c45d1b8a10d46ea80ed1b8603641b8837d1ba20c8c51b877d180917f645780ed1b86076421a8dd50a1a11746e280a1004e009413885f70bde377c2fe860580f2375c25886630546063423945fd81da370c05081d9086a375428680d902e917de61691650829117621a8dd501da370c05080770f523734457845d1bb6127c61e445d8d2637443d4801f0f2e1ad42fb8ddf0bfa03b40b690b3086a375422e84991bae)) (q (ReplayFast.packedGroup 6 0x6643b5851e80d70c6c0038dc303ae001405b80cd1b1a01543ba8ff90f623f3c0038dc303ae001405b80cd1b1a015400f806901aa035c6e38dcd11de2fc46e291b71a2d017e1098d1a801b09c41ce4007800a035c0668d8d1b9a00346e584350f6a001c02f8dd50a42376c28b8dd9000a02dc06a8dc7039e16ac0fe405f9b9a00346e582c1019a363413880070a06017c3b88f9d1f5601ac12980130821017e0668d8d1b9a00346e58271000a02dc61b400d800e30045ff8131001a375428e85251fad003600381311b9a001405b80cd1b1a00343b8917d217d003600381311b9a140c00280b7019a36347ce800d02963d6489c8dd91b92375c8be81230bca104c83b84a11ba6377c3318a02801b3e7400381311b9a140c02f8ddb093e003416291c31bbd003600685e504c9003624f8f9d000a02dc0668d8d00aa105400680d50bfa1dd202fc005019a007c06a8bc6800f001405b80cd1b1a007c0348137000e37540118dcd00be372c19a8347067e373c14391a50ee2027c00280ad1821017e0038dd500d6008c6e682c1019a363413880071baa007c0348137162e001405b875c8047035c0024007885e007c0348137162e0c6c00280b7015a03346c68c0117fe035406b8dc702d6373419a833306720cbc6e58dd11f6609c416081cd0bca2172002c0051baa129c0348ce4800b007c03480050146008c02f8503162e04da002c0071b9601ac00282c1019a363413888af0eb901be25490a680d717bc037405f8046017c058849900d6375a058c005000e372c16080cd1b1a09c445785f70d6a01be2f6830d1bbd01ae0348fd28047102c00280071b960b040668d8d04e222bc0348dc30632373c01185e500d6377c18684ab0c361d7424f8ddb014201bc0588dd1158e16940ae8ebf204102c61388323175a1ef47d58f130ee20494001890880df14240ae8dd880d703346c68005000e372c1608271115e272a011c005000e372c16080cd1b1a09c445780550046377c2f784a1118e01aa011cdc3000a001c6e582c1019a36341388069061a17b4463907f110e22046eb8ddb0142435c60a8663004612fc5d5400780c2001445780cd1b1a01540348fd31bae01e40378dd5000e12641e6828b04fa0a1c1868dc91b9e377c7aa88db1eb20cd416285e51ba2370c0eb8ff480df01840348404800f018403480070f76376a016c47508b5001e24c807900c2001445780cd1b1a001c1868ddf058a00b45a491450bca00cc22e402d819a36340ed8dd101e201ba003c3cd000a22bc0668d8d00d202d42558ddf1a2a20643bd918e800b37340028ddd0862001c0028ddd1baa0c346ef802d1b9610ec6e983c9019a363421d8dd3006a128420780b1103209d43bd817a805b00b425a40b1a2521e22016cdd5000e00140168dcb019a36340698dc7017e125c0588055003e01a418687bf094a2df46ef8ddb1bae073c03c8ff920b63fcc80e876b1aea21f48cc8dc3041e04ca069c0b1019a363403483bb076a373c6e88275058e0c7460587bd17660c346ef87bf1bb61d340ed83a0805b09b416b8005000e125c6ee80cd1b1a3bfc016821f01a6371a10fc0cd1b1a02fc45f8258805b00146ee85fb1bbe17fc0038497016201a43df84a51bb6375c10f802c84db00147bf8ddc84b310ec6e9402d84b21dc43fd8f9d22de21f40168dc284b30f3412c8415102a3c4c5d9916f063617e48e2802d8bf200b41a082cb1ba109660668d8d0a1a370c12c8fff1b8d05ee4cf91cb1b9d001e3038dcb000a37741868ddf0bde29e2002c069000a001c6e580610b4e129c6ea85e901b2377a003c00500d217ac2f68ddf1f723752002c0cd1b1a00140308dcb04f22284002806300c2017c30d8893000e05ec388876082f7001403080cd1b1a372c13c805f1b8605ec44c8dce82f700141d88007819a36340308dcb04f2017c0038dd1058e0ea2002c0cd1b1a007c0348c0117fe001413c8285051a372c6e48dcf16f63d641098337066a125c19680071a36374c25388bf1ba900160bd8ddf00d200141368dca800b00140bd8ddf019a36340348b7b06a2375425284a91bae376c1e68d1510321dec1648f5916f23722164c0cd1b1a0f3468a88190ef61c4410f806c800b01a41648dcb0b4e3d546e4800514da03346c68033182e12946eb42c982f6377c034826d816a0b240668d8d00d2125c002875d14d900160668d8d000a001a10fc0cd1b1a007c6008bff000600d40198dd31b923d641098d1b06360cfc6b340cd819a377c02e806901a240da066c4471bba03342f48784819b111c6ee8433087a03346e5821f1b9209b4311421f886637540668dcb01a2017403484491b9a02d415784bd05b9033677f8433088e19fc02e801f0c26033402182130056170430787111eb1033633f84470866184c6ea84a11bba10f46e983c9081e3fcc068805b019a371c02e80691b92087c8b780b51b9a12f445786a904fe229c8e482c51ff1147e28f818e8bfb073c6e345f983b2076c8e345a780d2203a28fc3711809048e0918dc3066a0992091c771098637447e280ad18022ffc0eb826506360cdc19681230a06142484144c38662099222ecf551b9110d613888af12750ea66e181d7155d0d7e2dc85e0861b377418688b31bba17e46ea85e50a3e03446c6835f1b9a12ac35983a908ba10d46e582710582) (ReplayFast.packedGroup 6 0x1dfe1c18a30818f031c60d40ef8ad603ba3bec04d1e791dae05d88668ed307448c5476583ce02d23b0c6631e4d1d7636d907a8d23076c3a686908e3f19d45d346b5810e19ec44846af859a0032356c25f1eaa16f42ee46ab8cea09dc69c46a9895202ac2d24693871e421a20ac38f08291a3e088840109f91a16210870f09a2149a341c70919651a062558d4e819b0e34066466181ee068a32fc5d11eee17da32cc65917721a2c5df46598d061a1c5da463d977a2f143408bc28c630d8c7c6810f1e81188e07582fa870f0afc1c382a28c2f16e4303c3fd1689181635186668bff15fc27c45fd969641ba2fcc625211917de17183068beb132c7c78cf48bb3448c85245cf845a448c7a745a7a09e0d3a2cac6710bb9158e1c5836b06221b74393453d818a0582292c2e91641147e3368890896b0e8c1788c7c86bf19ac1af44958fee2ce222ec22f109a3d0c42d85d0865714d487843199e5e003213bc2150485061613b8318804312dc8df832b0daa00840f7845d230a0e3c25b9035030a30c47d383b121d63bcc52f432b83de11748c2832b07560614839432b80422b1c22e9185071e071481883a31fb612d43a28711092a1bac19580d7078914761f284488a2f1d444ea40638ea6275a030c71721cd00860f7845d230a12dc0108063206a16940c283ab00c21fe4356876480c30184280c6d506ca297a031c587113d00860f7903500c60184010838f03de06141d58365078a443482f8a8f05ae0a6a25ac4b7151e0a3435244958d5e2f4222ec57d20e5116e37382f505e63eb4717444985c627aa21ac3fd1fdd065630f88b0831f063c0ca81e90add10ae063809486ff03dc1bf441586ca3c12209c6452101103e1b48f92880b127c2d58505081a20d429e43f990221dcc206809d1ead0ebe14285cd00da36d41f6417582ea42a21d4c0dd01f90e8624d8d2e873b0154823435188321c4c26886f1080210b42158b070fd61f7452f8f4900550d1e1c68675210d064607181908683038c0ee8190867f031c19dc04701210ce6116862d12b50cde31389be86631d6458540af8e7e1d0c0578825062d0cbe27084df1df50cb63798b75199e1baa125c54b04950c762c68b9c84ef254c13b89328633254c499827504d23682186cc670bbd0b261648eab1d0e09ac6e042c9921636b41428e62851b1cb465a426d825a0bc4857426399be1f0a12cc3e50b9d087e1c58c9284370e2c59c804d0929083e1ca81c083eb0134021816683af0ba41b18a5e82f708b47d4413388423fda094c4a51ef504962578d4c82470e0c1df40ef83d240a2076c6db0dd20d32069c6ef17d1033616b83bc81630b8c1178c510556067c18340af87f2101c27b810681531bcc86e40a187f6140204fc3ff09fa1b945a240778cd60a647d68ad280d718fc46740699cd2295a02fc9671715008e37386d90695007e0719146801b0e3c1e0400b83ce4112004c4872121001e1c58494800b121c04a400180020c6c004916f1b9500060048dcb000e370c0668d8d001a000400280b7003e01a40118dcd058a0b0c6ef8dd1061a086c8c7800b15621dc2005c37d1ab2341c0cb857d19590026000895100090006002800901aa0002004c0231b9a03346c682710012372a000c001019a002c6eb805f1baa001c6e18d8d00d6372c07780ed1bbd002e0038dc3019a127424d800a80d701ac85f80cd1b1a008c6e68005016e45f43bc87d900463734035800100be375400280b704ca228c3008ddf0bb23772004c0231b9a00040668d8d001236c2035c001063601ac6e580071b8600140668d8d01aa035c6e3886f1b9901ae18d805f1baa028c0038dc3000a02dc0668d8d00ee372406b8dcd04fa01ac65f87950fb2086c2188ddd1dc6001406b8dcd01aa371c02f8dd50d52128c43f8ddb237a374203bc00500be37541098007019a097c3068ddf1d9a17d202fc0071b86001406684a1093e0354005cddf0142376a004c213019a363412f80231b9a0a2c6ee8fe70bf602bc6ea4001800a02a40668d8d003e30045ff80090002372c005807706620cec1a18dcf050e0a046e68dc90426017c0fa8dd280ef00140668d8d1eb2372413e839c8017027c005400d81aa0012005c0090002372c00580071b86001405b80cd1b1a01547e0800300661da46e4831b1eb1002e002801f00d230045ff807900ee375c6e2821b06fa35646838f71032e19bc2b283af195900060058009000e370c00280b70046373400087710eee1de405887b70fb2371c16981cb0f0d00060058005016e03346c68067013e000400640b19f8a001c6e18005003e0ecc1048dcf152e158a04fc005000e370c0e58594801b002c00280b7019a363402a812880170014066800d1b190026002839d001203346c6800b04fa09c40698dc90426372a005c005016e03346c680071b8637440eb800b0c2e372a005c009019a36340058033217d002e0038dc31ba2075c0668d8d00aa001405b8fc1001237440038dc30002002c04f8dc9042a034c05887711f5603c47ac8dca81e30c8c12840d3819a3634138825d1b9502c600280b7019a019c6c6409f8012001c6e18dd1019a363413e809f1b960c8c44d409fa2de00260048dd080d73f547c2917c801300141ce806b00ee3714004831b000e370c0eb8005019a363400f806901aa371c7ea82630f3e))) (q (q (ReplayFast.packedGroup 6 0x137e26f857681cf3284831857901ce2f548a481688c4f14ec313916c933b187c316882d0a762672583c029003a0902569c4ab0d6e13143d983c08c4f189c4cd49cd939a2b4a28bc51715992b863ac8b9095972b2c4da4acd959a1d445694913871e244a23ec47d16d12b6683184af0ae92b4e4e3862717492b363a889cd8c3e18b44e64acb8c4e2e0a307c201077d145e28b860f0d6e21161e18ab08c1f145c56585170c360d943888ab1040604b4307434b85d20d8459c9169069515d62698579108a038c2ba46ab871a1aaa565c3a71561017e3a8805e958f1bc4375873509f5017e3ac805e8c1f424c30784331a912ac625e84c50169172e2e58b22932f265c29c89988ecf1d9c4ff4aaf8b4a2ab60f485748a331b9428c860e95531cfc35f4a978d322bb2548c1ef0169145e46c862d0c52145a547c2f10746430c87d41238746048a539c3f30ed523663ab88d88feb0aa43fa8a7295130e9c05a4a858e7e13e253cc395011a160c0e1469b8d363f942568bf6917b0b840ca455f8de244621bbc455099e05cc1bb855e8e3f1c7c3788581071222f2484c2e3211d03260648094913f227c4844a6d913e3c2a3d9c89f0f65231644f88c489bf227c26f426d913e09b21b1c89f06c5230644f88c08b8b227c2e2477d913e1df23b5c89f0ed521c644f88708eff227c3bf4785913e1e12437c89f10dd1a0644f86808ecb227c3b24631913e18c21a8c89f06a101de44f8076861b227c186445b913e116a197c89f065d049644f812488bf227c22f40af913e02ba196c89f06590c6644f831894d7227c5564a57913e3f4a522c89f1a3528f644f8e7481b3227c06c4a37913e319a518c89f21ad288644f90ea943f227c8a549eb913e3e320c1c89f0305149644f852493a3227c56549cb913e2dd2083c89f020d270e44f8b06822f227c08b42f7913e0bda4b2c89f12c926be44f8fac935b227c6a74983913e35524bfc89f184d259e44f8c1292b7227c5634957913e3cba118c89f0461255644f8efa816b227c05a402b913e00aa471c89f1dd120ce44f8eea8ca7194c41948b781560b741e147199ec222dc42a44e3804a138a304c6eb113e18221fbc3f70bfd04561be8192820b227c08a810489ff096c38c431789fe0c5a464c28104ea397a45ec28d010d09ae7098d9504d6383a44fc89f11c61d64464489fa142239c464889f0eb622f2452c6211149238e89588e292a715e464c49518aae11aa27fc6e909fd24ee1ca808d0cf60afa499c0991ead24b67c2876884df09bc6cd47098e121c9a054c675015102c6425885520321f3c3f280b092431d644d6490b8eae145a463c6e70dba1b8c3749188851f15440898369051e333437483690716242c463490f9a2214f2486c75115bd231e3478f8d07e6231a485c2ed1999027e2a8809e92131bc450b84f30ef920862de82130bb9164e3a888208b17162c2c98a3c91eb1cf41e248b78f9e0aa2455c7511209206e3a889fa8b8318fc87345678ace12bc664434390362d4a136cc611df9017621e82130086111c02e813b028e3d541a188b680bb084c12f826d088e010c02e8f5908661702136c26d00e601747ac901309560f0c05a434d869a38e424d8e3a869b127c24c8e40868722ac174825c84db01cc2238433097a010c02e8f55069a236c7ac83430426170405a826d16d90d36109843d088e3d5445b825d0e220d32478c4e908090d8e3b584fc869b0ba41b1834c87db13a401e83ec91ab1d443ab8b12918b1cbc46248c79dd24572462c6eb09bf138426f48c18496136c86344df89be00aa45bc043048616dc8b848ab91560c4c3a08f94907f142441f48b38a6e22da2e0c711042641ac307824d048617041c886309157084c126824307220c4a141c283023d12c6258912681e7063427080f286f7079c1bd88f48b8f030414588ab17f5164e5258593146911f623e8b8a8b8b17142e3876a91632a1439047bb8de2287a029c0530f7522be0e781d91c41229e3c6897d114308ac11689dc913703fc0de48998a1244e2448c1bd038a15f45af488f9e2a1da2446c0311ffd19664c189870a7625fa31ec6590c792076560803512591f763ee881d227121c633c864510e2412c7d6487d8aa2028226ec53302c903962a5813102ca21f401284dd01ca092c6364887929614ec498438791e60e1a440c4290f8521c643885da8233009c00e811890fb04c40b2915f008204621e7c3cf0f8521d60b990e11e621982438cc670472178a437d04b187d157621888f086eb05cc266855d06e921b6510892101ee2b120bdc2e302f521ae4eb88678eaa26f242ec43908523afa42dc6dd0daa216a075c0eb063d216e37186e91b5521160c7857490871d6c58848258eb2206e3a88b54902f1d545b347f98d961c1c55b47f78b1a2e023b5c103022200aa35ac1c90ed51a0606a86808a3f147c35a424b8e1e092a3f7c1c9211505d601a817481e30b1c07847eb8182463a3eec4991d3d1a3e2a8868e8faf0ac452241218c1a04823e9c0b915c11f4601789c28f87151c84e47c1896244c23dfc505227d0f0e1b283c28f7b150c64547898cea1e223ddc57918c50cfe0d7833e8683069c1a047a98cd62b4a3d3c66918fd1e5e0f28f6e8f2b017487741838712060a3c6c2fd121d1e261c68d388f0f0bcc43541a58c9a06923c2c9550ccd) (ReplayFast.packedGroup 6 0x3dc36090bd0e41322e20980608aa708dc2a98c6d98da31fe11b8f1898db1bf40308aff18da1c844428f431ee642e2636c53b15fe191426285fb18361e2485c8c678ea227ec58589bf00fa08a46f844eb81ee13ac7b94c63849e08a403e8de898c30ebc0304b3b8c762cea445c6fd111623fa61fc2371749309e6138c3d86b630b61ae8552984f2e941ac8b48974b1d444be4b8583d202d20b3c16b02ce077c09b4a07854e37ea11bc237140e2ce438b8ad1170a439a568c75115a22df65ba835b16f92b4656887510eb22c2c3a88b790b861d6410f8369232a447c4fd822b17492b461b48ad11f252bfe30d908100bd2b4617690e68c271a543d3916f0a5e184a314c62d0c522752304c72d0c1117ee3228afe8af717ec8aa4393957e115456841bf8af606fa177c393193a042c1038369043e0bbc1e283bf11222eb60248bac982f115488a48cb8e0a093c31088cb1e21304e3ab8ada982309848299192926b24d45844b038eb22c0a607d0f3166108de1b482369817040457ec235133920b645989bd135214d44d046538eb226d44c88999105a194a4ceca37133924d629a8afc925f2524497853512692ffe22584a517fd210e4218b0898132ca41f28b0896b7432c67a4b3596b62cd429a8b8e93df27bc57b807d125d300e22a8c028be316c42f84b0f8d2a16fc5874c0787ca433412c4c05955632ba572cae515e1300636d86d907c12ffe06884c696e31284206441787ae105c30247f18fe22dc25fbc54307e62fc620c844a97d3441c5ecc75106612f4683885288fef119c5ec458d956a1d5454e431d8b1a0c743fb858916cd22d636e86e911692f1e1ed852c940f0da405e49cf96f221aa4d8c531027e149a143c287140d219e4d889ce8a1f143c30a42678ea2219a083cd9104ce364a057c0af020d2efe44883c097732adc3aa8a9e8d030f1434083bc976f240c0538fa11eba1f9a5dac4310c312c5e58b8d96976715645a145e98bd217ac2f68ec28bd33a442f48e9a93a7242c031c06313a52e661348da89413120c84b42878eae1d445044275850e0a0413a8e58965702fc0fe48338dca1b6c4194af58eb62a824d8c99308aa26c2579cec31d3617b47684a2d8d8a13ba515c63b1655272e2da868b2111101e3979000862f1d0c3a09022820f3d1c18b8407020d23a657a853915e514de29b8a2b0a7228b21c8c2930ed508de11b839111d20c441fa840313952e16322843495cf01348324ad9845a44924b5c9cb062124ae799845e8ca31a2c328485b817224aa28cc70f0a311fe637d87f88b87164c88244ff8c762e621d7c64512d504ce31d813286f3170c27f411583ce045219ec37910b503ae19e80ea806700cc1d7439d81820e7219cc35d0671284e06f8a12925700ec5734929818646ba335c66b1709116e322845a91af24ac29d8539125115d62ba846d0166235c56c420f821a16041074bb183de0eaa5d6c2b91a011a162a18684959705a4565831e92e71f9447f496f92e614ec4b74a3599d22e6229bc53b0a6e28d202fc71700be439a595c25d02652b2e0b580e102d11c7e398871e932b150c644496b87fe2bfa493c3950b02249c3708944924f19d47c348ad8c2622b43088429132911f61018c54866f249c23e4187965614ec4b5405f898a12f402f833710e2009c00c861b20960a8c05a89d1030e1dfa463c6d5118d172e85a85ca85db1b9c17682ef133b26bc5a24627a1da280c22542f9966e14ec5c840f385f203ca1bfc99d0e2e189c565433786fe0cda1bdc37b03ce235c1894acb905a2b2a5d5c6710dde3caa50dc12f049527ae550853b14fd07ae0f781eb0a510dfe02f8b0d06fe05f60438ea0820b08d44aa810502f9278e05580ad04120eac18c437f86fe017c586863708060fd41b48235126f0e2c4f5469189461a42455c10f139520ce5d888328e371b142ea42ff95520bfc34083c489e3154465c437f8c36017c8818637161a0f8c2018225047a084c099851706fe3d7c38d835b09e21d444ee44f189e21d444f844f191560b84278471b8ea2278a1bfc7171756286c1ad87510e3620a447f87e310620dfc4988f29126d0dfe1bf8f0e9437145c3a8871d0e3629fc48e837f143504ce387813297571d4438e871b11f625f41bf89a2974b01f46f544f18e3603dc27847bb8aea328233dc67b0f75243e2c0838f1e76043410381c5121e07025d0c76b11752e0e38b8f0e96ff1d445bec75915412de63a88b758eb226fa5a4c7511311045e1c58369074a27441058116968f0ef41df820312ad2cf60f6859e9637012402681c48a2f145c030482180522082542c5df0bc61b94542486f8cf221ba4cbc0ab05b92086013801d1ea619e441048dd963618bc459c8b3132d0eb61d687449077131c06a8d7b11ba35ec41d84c6870f412c2f19081070d18c66dd85430af218c42954afb8a7614dc57d48218c3626bc51b85da8a2f145c19bc7510eb20cdc5c8463183de1f52193c54b064d04b61b283a7025a0d2228bc5170ce23e541fa8b0d0c62208428b4b2b965614e458f492b9f5e24aa410c6711f2a100c25e8b0d0c36116c1b284c5164202d411e83a7025a20848cd4045808a059a591c10112a92c865908d968c630e2c11a86309643186c58bc8cf0d020332589c5bd0ed512361c6848d14192c462da855a94e715446508a731971)) (q (ReplayFast.packedGroup 6 0x169c39a8ac28e3b0b5c42246138e5e1e1a045c08b05dd02f60ca833105de17240ca833101170e3c0858369040e02f40458a4f0f450cc6198871d06621724314861305f10cc6613833090370eac1df44178836105a084c6d71e2d022e084808a86631c5c87384bf066201823b3c02921a90cc60ca85c906621bc42c082f911562f9416b834711c212ec3b3901516be26b41074331923a24843a88331103524862e48195123a0b5c17c84bb12422f941c782d7052a12f412189d1011201344d68bbe92430a5c4f1491d8b9222ae11f82f88d33103c455821e8c531c5c2d4c4bf21cd065603084bf0b9206545ec44eb8eaa26ea0cac195052318b45bc4195832a1d445be4263819a365c12ac1e11561065638b90e7032a18c412a8751051e08941b48f5911fe1c5c16b8b7515c216c41318b7f1e1e093c1f2829100ca0da448a843b1d1d01ae34a806a84ab06543a8828f04a9107e34c841f0b5109560ca8631160e444c6068b270e2e447c787807d06d237e20cac4eb032a187c46a805f0c622474581419589d6235431484eb0c62089412a82e106b20654581891d0eb23ea4582491d8d2a01ac11f425589d60952445c0b11ec118a62758751145113ae27586310c2718a411f44eb8ea224843a890b90c621c5c78c90e7047e08943ac871716fe26fc27582e1232e0d1c0ca8e190c262e42275c71716fe3c3c1f284eb111523fe31f8b168c2718fc30944ef87ca13ba3c3c6f109a61e1c539488b9ee63ddc12c463185f22de41ae888b05f2247461388ff00c10d46098871312e60d44318497394b23d3412f491d85f2247459c89319e320d745bc47478e8e24c24b7c22f00fa37c2498c97506b6285248ec2f9123a309a490cc3d12fa0d644c4491d8e2e2b42177cf3705dd232e2d888ca920b0d5c56c487b8c7e2c3a3fcc5030ff10fde26a83f68c631344318435186a21f0a1c3c679070d1a46165869090db07140718b5e8ecf021432844498df61c8217cc02305f21124314c7510c510cc6198876716e911262248751120a0be40118b7510da164c1168717123a0b8c7d48e1890db008c2c987678e2e1d648738e19232e241c55044498ea2241417c872d0cde1d9c4368297174e0cc61988b7508922472436c71721ce1d443b3890505f20a5c4368347123a2dd438b822d10f61d6485c81731e6924763ac8ade90db0cc44368b7508931c5c116844907ca3c3a436c2fd131e21b4562822d07ca403a484c6c518a9241e1b283a3019918a630d89cd00be18a434a88ce920b1c5c87382f91e3223fe3c48369043e0cfc6cb462f98624642314c6290c5d22f61b28122914339a42d247cf9ed6192a3c6c6bf0376110c27e46c584062ac217cc75106621d443b388a105f22ce436286f10a2e1c5c606875921ce1e341c785810e3e0a3456f8909172d1e36450876705f2145c3a88c0d0eb2252c03e878d10aa1f3c155478d8eb2252c38b90e70f1a33e45c8863f20ea319a450c2f911172ce478c46c586621b1440d878d0a2e2e0c3ac83e508922a0c56f46c590360cc43c685170e2e222c3628f0e911727c448283e501ee403a40dc75914951d9e01185928b4f1bc4268871302621f0c34785a70832270a17cc02305f2206c48e87668c5f2ebc31789c68ecf1d443b3862d16e91d9e3b3805f0c36294c4e38aa5045218bc47f8baf0fc21a54334878f120e1afa40dc91d16f2008c40d85930ea230343ac871714962c2c55088ff21ce465c3f08b970f1e1cb4334855f055601f44a5482f8cd2421c309481b923a2de401187510b2630345c1882f161629dc40d8a28905f0f943ac8dfd14962a844b988548d8b0f943ac8a4b129603dc80844eb8d8a13aa17cc2f900460a3c3a885930e2e1d645bf882917221e3445e46539c2246546f542f9923a008c566802305f2194a25dc38f0975194e51980230ca61d4438b875916fe20a444589fa85f320bc2c988a112de1d4417c878d19f122863a882f9114233e248ec717043e042c568482f8e2e21543f2875113d6315c414882f0b8524663e1860114bd245e09a85a686c713442a38362853f021c14f42a1871e0d947dd40238542008c38b83a712272ac487345e7a1f63bfc2f3490b8ea2061a443c5e108821772011c71700462c3487340238e2e0a841b290e71e0e401c12f80228f770d9406646fd86ca008a2bac7bb194232e41e885748ca31604489453d8b020e3c1b2810d040e07040e287970a79179e86083488b6b0e8c1514553871e101a150c6510bce221c2da88870aa6401c04382a08307100c1fa81828b6b2c342da46518ca21bf41d7890a8dfb1944485891905c2245c44386510dfa2c343ac8921133226e44c889b7099a300a48cc651187d245e32885530afa1cbc5d5890a910f1944209890a90cb03fc0b1465180c22c3432884130b69206e29d888a8ca31bbc2a984130ce20e3c203909f18fe2bfc3228e170eb2206c3a88229160239fa2dac6452072233a2a9c5b5169216d42a98237185916d62a9835b046e0d645d2455398c2154c2da875114fd16d603085b50aa6318463f8061161a401c130875120ea268c57c893113e2318c59b455380c2154c2dac789098a306c2fd45538b6a14ec2a98c6100c22bfc3a8864520ea319c44345b59916154c6368061161a2bfc3608919122e16d437c8721110a2194328891c8d83) (q (ReplayFast.packedGroup 6 0x116a2d3c1051e0d159e11f8cf1065f0cbc4b44485963608f2197c32f138221044ed445b88b602d2091c12321cd116e10588bc87870e8c1b3c3650bcd0cbe4e289c113f90cb617c886682471c341b381231e7d0ace114879a84eb19140794217847208cc01541f191ae24ba093c93515ed03ce33883c30f5212947f080f3024e1c4433882750785049e3d4908100a21bbc2dc845b065903ce33883c30f5210e421484a51fc20acc0939117094a19c41e185b921021ea47f083d100a2049c10b80f31a221ea484080510b721bbc3bf81f1065b08544624217865e0cb20f8c2170c4503ce33883c30f52049c84084a51fc20f440f88485147a03cc2588d450d7d121610a908083e301441e885b90e5a1bbc50b8189842a00aa093c67107861ea484082b31eb208542149041087212947f08a3d03122ac4093852903e242cc38a814f0e5506260c48ab088c7127c24243c3a12e280c4b642b3956212943d48fe10ad6420424485b90e5a159c37781e303da166c21e8439056622a434a83c311ce1c547868a3d142e058a159c7a92102014439686710dde1aec1598f25219241e411e441b968a16ec2dc9096866f016c03c84991ff109a61348a3e837b106c4634183897e02f46848183008a169c17c4183817a011448e4105897e04120bfc31d017a05f6231833716b104160829065009a012469e817d037a05fc558417d84022ac2082c645042a05f43d4805107ea321426284bd1a7a060c55889ad020a08f22ebc4cb19a509662d983e504b241b430d8225119e1e2433f807b18f631dc23f453d8456261a292cd45055e1c0c11f448581820b048bc44839f8a3e74286849f13b240b2231c3370fe10c56241848485d3238c27e42d9896e0b62136ce91093e3a5a096c12d009a08d424a8524825b0ba43798315062608d411d8737092a09b2022c463025a14f4022823b18160a04873453d967204b2231c12d06aa0ba4640437988c626ba126c97f057d04b6096824d06aa0de43228b16892b1bbc37286df0b7612521bcc24d06f2439a24ac7131386245c015446384be096a209c6790b7a08cc2f0424d849a1c74096425b8e26222a0b6cfc7085605b2096c8e9008a104c26284bd161a18dc5a589af016a096c09644138ce21914356824a84eb09d420944618ce21914888809f212a2c4a022c281008a170a1bcc64719490d46256878484df09bc4648b988553253c52980f716650936022824198321d543ad8bae808b23a4022821b16720ba42e4835505521c4431f88ff0696090412683792242131454b42a9808a23a459c82759eaa092e0968ab083af086c125849482db46540b540ed9f9a175a022c275008a20a2058c4551cf901160588207117a075c13a804506aa03b405881d704ea01141aa90e705421054590816d059a0e5c420910f06a23c3c70c85b305521fd457842a98eaa2b745a982e305521c042658b4e816302c41aa83a3070609d48738425897a2d1a058c35503ae09d402280b101db10943aa861b137a18840768b8e884b186c07681a28513186c076861c816309d4022861b06aa1e1c21281d704ea0114420911f221e386405889bd173a2b7414482e305521f1c80c886106e61d2463d40b19c32443c420875513ae2bc45b3828901620aa469987c90f8e0f8c3ef8f390bee1fcc07b8b8109e23c3a212c275008a075c30d83550f0e0d4630d90e711c2068c3aa89bd0c422e3a0d1c9d70c422ef2022c275105223a413a81d706aa011410382a1082e365c45e82db12ae2104166910f0e323864334860e82db0a8416d8207117a365c1c78581021a194429e81c10ce6135c7708654808b23a413a81d706aa1c741a889f9129226f4420804521f60e8c1c188bd02da179c1de81f3059a0aa43e487cd10921eb46fe81a30cc20f8c07a8953165101164fc894910822b742128e19008a3c3c07b865f0b62118a022c9f912922b742128e19008a27e44a48add084a38645ce884116a61c042a8846108c7184c5c7446185c616c4669865f099e03d4650889686a3210488f875506a2386c07b8463096a43ec45e8b6702da07cc2308cf488c7118c42286138c7e23821a8d10f223e172411f83510cae0e8c1c188bd220e179c1de842b210e1ae44b743518eaa21042e4823f08c6184c022c04511c20d42309c7550aa224643098ca101ea211248cc75515e2447c44b831d0b3a05cc7408e470b5e064c1018e5089af3bc426b45e78bce1c4454748e984ea439a470c7111de627b2140c5551e7d09ee47084ea84eb0d543868f9084df23246cf426984d209d41378d9884d309ec13482811b4923863ad88c18ea626fa422caf1108a2ef2445c2f521a519b656d875315bd16d615f82150b69183e53584a5226d119623283f320c1118e5058bc312c229942128af0882f0e3c1d3860e87c319b420b846307c11096117888a82470bc41d18425024521162d8865e8d2729248568a2e88472c541f28b4083af24c421185c9167245a40eb80070a2e18a411280f5051e1a4a3d1cafb11d11a4e3a887170eb23c3c5aa8b0b09da0f947c5453d840e22f434989f50a79092e098824b1182096c3ae4787962e439a2d3c2b50ca1146610183be89d713ac4ea40ed8262108412590d109b203b4839851888470d541318060808b04c42a387c30b4e246421182f313860d8c3b580448b4f) (ReplayFast.packedGroup 6 0x23cc789817183560522079cda71d223a54715850902e200841e884a50812131c07982cf03c205a2073c43b009e004401080e709020f4425284c708122bb407940e78272394c2148e91087a369c21c8e951d2607c40f283d3033206ac0738df31d2e03ac1f3c4a91d510f4e0f288f31be60f4c07541f19d26004421d81391ca610a4748843d1b4e10e474a8e4907ce23cc6f980eb033a140c28281f11d2e329460243e7804204e472984291d223a4c21e8da708723a540cc80e706833a5c254833f83da02d2073c50501ce42a20c5c1511ca505c624784811be603ac74940e79ea244e2071c7691c5500460738e8f01c63a4c1e5801109ca00842a88e95021a0cec6f9803b08ee0fa4403880d1f3a1dec3e98da7086604ec74888991c55038e88e80110042129426380e709ca14cc65c846b199214bc1e384f91d2205c4281850901c638aa0b8c1bb1be63a447478171088e1acc6d38e9b0fa612843b88f9d158105c63a18e910a66112c0a68e53080a3a5c89d83be81cf13d4279843d02e2168425282cf067e0604831818b01cd0cfe0f18aaa859f008405a417188763a6421e8da7002200842148e9109ea3a5427b84f3009e139474981711d2e12a426382cf0a0616745568ef4859f33ec67e913901d620646f9877b1b161fac35d8e8882e30f34282840501d6394c19f8df281d320d429f40118aa203a474883fb094e0fdc2bf80211d1e17fc65c86db0dca13443938433084e10c46d38985115a004478d8a9b1d2e29040bf40118db61c9c2688e2b0eba05c40088e5282e33c240bf8e9681d3154474a847509ca03a472981711d1e17fc65c83c909a2101474b84b90b3e071c0f781e903da0d247248e2b01be142408f87990f42202441c83e7017a14fa0b8c0e91ca6154474a84e5091e12046f98e93079a05c409d8da701d6101428185e11d2d05c62408e9301d2394c2a88e9508ea13947158509079a101489c87dd1d2e20542ab84a90b463c4c0f481498ed23922074c5511d2a03a424784811be63a4c0a681391b4e38ac28480eb92ee1f4a074ce951d1e17fc65c84d11e120d0409c8e971c9238ac283888f0f7d038e09c8e53080a2cf474b40119d2a11d42728035133e1dc43b98fc510120fa400888730a0e167474b40d1829a394a05bc7ef1c9102ae0a48e2a804302dc06580d11be6369c0178f5701d23a6c06580d51ca602ac0e781cd0392072c74b8e8d1c9238ac0108ef681571ddc3db80d51ca6032c6f980b701560b3c70a40ab81d63a543b990090ee23e740748e9b01a2369c0658df3005e035472980d71d1202dc055840d0a223a4429184750aba10ec74787bf1d2e038c03f81710a35038e0cc819d1c92038c81e455d8cc6189a291c8690106146e15287611cb514461eb80e91d361304258440d8ee640240688da7019637cc06b8e891d261034748843108522454747847717de272404182a50b9212765738e5a881b03ac74a87711f3a02ac89c83d38a060df62828ef51d2d0d162d58e9681d702dc0658df301aa394c0748e9b04320d1470a842f01d50d163bb87b7059f06840fb4219839e07340e58e971d1a38ac289872881d73a443bb87b70ee23f140748e9b01a2369c02a80d51ca6032c6f980d71d1202dc075849904da3a4c10c85030a2638ac3b488fd1c9108660778ba91c9103ae3b88f9d00ea24a474680eb0a061ca474b8483027e38aa075c40d158244e41e38e8f1d26120425840e981a2369c0658df3005e02dc7ab82191d2212840758e9701ae3a2416280d11b4e01540658df300ea035472980b70ee203a43ba81c91c91086610c8e9501d63a5c28886a881d7035472981cf019637cc0688da70946035c74482191d2a03ac74780551fbe3e645fd84431d31086606b8e89058a03446d38055019637cc017807501aa394c05b899f0ee2086474b84a3039e1dd210cc0b701ae03440658df301aa394c0758e8f1b4e00bc4cf82190ee640247cc80551d1203a4724819d0392216c03f83a91fbe3a4c1528e1509423c9c0268e910cca19742ae906481d31dcc804877101d63a3c06b8e89058a03446d38055019637cc017807501aa394c05b82cf12521dd474681cb1c5603a41a284771d2615ac1be8796868b02040cc8d58859f1274749856b1e3908663bc87d91d120b1410c40eb81ae3a2416280d11b4e01540658df3005e01d406a8e53016e33ec67e84291d22128421c899f0ee21de47ce89290eea1f6474681cf0392072c74b8e491c5603ac10cce5b054e09a416740eb81a203540b580e901d6140c291851b081a0f1c3be40eb81d2034406a80ab154e03ac1a28a4507a60864786889f0ad2138a34bcc4d18961d12330c04506621d1a2dac5b507790dae1b58fa28bc307b477a43fd808a1ff2119c72d0e620ff411982a287fb1b8c36f86d70dc20ff42f0465f8fb6406462846558baa20c45164623977a1d545c7454d86d615322f0c6ef0bc21ccc375460f8e0a1bfc55b40ed81ee03b22fbc35d141d179e1ab835b14710d664d4835912e1119e2b5915a88b712a454843b99a5600a41dc4415946e19da1b3c5030633155c2ce4299810e048e87d83a30706048c14c831906ce0b6c3d988bc86cf287c1e0431995060a641d1846706cd082618c820901690a661d184150532048c3d3825f07461bf4091866921f6199c34b83c30316))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc42818cc30a423f1407140159d32000c2528021098e00b46f9801f0332013c74780d11d220f2400a8e9502aa369c3e988770ee20a947ce8d151d361adc7448041854e041472d4015809e3a3c001801f094a0084263802d01a23a441e48e99033214cc225872b027638ac28481cb002a14a447e8e490ed21e643d087a51032461c68a85571d36198c64b4015802204ec71581cb1d221424020804f1d1e0f2402d802d1be602ec01d8075003e000c416810b01fe02a4073801501be3924077808281cf0834113899d0486396a068cdf3033210bc2198e951b4e1f4c0ba87771d2e1edc7e58e490b5e1ad2054c5370d2500b600f8003094a039a00fc0030042007c243833a803f000c0278e8f003e369c0aa8447086604ec74a8e991d2238ac284814d1ca600b472d85cd015212fc2fd872b0c6216bc5c440a99cb617341e48df30076129401084c708ea0fac4038f9d1a2a104474d85e5182900b600f8da7004200442198e9102aa3a5409d8e2b0a12111c74c8041000612940278cfb19fa00b426380a901a223743958b630c5618945ab898516690346395882c8153152475f8677051218744498833125500b600f8da708663a440aa8e950042004409d8e2b0a12013c74783c9088e3a6400186a70e5600b4416852911fa39243b4879f0f421f6440c8d151d36256c35b8e8d1d1221fc068402d803e369c09d8e2b029a394c6f980bb0866055474a802d0107072c7488e9700af120c2d5898c805b007c6d3814d1ca60554223872b08663a540088e99008237cc00184a5009e33f401687a920820b3c1bf862303d21884724819d129900b625f909f212e15840148027023202a44ce8b06803f37cc03a8003094a013c747802100aa1f4c05c87711f323e7400f844308623a5474887bf07923a5c016808300ae131c35e86b31d123a6c16284a11ff22b040e383e6810702e403280211cb609a435e84c708ea21a41158dbe805b007c6f987d30ef21f643b990090006129401080831cb6040426384750059040635386bd0d663a2474d82c51ff5020e0278e8f08623a441e487d30ee23e742218e9500061294008802100ae131c32486b3105a3a6c2818b7080af000c0088cfb19fa11d443482a50bfa0c3c18a401f9be6000c252804f1d1e015c09b801f009e000c25280110042020c25f841b02022f9209bc02700ca000c252804f122a061409b84bf0836149423641378006129400880210107131c23a8869054a04042fe40579d3237cc3e987711f3a019400184a50022008402b8915030a41bc04184c708ea21a415282dc81070134001804f1d1e12fc20d86b71d362d8474883d70462419202bcdf3000612940278e8f0022008400f804d20de015c2e4808310d20a948324083894a11d41f284c711da01f458b896280af3a643e98773101202e4747803b094a008402b8475098e1a9c20d8b2f0c69015e6df83ef078e0f244aa8e91136a10bc74a85350a76269c2a489c4803f3a646f987d30ee640240108e5b0b9a007c23a84bf005b21a404182a51d12265c05a401f898e18c435386348007000c00f813f1d29007e0278e8f000604ec6d38035003e00b46f98057133e03cc0d78e5280af00b46f98021000604ec6d3804f1d1e3a4c1e587710eee20143db805703da077c0f28e971ca6392485483a1033211d419d40578ee620240168df3003e3a640108011000604ec027853308963a3c6d380351d260f2c67d8cfd026e0cec02b84751202396a09bc01f000604ec02785330896129c0168df301cf011c24981bb19f633f40dc4057827603847b28b250b2208c4185891508320f6c416870d026d00b600f8e99000604ec0278da71d1e3a4c1e580b908ee21a46df82a50b92173424e401f800604ec6d3804f1d1e3a4c1e584311d22126400f8df30fa611dc07587710a0614144028e9708b212a40f69042803f013c7478021000604ec6d3801f033206bc72981750681007e74984311d2212640278e8f0042000c09d8da7006a0f2c09c833b1ca611d44cf87711f3a20143df8ac108b20d9c74b40039d26013c74780211c56000c2218431088e3a547488da70a1200d407380eb227237cc40a881906763c4c3bd84750ed2267c3ee8e491ca6155c0ee801e800738ac749802d00063a52016c04f1d1e05542178da71d22126401680eb227220746f98815122a061478981710b2100b62178e9102aa369c02b804f1d1e140c2868e97005a06640c5811f806a4602016c4a9085e3a4424c804f1d1e05546d380351d320f2c03c802101e61dc47ce880522ee17942f487291d1a054472989291d122f7435b864d005a131a001ce2b0a66000c28185070a123a5c74884a90866429c0b440039c563a4c0278e8f03e210cc7489139102220548048f130ed239240018199034e06ac7298df3007602ec813400388663a4489c88151e261da4724804f1d1e053472981cb169a047c18d8003032211d423b8be11be5064689c8815106e2044404804f1d1e0f2c3ee83eb0aae06540c8854103d20d120f8c5331c563a4c0278e8f0042369c2258035094e039c07987711f8a1da472487b302d103ce6d3806d0fa624540c285911be5039e0278e8f006a066442d8df3035e06ac7298e49125a267a027c011009e10e421e842908763a546d38e9101ce38ac28480f31d2603ac89c8df3102a) (ReplayFast.packedGroup 6 0x14142418e951c56110c01d80411d323a2406c85e88107000c70a8021085e129c74a91411c5602d4020c0151d2607948a780b6807f026c01f8da70006385400f8e8f007a0054749801109363d5c3b887771f3a20dc5608e91085e3a542d58d22807f0054749801f1d1e0f2c00880031c2a10cc2228e9111e23a5201dc02105860b147468a9b1d3500b678987770136000c70a801f1d1e00f47ab401f803e00fc00881cf000638542d5802d006200ea01fc0031c2a06640d0804080230054749801109323a4401f807588523a3a01fce970106005474980111d2a000c70a803f1b4e00c44cf87731012125c01084e907960fa422787ef170a392201fc0151d26004424c80748023004474d80831d2e07cc001802114da07b40b2401181263a3416581cd002a3a4c03c80031c2a00446d38055006202fc7b3899e802300440498e8d0596073400a8e9300f202e46d3803f00b601d201fc0151d2601e40418e9501263a340e682cb0172369c01f80bb018637cc74484471d3203444038f9d16c201d2068c0151d260f2c0018e1509d200f41f683e90b9a11d45d68e5a807f00547498079039a0b2c05c8da70796000c70a84e9007a3fe4615880b0f620fa423a84771be600fc5f0819901a2356c74440b980aa02fc7b3804e8157037472440939d2e07bc01084a90169020e74b8439000638540108e8f095211146d380b503d207b47248e2b0336047a01bcaaf0b390056041842f017237cc0558e53000638540d080931d1e00f404180ff08ea00dc00a8da68173121c0558e53010610bc07f40ab810612942178e9101263a3c0018e150042049450f84511d2e09b47248e2b0a1a03748168099a3061e82049c439010702640558083085a3a3a041c0b9033202ac1eb84ad01c639240498e9703aa000c70a80dd010637cc74a87cb0f2607ec0bc8557090e11aa05cc0831be6026401f8021206502ae0418df3013200fc010903301263a5c74a8e910132000c70a80e31c9203740cc80ab002102660498e97010637cc74a844d004233ec67e8da7020a030405f8e891ca61294243810b175a3a4404c81b7036a1aec26340998a0a000c70a88f30c623a3c27480e90f7d024e0418df3090e12bc0018e1501c6392406e80831be63a5401081011d1e02e404a8093018a066400e8da70f960ea423587930132155c53d40b98006385425780e31c92020c6f980210172007401f846b1b4e155c3f781251ca502e60808e8f095e000c70a80e31c9203740418df31d2a008404881990f961e4c0fd80b91ca606dc08c846f0aae05e404c81d101fa03ba08cc39519f61bda080c0831be6008467d8ee10912458c60d83950ded03be71581411b4d038e0418df3089a008467d8cfd094a121c0718e9702021594077819917c2024483a8da7020a007406080bf08da3a24729866f136503be080856d0042020c6f980e31d2e121c74a80ef030207745f088f31ca6369c0ba8e8e820300840418df301c63a5c24384a51d2a000c70a912f091614bc23581a91d1e3a441e388f11ca5038e243856b03d2119c0948027003a065c14b80928107020c72981371d2e02e674a80e303da03ba041ce95000638540808da701721f4c08c8e49033e0ea404180e71d1d04660808da71d2a1f4c3bb8837089a046474b80031c2a15ac2d08f091d1e140c27488f6820310cc74a843d088e3a3c74c81011d22000c70a80210a1204fc74b81e3029241dc53685e8829313a448f8814827f450478a87be826f113408c80031c2a3a5405d81cf034216ac0fc843d0f6a3a3c7f987bf00e904666d380b90209042e74a80031c2a121c4f9852f194210a421884331d1e3a643d48da709d203047448bad1cb6250c2e6899a820b041474940b7800638540ef81e5016e394a082ce95000638546d380311eae1dc47e291411c561294001816b00421142080c1411c55020e0018e15033e03743b881fb02f200840ea81d31d2e3a3425789ac806f121c01b8df30f021e0c7e787b7020239242198082820302ec0018e15034207240fb40838006385404181e90ad6182c281851321f238aa041ce91000638540108e97039e020c6b8810a81ff03fc2228da681ff03fc74880031c2a008408087710eee3e743db8105033206846f9912f0ad63a5c241810b9c56079452b4105894a008421c8e8f098e110c74c8b611d361adc10c80d11d11040605f8003183e385207fc0031c2a11146d38031017e24fc2228da7017e000c70a8e490392066c0fb40378006385423a8487006e37ca077c02114ad039e2ab85a081c707cc00184dc81a3030c0fb40ab8f7e31643e540838a0a14340558e9481031f9c318407588663a42027c035133d01064798df2807702fc49f81f8805b10f46d3401f88723a52008c43d1d1d000e67d8cfd009e3a3c001801f0332004423a84871be600ec00a8da702aa10cc09d8e951d2238ac284802d01021e047e787691c9206b418a402d803e066400884750006121c6f9804f1d1e00ec00a8da708663a440aa8e95027638ac284809d01762b047298815034e3c4c0a440158fa602e45714011803e066400184a50042131c0168df30022111c35e8da71d1221dc15280408023000c0168df3003e013c00880151ca6069c0d981b102a205342528021098e1cac74a8cfd19f61aec7248da7089624543e9852f105a)) (q (ReplayFast.packedGroup 6 0x21f404040f38a6631742c08365071e03ca0c8c3a30322021c32882b122a5064665083c283170a3c485410784d6041c13e82711c1906166a2870320d10536127814c8303190c02f8f6082f318048294175808a17dc543417385c20c920b8c0fb010d05a63aa80ea82b716c4482822d0c423e0a0a6cc11000505263a182fe827f1354232413791aa210a002c0cb000900561b4801482670d9425a40938d9e428c39987370e6a335c24282b90f8a079c39786390486024c396900c825b1cfc3c641258e5e2eda090c4db178d047e11d8afc82330dbc782410b93ee2a7a069c46105ae13140694105840628c2069c0d309760412069c8cf09562c5c54d83b30d4a1cb43d4848d087a034c438843910c9041625f80d385ae233c1c382390956412c1c68d6310e2009c05a8fdd0962080c0698c550b0a116c3b284de820342dc07fd0db11ce291a07ec1730cbe279207dc5b90b4d03ae4868add01fe2b5407e8adb01f629a40778a1d13160d5c1168a010c8203ac56b80f50bb103fe4868ea515b903f607e8a01184103f63248c2081f703ec6108649194903ee609828115b903ce10384d7038103be61080ef1d4a2b52077c36b15ae1534564898b0b62188414080f30042132c07580ef01ea301c55c40f395ae16c44738adb14d2262c075828f01ea28741ab85ce81df12fc33640eb8aaa0dbc4c58f3f19661a0c53486dd15ae32041278a1d01d30d5c071c2650005037635b8ace81a316e488840c3824602f205cc959127a115449240b79dde1772055c6430d16299204dc6fb1161024e15b823301a5020e1c98aea80f30e948014077914e271c4ff822914a501d64888959129a246c8cb88f880df0cbc66c4063865e39c202dc0451771004600f8235002226bc5f8895480930e5c3574041808a0cc200ec029003a091201dc63b00ed00be18f8164804b09947304021a1be239c78740138042096c00f8011008a1ff4099812d0026208410b821506f21ea47934013807600440228db70ffa0084099801f025a000c18d85c9042a29741bc8dff0f523aec01787d120d227243b887731d5e3b247d588090582095c128801307d611d420d90ed182a009201dc1310042011400889150ffa04cc00f812d04b61c4c802834f069221bc179823d076a01340b040218dde00842db801f042628ac00880450ffa29c44c284ff135e3e5431b8741095620ea010cf55003f004400f8f07161a008401d9051030900ee01d8021003e3c1c2fd8011008222e419a885c8083007c78385fb080628dc00f8b0d1e0e1b9436f86ef231a1b9c01d86d9026a0ec41a9403b8022008400f8f070b7a2c3413088b905ae420414e4021886a008c391886a803f1c8c21a802300c6420451a843500464204391863d2102004400f88b900420994090869f096e434200fd081003e00444cb8a230d3e203c1644021804200ec6e0827d1d0d00ee145827f1b45008675c8db3050a39aa00fc723086a004482590cf0b6e097c011908100c618f434e82c8802310f400885df003e152c0a38020803f1c8c01d8011087a178c3a085df0dce0c4437780450db22cec36f86e5228610d47fe80c50046188c02090810a9601c4186812b1d7e43b434e801e807701c42a580110076177c18686d9025610cc8ab403b8e46004421a8023009204cc311803b00824204216869d004901260088071087a177c59d85bd092a0982020c0110bf63c1c2168403087e3afc0958a36807f29244de8357153d004601f8011008628dc21e8e2e807f10f42a58011008628dc20a886f086600fc4aa8bff1f9100fe0218a5a80671be4307401f8c7a007a012cec115e5004621e812b004a152c0088043002a45c4010c4331d7d007e031801f0c4a298200fceab1db63824772824f08ee29d200ac027004a24da008c54b086600940958ebf06d245c2001c01f00ea00fc74a80031c2a00ec6d38031003e004472980151d2633ec67e83cb09d2129c2188e990066396c01087730fa603cc6f9804909260f52010c0031c2a00fc74a84e90076369c00a8e930796007c01884311d3200cc72d80111ca600844048f8107d211d423b8df30fce06640d480ab0f9500fe217801e807710cc00fc0111ca6007c0a08da700063854018803f033200ec00a8e931d220f3402d80111ca601e467d8cfd01d644e41fc8df310323e040d4877b1c9201b460f80dd01821d7c07d8e89044e0f5472d8049057900fe01d80111ca6007c00a8e931d220f340018e15004205046d3814500623a540758df322720fe4479881510123a3c41b913309d211d4040853e80770044729801f03be3a44281803b06fa3a5201dc0111ca6051400fce910022394c715801f007614240ad8e94807738ac00a8e931d2200ec89c403d896e1a9201dc0031c2a205478981ff0ed2234c18d8e4918623a3200fce2b1d22005474980031c2a369c018803b003e44e201dce2b1d22140c2868e97002201bc729402d807a2b0400fc81510323c4c3bd89331ae1004600881cf002a3a4c0018e15003e3a3c01e802d007611142178da71d2202fc7ab8f99066d00ee74a80151d2601e400f8e8f0022126c0e7802d0172369c0018e1509d20f2c21984051d2100b6008803f005a369c21984451d22141474a402d807e026c0018e15003e3a3c01e80151d26004424d802d1eae1dc40418e91117e) (ReplayFast.packedGroup 6 0x1d64787890d0a3a2c2a08ac7590ea206640ca8517008a26fc08a8b971ec6214444481210232062c2248b5482431d643a889bf0332065428b8115172e3d8c42a87e50b661c5c8738045054a1724080823f183a0ce431880eb01ee195c787411986c2075a08ac7590ea226fc1158199032a145c02280c301d604545c886f91e22215442887e511124134390810106c2075c1478186822b1c5c06190e70332065415286128207003410440c7842a0afa015c7ed071a1344347802b1b762654278915d0e7e031c84f810302320d8c20982770229046639f838d0832059c3b3811583760afa081c1030842107406387ed086235ec5ee88ce82071fb42a1802b132a13c4063909f020613443478111071a0454097813d027204ec22586bd1af612a440d89b11802069a08ac7ed0a8614a425482d71af5031e0158995052a031c06884d122ba17141b18cab1b761a3c16b86ab0cc604b2063c02b132a0e342e284f10a8604441b18419027e031c1af82af0232053c09e8bd10781031e01585430fda10644ca84d10b8a32ac5ff802f018e04f43e740c7805613448ae8767005623ac4ca810309a2457409085430fda0444378835f052e171414a836305f621e420c8cab0c962ffa015c189018e04941f984d10d1e3cec2a181110af213dc01581e1052e0eaa015c295022a00ac095816321660642063c543005e031c0d4418987e6134434788bb020600ac14a8124818f049433783f309a21a3c79d81210fda0e3437880c7033e22ec4d9810303120afa0cfc20b04063cec09283f309a21a3c2a1857909ee0a5c14a80b5032600ac20e812b216614b2092cf3b0a861fb40cf8125005e439c3c480c718a906a662a90e6834f0a4c015419f8a86044421481eb07560fcc2a1842903d6067c1f98390833f1344347811118620cf41d582931f6a00aa092c3ff09a21a3c14782768243150c3f68111071a1344398872d0e661b5c36f86e30e5e1cd45638dbb07e6240c05390151eba3cec5d0812506760afc3b6916f02410496396872f1206029c398812504260eac090c7ff085a07aa088c7c30852151c09881110e2613443788c8909f21cd409082210ed504d633a90e682230bcc17882a3026a0bcc17a8111033e00ac1eb87c2833f067c1c686f1034e13dc37b41a7826a1b9c08882f305ea32ac01541118222067e0cf84011329067e09a82f305ea00ac1e78994832f0c040804135832e1c4c26886f1132a04d42008608832f1cb42e28f44832310b421f9156826b04d4389854b0852455a0b3c5bb1f910036100800c82cb078c53641378d961fe45b3410d9bea363c1388df681fb36e474e82711d6103ce4e88380805f0dbc01740ef845a0f9418287e10fc6214432a40e38c5e0afa050cb270d8500be395864901e6158c07182250e56191c050810d005e3c0c07789c7214a214c418828f026d03be07e80e301e6158c112872b0c8e0e2c39386dd06263cfc050810d005e186c36c86db1e0605945c58b55154216c4852884b10ae0a3c11880210bf2132c5cb8c0701de2c2a0b2c75b014104de4d589bf19ea268a07ec0f30ac60e2c39386dd06261cac3238ae681df0fc41f040e38ea6028607e810d005e1cac30d80e30ac60a3c05082250b6203bc3aa8b3f16b61742077c0e30ac6089405084eb01de0434395861b1e7e2e4c5cd8a9d139633bc7b040e381c6298c3aa810081df028407785c90e0603ce07190d881df038c077856321b103be07780a181421cac3238b868143038c3958a4d0c8e0282077c0e301de0a3c0798a6281df04342d8872701fa00bc37a8f3f026e038c080810d044a1c9c07e872b0c361bd479f8a9d21be03bc26582e519a504de3aa8ab515de2cfc17285f481fb3c0c07e8b6481c704343848f3f01c611ec0b280e3026d059607484ea826f3cfc23d858c81c73cfc071875315e904661c682971a8a0f145cf83bc81c71d6c353810d0e123cfc08c80e304f504661ab88c0821b1c24395810d17221d6c3248bba821b1d543a98649171903fe14b8bb0805f11ec017870901fe2e443ad8bba81ff00bc38487530eaa2e3207ec75516a100be017802101fe3cfc38487270db603d41328f031942167427e810d01fa1b74640872b06ae162c323844102ce2f94137410d81fa1c2479f82650006093c07fc47b04f5038e12780e2805f11ec08680f701fe03f407a8119005e23ea08cc7091e7e03a2086c72b0c921c9c36e80f519024362074c24f01d103fe3a980ff01ee11ec07a802f0eaa251a07fc7270dba03d464080f281fb3cfc23d80fd0eaa19f207ec72b0c923cfc57a8ab4805f0e3c7818f3f0232081c56583c502ca00bc0678d110032226c16e8a791ab503ce3aa80fe805f3cfc01783be814345ec3248240813f256c1e040819216020405e8593104a14e43ab875108c22e6a040c7510eae1d6404084bf1735020638b8e1903161d640808045010203d40868631044a0c243f0885100be3d8404f875903160404022808101ea0434318822506121f84428805f1ec21d5c299857501d60284230894101fa2da2050c94701fa2daa04fc3c32212164a040c533032214cc05080f30eb203ac0408137031618c404f823e826f062c3ac810105c61d5c2998ca10e2e2d444a38b9316d621f41bb813681031d643a88757173603cc1c683650cea0b5c6cb85b50416))) (q (q (ReplayFast.packedGroup 6 0x16c618803d0aee12943b1403d81fe00f202dc05b071a1cbc37781bf18aa19142628275119e2b4c0b287e880b70e3439786ef037e3154322887104ea233c2708ad300b615da066c5bd1ef900fe3a8807680271c5c87381150eb21d4438b803f13f6026c2e183650c8a004a01fc115024a04243ac8517008a1d4408882d7004200fc39086f9172204bc08086c10542252a01fc7590222008416b8713008a14cc1b281d7054203940668101217207cc1058875012a00fc0044115824a04243ac8517008a1d4438b8b550df61c84040818706ca1cb4334828f0abe118408090b917160b8c08a89fb071a0d1c33d88ff1e6a18c45c884cf044a334a097c36111fd0496091812502660202092c7590a2e01143a887210df604cc5aa41098eb203aa077c1250d210376092839c81a304948a240cb824a1d7a05cc1250f2102960928a54811704943ba40838336284a038c3e5045a009407786c70d92175486584ee80b712dc8534047825a192a012c025014900fe26c841d0b32149a012c8e7004a00fc1aa838b084900fe01f8045202a3d6c5768025019600fc1aa8045202a3d6c04a804700b6020c832810f00e207d40b083b508860522041c38b043e043c4b5405b86aa00941c580cb0116011401f90151eb602541bd8047051e016c583840f0dd22ec42bb8082812b26b46cb405b807e0094065808b008e0a3c02d8083897e161202dc02908d20a8a023c045007e032c012805b06b6022c1c586f306aa0a3406882d705b6037436283bf176240541bd8aed021219cc0238e3508de0f742b84047804a032c02d835b0116034416d82d706aa0e2c379828d008a037401f86c5077e2ec480a8aed021219cc04a86b106f60e5c40d828f0ae64414023831d0a9607ac441840b0c46232c8874047808e016c1ad83551bca27bc097808306ea02e2097ce4106423a8a084c38b0de61d1408486e10dc61cbc12383991f260c7458384731af103767ac825d043a103a068c02506aa0e2c1e283bd008a2e7c01fc0cb004a0d5401f80a38716028c1de403f897a045a012c03f004a1924414402586aa00944af803f1051009602d803f01960d6c02283551f4a29443118b170c42093c11f832f0049032e01f812d10520d5432286710716005408f8bc080b704b402d804516fd029609690e68147061440f403f86ba04b401f409d81a2283201fc04506ae0bf44d2803e802b006400a4047808e0d6c047c12d112d019637486dd0a5a04bc09c881a808f011c0228a930eb62a2a023c04511ce2a541ae80bd1422059c54640319b56138c1514009801204b45c040098eb22dba002c2a50356001406e8031093e126c023842f02960a9475686630ec200245038e6e808f052c0d7403180ca126c24f81a900623b1475a81a102f206b470280cb008e2a6c70e8ed3011e067c72a408f8936027405180a5127222345e78e4b0ee21ddc0cc87fb0f6e2f540fe83710b1e0e7a023c2a5035a38140658d7702de011c04741ad854a0a9c7938e7a82f3126c032849f035200c476281a11d6a125c15281791c0a067c0d68e54834306846de419f83be28c20bcc65b1e5a35dc0b780cb15361e1422881e51caa392c0bc8e7b04fa24e470e81bb03723d920bccd3d20f22972018c49f093606a433190ed097e1f02002c1ab093e128c15281b1036e3b3c76f8eb702f2128c7678587093606d40518143027a395c70f819f0062381c00287b882f309c4145827d1d4e3b9c741833502f106c6251849f0356074c0d884a3093e06ac2c3849b02de06d40e88497085e3b3c0e483b7062a35ea0e4c4a3093e0744217816f097e14bc2ab81c90aca39340a1813d1cae1fbc70f41c98cd22ba20d8c1ab0b0e125c251849f093606d40d881c903a73b0c0a58ede83930f5c79090ed07b228242b884c103ca02d20dac1c9150106c615281b5036207466c1842f1ae506d636d870f0e22344487a881283630a9482c81b10dca2ed430841b182de08840d841b387ae0f7c30c41b1854a0a720d5c49f094606d424d8587035606cc71f41ab893e0a940d581b101ba38c20d8c2a5036106ae24b843103a210bc72181d31c66305414586a70355074e35b86a283a310c404e80a5054a179430681d1006210bc7218e2d03a6019c3b88fab1566094a0e9c2790516037471441d1854a10bc7058ca71bc6074471982a70ec238920e8c2a501b906de24f84a3085e06da0e4c14b1d9506de0a58ec2836b39142178e3c836710bc1a641b18cc61d840048e23054e37820d7c42f1d7906b60cf813d1c3906ae1eb84b1097e13aa0d4c2a51dba3acc0d48e03054e1d8473c41a9854a198c0044005833200120d3c6a70bca1a5402f863283430cd4451419f817606840e7909b1119064607b8f1f061105d60ba85e706b105d602281751301062e2548b84815f044c1ff80af046a08ec2a882e8815f0c5c05741898c4242c20c1c3a30695059e11b8235047600544ce4125824a1d443ac88d081a316e406886070b0904fe114879c824b0494096c555005d049647287551199048602280bc8137026c08a90b88137026c38b818321cd026e3a880bd022a0a9438b809b0532447a04dc121030e049405e8517008a1c5c3ac8829121a2d54117809a824b02f408a8d092171048605e8119022a1c5c88f80bd0a2e01141528717053218a43a88f19045e) (ReplayFast.packedGroup 6 0x1b4c2b8852f006a1b3429580390e7210c435f828b17f61dc47e280bf18e635f46bb8c9b093623bc06e831b0772342a05fc6f10dda20b200ec6cd0da60014295843101aa00e437686f1003a34646a880bf1aad007636686d3000a14ac01c842901aa1bb4378801d11be34746af80bf851620b200ec95d0862001436686d30a5612fc37786ed0de200746c0804f80fe04941f28020803b257406a84290862001402786cd0da614ac25f80390dde1bb4378801d18be34a4283807f024a0f941488b1c803b035401a895d085210c4002804f03b61b34369852b00721ce435f84bf0d4e1cec37786f10de6030414582c317f6171c0688779054a126c42f81a7003a45ac673856f0b9a05f2027c6a7007234b46b08d851aa60a2c161803501fd00164ae80390e7210c435f8429098a042406a86a7153600146968d611b0a354c1458bfb0ef21f6443f8143198d00164ae86a701aa042426280390e7210c435f804f000a050c65b400592ba1a9c06a8109098a00e439c84310d7e013c08d835503b602fc01a80d71a523604060828b05861c2c00280d081af10c408480d70286332a06bc0d512ba00e439c84310d7e042406b81431961035e01a81db0236030414582c317f603443bc849b10be069c0a180d91982005c281916a817f10a40a18cba809f10c42148039017e013c46f8d1d05162a6c61b8d4722ea1de2027c039009e34a46c0828b17f62a6c3bc91751aa1013e2d5804f0eee1edc06b410992ba00e439e83bd04aa23d207fc0c108a5035636686d317ea03545e680ff17e614ac28380171792257437786ed0de21bcc25f807f01520494084814f17a616ac0108b5300e222ca084c6ed0de605d45f140ff97ea03545e681d9007210bc21c8bed17d6143424f8ac1102a3c4c6b88bc902a2055c47a40d581aa2fd4378814b027a2fcc5e48017004214142748bed08522faa06ac0d501fe2f2206ac95d021212f407a816b01aa1142084c039028a23d207fc039027a04e447a40d981b2053c09e8c5281b330bc0a18c2881af073c59540cf8ea2065415440c783b6127c02c87be817700e413c827317bd02962f686228103014401c86ef0e7a1bc439c86f3047e1d9c5fe8409091e031a02fc9a107ca264a023c0390e7a1a0201cc05f00721bbc35e804680ff172c607405f8dda170401c40418dde1bb437886f3015220b44bc822d0b962d5a01cc0d700be00e437786d10d9a1bb4379807f010208fc16e832f097a338c020916f0c2a02ea040c07f0da21ce4052805f00721bbc36686ed05ae187434d8615008245ba03fc0a500be00e4040807f1ade1b4436680cf22de1852067c17905ae1bb431182650d46344c2f78d88814b017c01c80cf02f20b5c07f80d9014903fe040803901fe0994255830281ff017c0bc82d700721b44366861502dd033e01c86ef0dda033c30e8303095600e437686ef019e187406cc6a10605033e02f80390dde1b4436686ed0de60b5c11f832f19c62ac405980410176416430a40bb8dda188c1328a9880bf052428b8080807300e4366805f12ba12f4020916f13da04c2020c73d008a0d9402082d514422a2428c4081808a0d946a1405f92ba1bbc37982d7097e03fa01cc0390176020402f842f1b0102ee4ae80bb019e042437786f305ae1bb419780390eaa0362084c6f30dde1bb416b832f0de204040108b89172a1c9425f8c0881b31bb437886f316ce275c5328b41173a00940c840cf8dda1d2a05dc2d7053d02e61b2916e814b1bbc376861d02dd01fe05980ad0da21ce406c812680df1bbc376817e80b3206405c40418dde1bb4379823f00dd00e64ae86bd05b61b4401c90c5016a1b4c50d403980721bb437780cf0c9500e606786ef0dda18740b38d430776332c1d88d57039a1bb40208623019e1b4439c8179054a01fc059816f0d4618146c48eff0fae05946898c2519e201642f78039017635bc1eb80a50d121a345e240a5859602cc281878b017211d4423846b0aae166c2cb8d8480ff01040bc82a502ce350c1dd8ccb0762355c0e680cf0e761cf4510849702de0a5c3fb8eff0fae05946898c25021233c402c82c7007202ec0c980a5194640240ce807e82f31bbc37686f30acd05be376869d0c7a36220b3c6ed004a033c4e94041819e010469b41658dde1bcc157823e80831bbc06788d9019e187c02082bb1b1101060678041110a004c05e40418c3e01041578cf10eae1bb43798c35045a13aa020c84d0c3e010437686f302ca30d422e828682cb1bbc379868700ee4292020c6f30081049e52b866681f300fc19740cf8dde1bcc16b823f024e0b3437680cf02920cbc07c4149817a1bbc37685c2819f033c098c6ef0de60b5c11f86ed0d6e12fc07f8623065e334467885eb19e5049e28080cf819e152c09340cf8d9a1b4c12f80cf04ca04c47a683271511049e13283650daa457c1da8c7c81d3179407440a1804a30743ed90190735007600e80a0824b1e8c0934063847e018a08acf430eb2065a084c1c31f86071207fc6611155039615c82f881a70e3c4369184813b2864127897a81232a243dd405b8546006c04880c6807b2dfc5dc40198c8a233c25588710032412c262803d05ae0e3433c805b020627445b680d280b712fc37780911fba1d1404e858522021a9201ec05b0c8a21c4558904b119e13841d383a516da)) (q (ReplayFast.packedGroup 6 0x16002850e806300140184067800a154a02ec005080d016600283ac80af001422f4055800a0a32027c0050c05012e0028802808f00143ca4041800a259201cc0051fad00d60028744805b16a42a7802e803b001428f4017800a0db2007c3e50e3613ba004c08f0ea20022002c0050212054c00e800f002e001401c873b0dde1cf43768739088e10cc35f83030c3a35bc63c8b2d0d2d007601c8005028e050447a400f802e00e439c800f0d7e001437786ed088a10cc6c083030c39005e0028447002e00b400280470e721cf40a9815f028e1cec34b8d8118f228ec6c24017800a011c00b86ef0da6051c366802d0732057c02e801d0da21bb4378861b08661854020862300fe1884416402d800a011c0ac802c802f011c002815f006a007400286ef0dda1bc4379804f00aa005c21b842d19e23594274804b145d005e01a8055002e03d40238005028e25e45d14055809e00142238d80809f0074023861b00aa013c05c8040809f015401a801d008e001421e8147002e03d45d1804f1aba1424634405588660012027c6ef0dda1bc427485cd166101066858d810da21b343768d690c2a029201ac005088e0074023800500721cec377873d0dda1ce40a98c3318721a5c13f89c50b9a10f4620401d808e00140ac801d005b001403980390e7a027a00ec047000a00740af802c803b011c002815f003a1cec39e80f5038203d400286ef0d9a1bc43698447086610f4293804f0a2e02f468885cb18e6289c6628d7d1abe143487c849f0131007602380050d9a1b4c00e8447088a10cc29380350082013e6c28d811ade141400b40418de21bbc3798517019d00d639d86ef0e7a1bb43788739188a1a5c03f862d105900b600e86f1000a1b343698c45028e0e64485401d82a60012007c447000b257426280050952003c36686d3003a152c19f852c803b001425480390e7a429c8df83c0801f10c400780050966257436686d50dda1bc45fc84c5085e00b45488bf3179a2f9c00e8bdb06a602ec1918658803b257401c87390d7e10bc214857b1dfd003e00284b312ba1a9c01c8739098a10a421886bf1522003c6a38d1d0182007461b87790fb2259c43f8cba801f257401c873908621afc0208d31001e0a1413c8cd509ce33da007c02d0072010462f8005096625742628a911a3200d403687711f8a3eac0278cf71796003c078404f886200e40168c5f12ba1ce435f84c5000a062c6438a671145010601a80050966257426280390e7210c435f8a91018200740208066803b0a2c00e40418ef21f643b88fc50182010402a895d0d4e013c168405592ba00e439c84310d7e1314016800505863194451818b063623bc646404f92ba131400284b3054a2dec00286d50e7a39a47794041806a2574353804119fe0b0c07f40418fb203044ae86a705820b4a016c0050a42178200ec27104fa344c2738cf0800b042406a805512ba1a9c01c8739098a0014221842f08721afc00e8d2d1ac235ac6c280c1006a0f245fd828b0ee21dcc3bc8f991f8a1f6442f81a7005a31d40ab815d188e331c06d811d039621fc87c80cb0636354c383850b041a0b9c1308ab11a1e079c1608211193e0cdc5bb87ee805b00e46968a9b1aa621fc0a28cc6803b00e439c84430d7e10e421786a70296055c0ae802d018200743f5828b0eee1de43ec885f034e01046358c43197a21fc6a58ab103ce020c64a40418fd61de43ec87710516118c2418c5b18a621fc2618c64803b1cec39e87391ade359463c801d0d2d00b601c8d1d1a42317c61c801d893e1434016400592ba12fc06a80390dde1b3437686f10e721b4c0028527003a013c03f812500821afc31f843b105a015c02c8d1d1a32348469a83e50a0a1d3458f405980aa03041388eff1a0a340c67f82c3018d015e01c8d2d04e23bfc687404192ba1b4c36680050a4e013c06a86b3089600e437686f1010220b40208cd5051633c2027c01d000a257406a8055007235f46948d511ad2030416181db093e022c3b8804f0d661fac6c0404f9afa00146b4801d1aa200e469480d5018201544ae86a70e721afc6c1863f01de17bc77f8d0a803b1b4c36680050a4e257425f810901aa015401c801d07c6112c359804f1afa34a46b48d8309460304162805718e614340ec80591581015e39d86d3066634442b8806e809f1bc437786ed009d007636986cd000a149c4ae84bd098a042406a80390e72007405f80d10d7e35bc6c28d31153626b40608c79199622bc02b40d180721bb4378843b105a010468e827119c2236c68140bf9abe10ec6c0401d800a257425e84c501aa00e439c861b0d7e2a6c4d68ab103ce02fc6398d7d1a5233146b4828b003a30ea05fc0050c36112c4ae84bf0e761b4c2b88e650dde1bc43a786cd0a4e04241aa80d50e7a1bb437980a9024a058c07a8b190332070c03d847f10461f7c4f280bf18ea31bc6298c4f18d616ac2ac8a43168502fe01c919d02ee321c64f8c950fd600762418770800b03544ae80390852001400e80bf18d2237c6b08d1d1abe076428380c105162ac414181e701be324205fc6cd0da614ac21884bf0dde1bb437880bf1b02361463c807f024a141c1f2890b163902fe01c86cd0da614ac25e84bf098a1cec4d68ab1038e079c2b8852f017e34b462f8d291962321c69285070b562eca05fc4bf0e76) (q (ReplayFast.packedGroup 6 0x1bc7ac841f13a100c6770889080530b8c1708076801b026c049806d00e20212005c0b3156100164848005098a2ac40598369012900164e780051c3201ac06584c5156202cc16b8029001a2a241c6805500161e2402e80090b06249c03d80190b8618844148f0f045a1334452845707ca2a8a014cab108fa002c3c480051c32131455880b3071a015433a8aed006200a446784470376110c0b14029800a386403584c5156202cc544826500161e241c6805505ae12443598be11172273a005cab105ae0ad4014804d0066002c006403385ae001470c82b50052014425f806b1eaa010c02680cb0032170c01983470056002405d859d10522fa44e78551021a03f40c484fd08ee212c264876e806720a400c85c3000a38640358225097e00cc06585b11e1e017c02d8621139d017e3aa80be80b7174c7e680138eaa004a019c06d0186018406080ed010900a615a80190d550016131836900ea0014065805b097a1314467809100660d5430d80190b86017c03c805d2216002442c89cf0be200a404e4075898a12f44e8890880bf016c2628005097a233c04883550c36193400c85c300ea01e48a887e100be20a203cc0cb0c9a1a2c05c80ab02f6026a02fc05f21c23dcc03b405b8c9a001425e86a4800b00642e185b30c9a0b5c31f80a5119e12fc26284bd0cfe02d402d892700ba02040068a9b12b601e4210870f116a14a429886e522de001203cc009017602f42ad8be880b719d426284bd016a0b5c25f864d071a016c1018078814b19d431f84c5119e12f405a82d7097e0e341d3810315a643ec02d402980be133405280190b8600a406588a501a71d5404440298c9a0e3416b86750c7e23fc46784bf098a12f408280b5078201e48b7805b00523e7c45c40a58aae00642e1809f0be6034c1a1802b19da2294065806b1c32022c25f85b30b5a029405f882308f1034e00c85c3099e2294065806b0c7e386446784bf0b6619fc32780a480bf3c3c1a3802b001200642e185b300be027c1a185f3099e1c1c17089df1209017e787802b00be11d4069405f80be00b45f4405f897e0812027c04f005a017a06ac5b31e95034e5f480190b8616cc06a80450c9a034c1a38009213e02ec2ce845506ca3b1a069c0190b86034c70d832b2196096206ac0d101aa00241a380d30032170c3aa8e1b0182022429a82e11c0103562ab80bb01aa11545f440d581a21d540468089099e0b845bb40538b0e014c05d40138026227203fc01300fd034e0098816813b004c04e40638026018a068c013026d033e009810a8157004c0554075802601d2065c0130c45031e009853c8187004c0d140c18026108a05fc013181102f600989228177004c18e40b980262b92054c0130559029e0098a86814b004c58440a3802629f204fc0131379026e00989d68133004c505409380262c52047c01315e102360098b668117004c5ce408980262ada042c0131681020e0098abe80ef004c537406d80262992033c01313c10186009896080bf004c4c940598026261a027c0131341008e26980088027008c02780128047008c009404f80320182011c023009e0184322866a804f009c08f8b06809f004c11b8015023e0182011c0130e2e01b438b90e7002612fc793802280271c5c00985c2807f17f40004013824202f401f828f0c520be428b8013110a213411285d10d8e045201fc0bd00c218a417c8b83044a00fc00988851056213428b804f000e04bc07a84ed0ea2046467c8b5c809f00fc31485170026221487183e5109a3d847a1804f030241344838abc809f00fc31485170026221487183e51e862134061806b19f22aec8268a24807f1d4401f80bd002622147a180450b92026c50280c313ce013c03b904d13b9013e05e85c91672086c832403f817a004c442884d0a2e17247b08225167200fa025c56f001100c60f08983049900a61b7802900da0204025804305de09da014c36f026a0e3c15080e3011202140a3815f06de020402582ef06aa01645d3806722de00c480a846f005100c61d2891280530cf417c9015054641c40148223110e1024045808d02fe00c427180830e2a18fc554804f011e017c7428e5f1cfa399c139832c811f3b6476b883f1da9023621990848117405426340839c6e017c7134081871e1cc4396872f0e6a002404180811276081c15083c1078a4054618907108de07040a9884e81031cbc004872d071e081c045808d011e024c0408129109d024e1038735071e023c0e0820f01061ccc39786df0dae1cc43708153027605541df812d110e024c5d8839902fe35046bf80251059024e1c78083040e022c04682d70e661b7c4438735011e07040a9812d02aa083c09d80f50dc6103c39786d70dc2011420b80e51a7e1f542e190e9220e20b403880a8811f0e3c041820701160234371840f0dbe1ccc370903f1eea023c0968945110e024c022836519b61eac02f8d3a81271cbc39687312092427c053408f9eea40fc39786d70e5a1b84040816110020d541b780e507320c72045c7350e5a1cc41518cd70385020e39a86e3071e081c64e80830572024c0e14083840e1cd43978731071e0f0415a80d281031cbc3988c97014e0ec41fe8bb080bf089417c85c3065208b402f407f863600940a6862280e70e3c02a406f86d2028a02ec38d0cea0172036c01921cd) (ReplayFast.packedGroup 6 0x12d21ce00040168001000a00340018009003218fc07c823f001e001c3988383105e38640298be90022004c18c805f004600dc00586dd0dce00e416c40138162006a005c38300162282008d0ed034a231c0344007801e00140018019000e170c01788290052273c02887e10f1e0054155400f80060064002823f01f2003c003c0010b0201cc70c80170006001400c85c3005e03e400f801d0022273c414800700263432008c00109ca42ec049804f0022115a00fcbe900020014001801901f2170c2c080731c32005c01789cf105201140158013809a0b8c3f084710026218c23b8c48803300348818000801b024400690e70c8a006200dc02300950066000800d07fe1ea4793855115090036873800d00060224065400d801a000c002823f01f2000439686690abe003e0008551005a0114002836502da00546f5400d808a000c000800501f2032c2e185b11c320d940168551001a1744425885510c21f94007868b015601e4049830900da01ea007c003000a03e40228063047e1acc739400d8196188413380c280070a3c000c00f0002005c00183650052439c10380051846273c02887db2032005c01480070eaa023c02d804906e5001e04585f3014203aa000c003000e439c002800101ea0d940ab814f0bfa003c6118f0f0b52273c8ca8be9002a08a46f38ded00e216bc2e19007161a09840678de8800316a4006801f0042001c873800500060d544148015003600041c180c50192444c1e083970746034401e81730492041c4e7400d800e00648738005001a006e8738005002a000404b801b0535008687380050856007c00a8000803f001c00cc01910510056611911f00fa2fa2001c00721ce0014001823f002a439c002800700062d2c00789cf1e4e048c01e80e90076032a00ac00321ce001469e400f800e20a2001c0071052273c8738005000608a46114003a1ce12fc4e78025000e439c002800318463c3c5f4911f0a2a01f43294003802a273c0128cdb21ce00145f4801f0ce22c34803864501f6003c0658e7104be38640548077162217ac001401fa1ce2fa47878017071e273c01280050b8601c41f280f51cda081c3a783c5077e224416d8ee0802b273c01290e7000a003400a8e1100320e3c01085c31e1e2fa410383e5078a0efc73682db0e9e00c200cc0070085005607a8f0f17d201c401085c2802302840414007a1ce0da400389cf000a2ce47c982ed0b860b7c00880d10032005434c40198716032c03f86210146029c03380c70bad005631f81bc800f273c8738369000e005401e838b000e3d6403f841f168d00561c580071eb200940018015000e3d6420f8005022e34f2003c005000e009c591916904950056067807f01a5004600a854b0032191400840198a960014006838b0232006410f840f0d3210640324019800a152c00a8b0700321ba437186dd0616011c5eb8ab080330014640810f20c9004e09f804c801f0e3c01a400d802e16a4004803321ce0034009803305fa16a400481331e1e00642e180f900b21f843f188511062003c5f440198066439c17e8645003e0064793400d85fa002404c80610082024c006807d0b86191400f9075007d010e009804180820212019c82900861c3c873887b00aa060c0194043a1ce20a402182eb1e4e103a02ac6451e4e007a021c829070a015406580090086170c4e78f0f1846447c7888853104e015c25f8be880af0f9446140438012017430b8074805f0014611402b82d2023a004c02b010e002405787bd222203341d74009810e150c268806b1ed61a140f680091906017c25e806e8013015c035868509a2150c7b581ed010e18fc43d84210e1e3cec01785c3005a00ac070813b0d1e2fdc22584bd14060f8c27b8081008600240c74057822601ac043863f00ad01ae147802f019601ac044c5c3105202243aa89cf02b617ca02cc309060e00941708058810f00bc87340578a86320c39a8c89080201ac26884211ed6231c0958056805f1514017406b98e21f0c2598365022222046dd874300be01bc1d38b47116d0086322801e802f439c0488171002d00761aa890e802f007487380210b860254046801701220a64043871f0cd201ac787807701a60b8404d844d0f4e032c0ad89ce81372dcc41e89cf0fbe0142010c5c3012a023411782fd002e024414c80870686439438f8669004202fc03584cb063201dc11f809f1cee032c07387a6811b3cdc41440178122021c14c809b21ce1c3c2df8669002e1e9c34a806b22de06cc4a8808d1df1026e79d82071e6e024414c80870b86032c873866900d63c3c266809f014a02743aa80898112056c04d40a58b86032c79d8091010e19a4787806b099a027c13280f9047e393c2a585af1cb9027e04f85f3114a040204ac091184501ae3988389006b01ac01a406d824601b2048c00521cd023605980ad06a101b606a8e18808301b407b806080130024020404b80be012a040c9510f4e38642d98829223e308c5f4807d045e305a03dc0f50046017c27d40778f5e022c2c4808c80bb19142dc86710b2a02dc2ed83f505ee006408f8009098a12f402e4019803219aa03ac5570b0901be2ab85a280130634004406b8afa002202fc579001101761c180f280b700941594051804a27a2026c0251839010e2d288950b4500ce175840f098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33726 : (runProg 6 (evenMask 217) (s33726,get4 s33726 0) p33726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h84 h85 h87 h96 h100 h104 h112 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s33726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z787 96),Z5305,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1753 100),Z6032,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2649,Z7013,Z2649,Z2649⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z984,Z5473,Z984,Z984⟩,⟨(R u104 Z1951 104),Z6236,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2826,Z7561,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z469 76),Z4931,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5732 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,(R u57 Z3030 57)⟩,⟨⟨Z629,(R Z5093 u84 84),Z629,Z629⟩,⟨Z1496,(R Z5837 u127 127),Z1496,Z1496⟩,⟨(R u126 Z2393 126),Z6694,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5339 u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u100 Z1799 100),Z6086,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2670,Z7200,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z314 7),(R Z4170 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5493 u112 112) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1996 7),Z6284,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7619,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4978 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1349,Z5766,Z1349,Z1349⟩,⟨Z2233,Z6506,Z2233,Z2233⟩,(R Z3095 u58 58)⟩,⟨⟨Z663,(R Z5155 u84 84),Z663,Z663⟩,⟨(R Z1578 u32 32),Z5854,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6804,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R Z5396 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1860 100),Z6138,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2700 100),Z7280,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4619 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5541 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6326,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z2940 57),Z7752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5036 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,(R Z5788 u127 127),Z1384,Z1384⟩,⟨(R (R Z2267 u12 12) u36 36),Z6560,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3208 126)⟩,⟨⟨Z701,(R Z5178 u84 84),Z701,Z701⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5870 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2547 121),Z6883,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3800,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z5415,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z6192,Z1902,Z1902⟩,⟨(R u85 Z2758 85),Z7499,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4726 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5577,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z7837,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5056 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1421 96),(R Z5813 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2323,Z6618,Z2323,Z2323⟩,Z3320⟩,⟨⟨(R u71 Z739 71),Z5220,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z5988,Z1706,Z1706⟩,⟨Z2611,Z6910,Z2611,Z2611⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z798 96),(R Z5311 u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1763,Z6040,Z1763,Z1763⟩,⟨Z2656,Z7036,Z2656,Z2656⟩⟩,⟨⟨Z290,Z3862,Z290,Z290⟩,⟨Z988,(R Z5480 u127 127),Z988,Z988⟩,⟨Z1955,Z6252,Z1955,Z1955⟩,⟨Z2831,Z7578,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z477 76),Z4941,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5736 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,(R u121 Z3046 121)⟩,⟨⟨Z638,(R (R Z5101 u84 84) u127 127),Z638,Z638⟩,⟨(R u126 Z1536 126),(R Z5841 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,Z6710,Z2402,Z2402⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R Z5372 u127 127),Z875,Z875⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6102,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2677,Z7216,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5500,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6294,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2885,Z7631,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z522 76),Z5012,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1365,(R Z5772 u112 112),Z1365,Z1365⟩,⟨Z2237,Z6518,Z2237,Z2237⟩,Z3121⟩,⟨⟨Z680,(R Z5163 u84 84),Z680,Z680⟩,⟨Z1591,Z5858,Z1591,Z1591⟩,⟨(R u64 Z2460 64),Z6815,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5401 u112 112),Z917,Z917⟩,⟨(R u100 Z1864 100),Z6160,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2709 100),Z7322,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4662 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5552 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7757,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5040 u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1388,Z5792,Z1388,Z1388⟩,⟨(R u100 Z2276 100),Z6572,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z707 7),(R Z5184 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3806,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z972,(R Z5424 u112 112),Z972,Z972⟩,⟨Z1914,Z6202,Z1914,Z1914⟩,⟨(R u126 Z2800 126),Z7520,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4905 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5581,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z597 76),(R Z5071 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5817 u112 112),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2334,Z6638,Z2334,Z2334⟩,Z3324⟩,⟨⟨(R u71 Z746 71),(R Z5261 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u36 36),Z5996,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2619,Z6946,Z2619,Z2619⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z5319,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1789 u36 36),Z6050,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2661,Z7085,Z2661,Z2661⟩⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z994,Z5484,Z994,Z994⟩,⟨(R u104 Z1965 104),Z6262,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2850,Z7590,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z481 76),Z4950,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1336,Z5750,Z1336,Z1336⟩,⟨Z2220,Z6440,Z2220,Z2220⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z5141 u84 84) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1544 126),(R (R Z5846 u112 112) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z6734,Z2412,Z2412⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z5381 u127 127),Z895,Z895⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6112,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2690 u36 36),Z7241,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1105 85),(R Z5505 u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2019 71),Z6306,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,Z7709,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z529 76),(R Z5020 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1372,Z5777,Z1372,Z1372⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z690,(R Z5170 u84 84),Z690,Z690⟩,⟨(R u96 Z1637 96),(R Z5862 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,Z5406,Z938,Z938⟩,⟨Z1876,Z6172,Z1876,Z1876⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7408,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4671 u112 112) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1205,Z5564,Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z6350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z7768,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z585 76),Z5047,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1392,(R Z5799 u112 112),Z1392,Z1392⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6586,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z716 7),(R (R Z5189 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5968,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6892,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3822,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z976,(R Z5457 u112 112),Z976,Z976⟩,⟨(R Z1922 u69 69),Z6212,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2809 126),Z7529,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4914 u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5586 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6394,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z606,(R Z5079 u84 84),Z606,Z606⟩,⟨Z1447,(R Z5827 u127 127),Z1447,Z1447⟩,⟨Z2344,Z6648,Z2344,Z2344⟩,Z3351⟩,⟨⟨Z754,(R Z5276 u127 127),Z754,Z754⟩,⟨(R u100 Z1739 100),Z6008,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2635,Z6957,Z2635,Z2635⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5325,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z6066,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2665,Z7149,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 Z1067 85),(R Z5488 u112 112),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7595,Z2857,Z2857⟩⟩,⟨⟨Z491,Z4962,Z491,Z491⟩,⟨Z1340,Z5755,Z1340,Z1340⟩,⟨Z2226,Z6498,Z2226,Z2226⟩,(R u64 Z3077 64)⟩,⟨⟨Z652,(R (R Z5150 u84 84) u112 112),Z652,Z652⟩,⟨Z1564,(R Z5850 u112 112),Z1564,Z1564⟩,⟨Z2438,Z6793,Z2438,Z2438⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5388,Z909,Z909⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6126,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2694,Z7272,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5535 u112 112),Z1114,Z1114⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6316,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2917,Z7732,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z573 76),Z5031,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1377,Z5784,Z1377,Z1377⟩,⟨Z2248,Z6536,Z2248,Z2248⟩,(R u126 Z3204 126)⟩,⟨⟨Z695,(R (R Z5174 u84 84) u112 112),Z695,Z695⟩,⟨(R u96 Z1646 96),Z5866,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2538 121),Z6860,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5411 u127 127),Z943,Z943⟩,⟨Z1893,Z6180,Z1893,Z1893⟩,⟨Z2746,Z7490,Z2746,Z2746⟩⟩,⟨⟨Z387,(R Z4717 u127 127),Z387,Z387⟩,⟨Z1224,(R Z5568 u112 112),Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),Z5052,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1398,(R Z5806 u127 127),Z1398,Z1398⟩,⟨Z2310,Z6596,Z2310,Z2310⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z723 7),(R Z5201 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6897,Z2602,Z2602⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R Z5466 u112 112),Z980,Z980⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6226,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7548,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R Z4919 u84 84),Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5716 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z6408,Z2183,Z2183⟩,(R u57 Z3020 57)⟩,⟨⟨Z621,(R Z5085 u84 84),Z621,Z621⟩,⟨(R u85 Z1484 85),Z5832,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 Z2380 126),Z6664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3357⟩,⟨⟨(R Z780 u12 12),(R Z5296 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,Z6022,Z1746,Z1746⟩,⟨Z2645,Z6993,Z2645,Z2645⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u76 Z790 76) 96),(R Z5306 u127 127),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u100 Z1754 100),Z6034,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2651,Z7018,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨Z985,(R Z5474 u112 112),Z985,Z985⟩,⟨(R u104 Z1952 104),Z6240,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2827,Z7563,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z470 76),Z4932,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5733 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,(R u57 Z3031 57)⟩,⟨⟨Z631,(R (R Z5095 u84 84) u112 112),Z631,Z631⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5838 u112 112),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2394 126),Z6698,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5366 u112 112),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1805,Z6092,Z1805,Z1805⟩,⟨Z2671,Z7208,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z315 7),(R Z4171 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),Z5497,(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R u7 Z1997 7),Z6286,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7620,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5005 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5768 u112 112),Z1358,Z1358⟩,⟨Z2234,Z6508,Z2234,Z2234⟩,(R Z3118 u128 128)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5156 u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1580 96),Z5855,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6805,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R Z5397 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6142,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2703,Z7288,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z342 7),Z4630,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5547,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2072 104),Z6328,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2941 57),Z7753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5037 u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1385,(R Z5789 u112 112),Z1385,Z1385⟩,⟨(R u100 Z2270 100),Z6562,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3209 126)⟩,⟨⟨Z702,(R Z5180 u84 84),Z702,Z702⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5871 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5416 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1903,Z6196,Z1903,Z1903⟩,⟨(R u85 Z2761 85),Z7500,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5578,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6374,Z2131,Z2131⟩,⟨(R u121 Z2960 121),Z7839,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5063 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1423 76),Z5814,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2325,Z6620,Z2325,Z2325⟩,Z3321⟩,⟨⟨(R u71 Z740 71),(R Z5221 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨Z2612,Z6913,Z2612,Z2612⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z5312 u127 127),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨Z2657,Z7049,Z2657,Z2657⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z989,(R Z5481 u112 112),Z989,Z989⟩,⟨Z1957,Z6256,Z1957,Z1957⟩,⟨Z2836,Z7586,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z478 76),(R Z4945 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,(R (R Z5737 u112 112) u127 127),Z1322,Z1322⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,(R u121 Z3047 121)⟩,⟨⟨Z641,(R (R Z5108 u84 84) u112 112),Z641,Z641⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5842 u112 112) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2404,Z6712,Z2404,Z2404⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z877,Z5373,Z877,Z877⟩,⟨(R u100 Z1847 100),Z6104,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2679,Z7217,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4186 u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5502 u127 127),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6296,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u64 Z2887 64),Z7632,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5014 u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1368,(R (R Z5773 u112 112) u127 127),Z1368,Z1368⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,(R Z3123 u128 128)⟩,⟨⟨Z683,(R (R Z5164 u84 84) u127 127),Z683,Z683⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5859 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2461,Z6816,Z2461,Z2461⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,(R (R Z5402 u112 112) u127 127),Z919,Z919⟩,⟨(R u100 Z1868 100),Z6162,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2714 u84 84),Z7384,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4666 u112 112),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1149 7),(R Z5559 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6342,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7758,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5041 u112 112) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1389,Z5794,Z1389,Z1389⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6574,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z710 7),(R Z5185 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5960,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6888,Z2563,Z2563⟩,Z3531⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3808,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,Z5426,Z973,Z973⟩,⟨(R Z1919 u69 69),Z6206,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2803 126),Z7521,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6386,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u76 Z598 76),(R (R Z5072 u84 84) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u96 Z1433 96),(R Z5820 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,Z3326⟩,⟨⟨(R u71 Z748 71),(R Z5267 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u36 36),Z5998,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2620,Z6949,Z2620,Z2620⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5320 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z6052,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2662,Z7096,Z2662,Z2662⟩⟩,⟨⟨(R Z296 u69 69),Z3881,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1054 85),Z5485,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 Z1966 104),Z6264,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2851,Z7591,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z482 76),(R Z4951 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1337,(R Z5751 u127 127),Z1337,Z1337⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z649 u69 69),(R Z5146 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1545 126),(R Z5847 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z6735,Z2413,Z2413⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5382,Z897,Z897⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6114,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2691 u36 36),Z7244,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4354,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1107 85),Z5506,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u71 Z2021 71),Z6308,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2910 104),Z7714,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z531,(R Z5022 u112 112),Z531,Z531⟩,⟨Z1373,(R Z5778 u127 127),Z1373,Z1373⟩,⟨Z2242,Z6528,Z2242,Z2242⟩,(R u126 Z3197 126)⟩,⟨⟨Z691,(R (R Z5171 u84 84) u127 127),Z691,Z691⟩,⟨(R u96 Z1638 96),Z5863,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2512 57),Z6838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,⟨Z940,(R Z5407 u127 127),Z940,Z940⟩,⟨Z1877,Z6174,Z1877,Z1877⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z7413,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4686,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),(R Z5565 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2115 121),Z6352,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7783,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z586 76),Z5049,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1393,(R Z5800 u112 112),Z1393,Z1393⟩,⟨(R u76 Z2284 76),Z6590,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z719 7),(R Z5190 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),Z6893,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3823,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z977,Z5459,Z977,Z977⟩,⟨(R Z1923 u69 69),Z6218,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2812 126),Z7530,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z436,(R Z4915 u84 84),Z436,Z436⟩,⟨(R u121 Z1276 121),Z5708,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6398,Z2171,Z2171⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z609,(R (R Z5081 u84 84) u112 112),Z609,Z609⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5828,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2345,Z6650,Z2345,Z2345⟩,Z3352⟩,⟨⟨Z758,(R Z5292 u112 112),Z758,Z758⟩,⟨(R u100 Z1740 100),Z6014,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2637,Z6961,Z2637,Z2637⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5326 u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u100 Z1794 100),Z6068,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2666,Z7151,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R Z5490 u112 112),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R u7 Z1992 7),Z6278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7596,Z2863,Z2863⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1341,Z5758,Z1341,Z1341⟩,⟨Z2228,Z6500,Z2228,Z2228⟩,(R u64 Z3088 64)⟩,⟨⟨Z653,(R Z5151 u84 84),Z653,Z653⟩,⟨Z1566,(R (R Z5851 u112 112) u127 127),Z1566,Z1566⟩,⟨Z2440,Z6795,Z2440,Z2440⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,(R Z5389 u127 127),Z910,Z910⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6128,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2695 100),Z7275,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z336 7),Z4602,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,Z5537,Z1115,Z1115⟩,⟨(R u104 Z2059 104),Z6318,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2920 104),Z7746,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z574 76),Z5032,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1378,(R Z5785 u127 127),Z1378,Z1378⟩,⟨Z2254,Z6540,Z2254,Z2254⟩,(R u126 Z3205 126)⟩,⟨⟨Z696,(R (R Z5175 u84 84) u112 112),Z696,Z696⟩,⟨(R u96 Z1649 96),(R Z5867 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5412,Z958,Z958⟩,⟨Z1894,Z6182,Z1894,Z1894⟩,⟨(R u85 Z2749 85),Z7491,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4718 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R Z5569 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z6364,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z7817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5053 u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1403,Z5809,Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),Z6600,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5978,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6898,Z2607,Z2607⟩,Z3563⟩⟩,⟨⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z981,Z5469,Z981,Z981⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6228,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7553,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4920 u84 84) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,(R Z5718 u112 112),Z1282,Z1282⟩,⟨Z2185,Z6410,Z2185,Z2185⟩,(R u57 Z3021 57)⟩,⟨⟨Z625,(R Z5086 u84 84),Z625,Z625⟩,⟨Z1485,Z5833,Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z6672,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3359⟩,⟨⟨(R Z782 u32 32),(R (R Z5297 u112 112) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1749 100),Z6024,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2646,Z6994,Z2646,Z2646⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R Z5309 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1755,Z6036,Z1755,Z1755⟩,⟨Z2652,Z7023,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z986,Z5477,Z986,Z986⟩,⟨(R u104 Z1953 104),Z6244,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2828,Z7564,Z2828,Z2828⟩⟩,⟨⟨Z472,(R Z4936 u127 127),Z472,Z472⟩,⟨(R Z1312 u58 58),(R Z5734 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2194,Z6422,Z2194,Z2194⟩,(R u57 Z3033 57)⟩,⟨⟨Z635,(R Z5096 u84 84),Z635,Z635⟩,⟨(R u126 Z1533 126),(R Z5839 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2396 u112 112),Z6702,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5368,Z864,Z864⟩,⟨Z1808,Z6094,Z1808,Z1808⟩,⟨Z2673,Z7211,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z316 7),(R Z4178 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5498 u127 127),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6288,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7627,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z519,Z5010,Z519,Z519⟩,⟨Z1363,(R Z5769 u112 112),Z1363,Z1363⟩,⟨Z2235,Z6510,Z2235,Z2235⟩,(R Z3119 u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5158 u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1582 96),(R Z5856 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6807,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z5399 u112 112),Z915,Z915⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6154,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u100 Z2704 100),Z7289,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4646 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5550 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6334,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z2945 57),Z7755,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5038 u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1386,Z5790,Z1386,Z1386⟩,⟨Z2271,Z6568,Z2271,Z2271⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z704,(R Z5181 u84 84),Z704,Z704⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5872 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 Z2550 121),Z6885,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,⟨(R Z969 u87 87),(R Z5417 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1909,Z6198,Z1909,Z1909⟩,⟨(R u85 Z2764 85),Z7512,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4731 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5579,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6376,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z7842,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5066 u84 84) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5815 u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,Z3322⟩,⟨⟨(R u71 Z742 71),Z5231,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5992,Z1729,Z1729⟩,⟨Z2613,Z6914,Z2613,Z2613⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5316,Z811,Z811⟩,⟨(R Z1787 u36 36),Z6044,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,Z7082,Z2658,Z2658⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨Z990,Z5482,Z990,Z990⟩,⟨(R u104 Z1961 104),Z6258,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2842,Z7588,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z479 76),Z4946,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1325,(R Z5742 u127 127),Z1325,Z1325⟩,⟨Z2207,Z6436,Z2207,Z2207⟩,(R u121 Z3048 121)⟩,⟨⟨Z644,(R Z5110 u84 84),Z644,Z644⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5844 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2407,Z6713,Z2407,Z2407⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z879,(R Z5375 u112 112),Z879,Z879⟩,⟨(R u100 Z1848 100),Z6108,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2681,Z7223,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z322 71),Z4306,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5503,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6298,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2905,Z7690,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z525 76),Z5015,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,⟨Z2239,Z6522,Z2239,Z2239⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z684,(R (R Z5165 u84 84) u112 112),Z684,Z684⟩,⟨(R u96 Z1633 96),Z5860,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u64 Z2464 64),Z6817,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,Z5403,Z922,Z922⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,⟨Z2719,Z7394,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),(R Z4667 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5561,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6344,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z7763,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z583 76),Z5045,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1390,(R Z5796 u112 112),Z1390,Z1390⟩,⟨(R u76 Z2278 76),Z6576,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3231⟩,⟨⟨(R u7 Z713 7),(R (R Z5186 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6890,Z2576,Z2576⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3809,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z974,Z5427,Z974,Z974⟩,⟨(R Z1920 u69 69),Z6208,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2806 126),Z7523,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5583 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6390,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z599,(R Z5073 u84 84),Z599,Z599⟩,⟨(R u76 Z1436 76),(R Z5821 u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2339,Z6644,Z2339,Z2339⟩,Z3339⟩,⟨⟨(R u71 Z749 71),(R Z5270 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u36 36),Z6002,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z843 65) 85),Z5321,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1791,Z6060,Z1791,Z1791⟩,⟨Z2663,Z7097,Z2663,Z2663⟩⟩,⟨⟨(R Z297 u69 69),Z3886,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1056 85),Z5486,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1975,Z6266,Z1975,Z1975⟩,⟨Z2852,Z7593,Z2852,Z2852⟩⟩,⟨⟨Z483,Z4958,Z483,Z483⟩,⟨Z1338,(R Z5752 u127 127),Z1338,Z1338⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z650 u69 69),(R (R Z5147 u84 84) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1546 126),(R Z5848 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z6737,Z2425,Z2425⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5383 u112 112),Z899,Z899⟩,⟨(R u100 Z1852 100),Z6118,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2692 u36 36),Z7254,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4406,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u85 Z1108 85),(R Z5507 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u71 Z2022 71),Z6312,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,Z7719,Z2911,Z2911⟩⟩,⟨⟨Z535,Z5027,Z535,Z535⟩,⟨Z1375,Z5781,Z1375,Z1375⟩,⟨Z2243,Z6530,Z2243,Z2243⟩,(R u126 Z3198 126)⟩,⟨⟨Z692,(R (R Z5172 u84 84) u112 112),Z692,Z692⟩,⟨(R u96 Z1640 96),Z5864,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2518 57),Z6845,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,Z5408,Z941,Z941⟩,⟨Z1879,Z6176,Z1879,Z1879⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z7475,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4706 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 Z1222 96),(R Z5566 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z7800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5050 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1394,(R (R Z5801 u112 112) u127 127),Z1394,Z1394⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6592,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z720 7),(R (R Z5191 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5972,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z978,Z5462,Z978,Z978⟩,⟨Z1924,Z6222,Z1924,Z1924⟩,⟨(R u126 Z2813 126),Z7540,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,(R Z4916 u84 84),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5710 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6400,Z2177,Z2177⟩,Z3018⟩,⟨⟨Z615,(R Z5082 u84 84),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5829,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z6652,Z2346,Z2346⟩,Z3353⟩,⟨⟨Z773,(R Z5294 u112 112),Z773,Z773⟩,⟨(R u100 Z1741 100),Z6018,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2640,Z6968,Z2640,Z2640⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5333 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),Z6076,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2667,Z7159,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R Z4150 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R Z5491 u112 112),(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨(R u7 Z1993 7),Z6280,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7609,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4965 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1346,Z5759,Z1346,Z1346⟩,⟨Z2230,Z6502,Z2230,Z2230⟩,(R u64 Z3089 64)⟩,⟨⟨Z654,(R Z5152 u84 84),Z654,Z654⟩,⟨(R Z1574 u32 32),(R (R Z5852 u112 112) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6796,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z911 u84 84),(R Z5390 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6134,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2697,Z7277,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z337 7),Z4610,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,Z5538,Z1118,Z1118⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6322,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2923 104),Z7748,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z575 76),Z5034,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1379,Z5786,Z1379,Z1379⟩,⟨(R (R Z2264 u12 12) u36 36),Z6544,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3206 126)⟩,⟨⟨Z699,(R (R Z5176 u84 84) u112 112),Z699,Z699⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5868 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2542 121),Z6870,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3793,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),Z5413,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R u85 Z2755 85),Z7497,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4719 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5570 u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),Z6366,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7819,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z5054,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1409,(R Z5810 u127 127),Z1409,Z1409⟩,⟨(R (R Z2318 u46 46) u61 61),Z6602,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3318⟩,⟨⟨(R u71 Z733 71),(R Z5207 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5980,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6899,Z2608,Z2608⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3840,Z267,Z267⟩,⟨Z982,Z5471,Z982,Z982⟩,⟨(R (R Z1949 u46 46) u54 54),Z6232,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2821,Z7554,Z2821,Z2821⟩⟩,⟨⟨(R Z462 u12 12),Z4921,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,Z5723,Z1288,Z1288⟩,⟨Z2186,Z6412,Z2186,Z2186⟩,(R u57 Z3022 57)⟩,⟨⟨Z626,(R (R Z5087 u84 84) u127 127),Z626,Z626⟩,⟨(R u85 Z1487 85),(R Z5834 u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2384 126),Z6690,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5301,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1750 100),Z6028,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2647,Z6998,Z2647,Z2647⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u76 Z796 76) 96),Z5310,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1758,Z6038,Z1758,Z1758⟩,⟨Z2655,Z7033,Z2655,Z2655⟩⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,⟨Z987,Z5479,Z987,Z987⟩,⟨(R u104 Z1954 104),Z6250,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2830,Z7566,Z2830,Z2830⟩⟩,⟨⟨Z476,Z4937,Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5735 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,Z6424,Z2196,Z2196⟩,(R u57 Z3034 57)⟩,⟨⟨Z637,(R Z5100 u84 84),Z637,Z637⟩,⟨(R u126 Z1535 126),(R Z5840 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z5371,Z866,Z866⟩,⟨Z1817,Z6100,Z1817,Z1817⟩,⟨Z2675,Z7212,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),(R Z4179 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5499,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6292,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2878,Z7629,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z520 76),(R Z5011 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1364,(R Z5771 u112 112),Z1364,Z1364⟩,⟨Z2236,Z6512,Z2236,Z2236⟩,(R Z3120 u128 128)⟩,⟨⟨Z679,(R Z5159 u84 84),Z679,Z679⟩,⟨(R u96 Z1585 96),Z5857,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2453 u127 127),Z6808,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),(R Z5400 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6158,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2706 100),Z7317,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4655 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5551,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2080 104) u112 112),Z6338,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u57 Z2946 57),Z7756,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5039 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1387,Z5791,Z1387,Z1387⟩,⟨(R u76 Z2272 76),Z6570,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u64 Z3219 64)⟩,⟨⟨Z705,(R (R Z5182 u84 84) u127 127),Z705,Z705⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6886,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3527⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3805,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,Z5423,Z971,Z971⟩,⟨Z1911,Z6200,Z1911,Z1911⟩,⟨Z2766,Z7519,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z422 65),(R Z4904 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R Z5580 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z6378,Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z7851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5068 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u96 Z1427 96),(R Z5816 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2332,Z6632,Z2332,Z2332⟩,Z3323⟩,⟨⟨(R u71 Z745 71),(R Z5234 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1733 u36 36),Z5994,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2616,Z6932,Z2616,Z2616⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5318,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z6048,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z7084,Z2660,Z2660⟩⟩,⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z992,Z5483,Z992,Z992⟩,⟨(R u104 Z1963 104),Z6260,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2848,Z7589,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z480 76),Z4947,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1331,(R Z5749 u127 127),Z1331,Z1331⟩,⟨Z2217,Z6438,Z2217,Z2217⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z646 u69 69),(R (R Z5114 u84 84) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5845 u112 112),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2409,Z6728,Z2409,Z2409⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5380,Z882,Z882⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6110,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2684,Z7224,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z327 71),(R Z4310 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1103 85),Z5504,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2018 71),Z6300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2907 104),Z7695,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 Z526 76),Z5019,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1370,Z5776,Z1370,Z1370⟩,⟨Z2240,Z6524,Z2240,Z2240⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z689,(R Z5167 u84 84),Z689,Z689⟩,⟨(R u96 Z1635 96),(R Z5861 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 Z2473 64),Z6829,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z5405,Z926,Z926⟩,⟨Z1873,Z6170,Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),Z7398,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u112 112) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),Z5562,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6348,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),Z7765,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5046 u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1391,(R Z5798 u112 112),Z1391,Z1391⟩,⟨(R u100 Z2282 100),Z6580,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u7 Z714 7),(R Z5188 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5964,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6891,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3818,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z975,Z5429,Z975,Z975⟩,⟨(R Z1921 u69 69),Z6210,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2807 126),Z7524,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4913 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5585 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6392,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z603,(R Z5078 u84 84),Z603,Z603⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5822 u112 112) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2342,Z6646,Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u71 Z751 71),Z5275,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u36 36),Z6004,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2632,Z6956,Z2632,Z2632⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5322,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),Z6064,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2664,Z7137,Z2664,Z2664⟩⟩,⟨⟨(R Z298 u69 69),Z4062,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1058 85),(R Z5487 u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1977,Z6268,Z1977,Z1977⟩,⟨Z2854,Z7594,Z2854,Z2854⟩⟩,⟨⟨Z485,Z4961,Z485,Z485⟩,⟨Z1339,(R Z5754 u112 112),Z1339,Z1339⟩,⟨Z2224,Z6448,Z2224,Z2224⟩,Z3071⟩,⟨⟨(R Z651 u69 69),(R Z5148 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1553,(R (R Z5849 u112 112) u127 127),Z1553,Z1553⟩,⟨Z2427,Z6761,Z2427,Z2427⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5386,Z908,Z908⟩,⟨(R u100 Z1854 100),Z6120,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2693,Z7269,Z2693,Z2693⟩⟩,⟨⟨Z334,Z4566,Z334,Z334⟩,⟨Z1113,(R Z5508 u127 127),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6314,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2914 104),Z7729,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z545,(R Z5028 u127 127),Z545,Z545⟩,⟨Z1376,(R Z5782 u127 127),Z1376,Z1376⟩,⟨Z2245,Z6532,Z2245,Z2245⟩,(R u126 Z3199 126)⟩,⟨⟨Z693,(R (R Z5173 u84 84) u112 112),Z693,Z693⟩,⟨(R u96 Z1643 96),(R Z5865 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2535 121),Z6846,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z5410,Z942,Z942⟩,⟨Z1885,Z6178,Z1885,Z1885⟩,⟨(R (R Z2745 u21 21) u61 61),Z7485,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4707 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u96 Z1223 96),(R Z5567 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2119 121),Z6360,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z7805,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z588 76),Z5051,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1396,Z5805,Z1396,Z1396⟩,⟨Z2295,Z6594,Z2295,Z2295⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z722 7),(R (R Z5192 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6895,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z979,(R Z5463 u127 127),Z979,Z979⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7543,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R Z4918 u84 84),Z459,Z459⟩,⟨(R u121 Z1279 121),Z5715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,(R u57 Z3019 57)⟩,⟨⟨Z620,(R Z5083 u84 84),Z620,Z620⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5831 u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2347,Z6658,Z2347,Z2347⟩,Z3355⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5295 u112 112),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1743,Z6020,Z1743,Z1743⟩,⟨Z2644,Z6989,Z2644,Z2644⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5336,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),Z6080,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2668,Z7169,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),(R Z4154 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R Z5492 u112 112),(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨(R u7 Z1995 7),Z6282,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u87 87),Z7615,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z515 u12 12),Z4975,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1347,(R Z5760 u127 127),Z1347,Z1347⟩,⟨Z2232,Z6504,Z2232,Z2232⟩,Z3091⟩,⟨⟨Z657,(R Z5154 u84 84),Z657,Z657⟩,⟨(R Z1577 u32 32),Z5853,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2449 u112 112),Z6803,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),Z5393,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1859 100),Z6136,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2698 100),Z7279,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4618 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z5540,Z1128,Z1128⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6324,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z2926 u128 128),Z7751,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5035 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R Z5787 u127 127),Z1381,Z1381⟩,⟨(R (R Z2266 u12 12) u36 36),Z6556,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z700,(R (R (R Z5177 u84 84) u112 112) u127 127),Z700,Z700⟩,⟨(R (R u96 Z1655 96) u128 128),Z5869,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2544 121),Z6878,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5414 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1899,Z6190,Z1899,Z1899⟩,⟨Z2757,Z7498,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),Z4722,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5571 u112 112) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z7829,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5055 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1419 u12 12) u32 32),Z5812,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6614,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u71 Z736 71),Z5218,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6900,Z2610,Z2610⟩,Z3566⟩⟩,⟨⟨⟨Z268,Z3841,Z268,Z268⟩,⟨Z983,(R Z5472 u127 127),Z983,Z983⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6234,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2825,Z7555,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),(R Z4930 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1302,(R Z5724 u127 127),Z1302,Z1302⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,(R u57 Z3029 57)⟩,⟨⟨Z628,(R Z5092 u84 84),Z628,Z628⟩,⟨(R u85 Z1490 85),(R Z5836 u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2391 126),Z6692,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3373⟩,⟨⟨(R u76 Z785 76),(R Z5302 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1752 100),Z6030,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2648,Z6999,Z2648,Z2648⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33726 ok33726)
