import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s37281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 1035933474257109016) (lf 10671579287) (lf 10671579287)) (node (lf 12550815914) (lf 1103464381473275916) (lf 12550815914) (lf 12550815914)) (node (lf 130307766132901) (lf 8781541973183208931348) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (node (lf 11745419427) (lf 94565516869676) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 1103509463463952426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726093) (lf 7453250302382673575962) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 94567329038380) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 100063075024950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 891787497708175368) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032761) (lf 8560226090190170095654) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759285257) (lf 9060614228) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824083) (lf 8486529206778466173004) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 8560081960708442816524) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925))) (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 126451354222616) (lf 12953329823) (lf 12953329823)) (node (lf 35738356228145) (lf 1103483073708097556) (lf 35738356228145) (lf 35738356228145)) (node (lf 131407277777095) (lf 6789149499130388987926) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880999) (lf 819754095744565300) (lf 15637880999) (lf 15637880999)) (node (lf 15637979273) (lf 134705744511038) (lf 15637979273) (lf 15637979273)) (node (lf 131407411994831) (lf 7231952427191074488352) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 98964099989511) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 8412634134196832010298) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 666609714825691148) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 828759092620623920) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 119854821228555) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 126451891093588) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 6124994653782087483412) (lf 1810589) (lf 1810589)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8412580074508629049372) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1103509462121775126) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 7305739397988488773654) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 125353654517784) (lf 253969) (lf 253969)) (node (lf 1044936280432230536) (lf 98963563380788) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410416455883) (lf 7674476113383164837896) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583965233) (lf 8781415881189735350308) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801155093) (lf 918836587893719098) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071953480082866342) (lf 8486421113790339317824) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1513271052884082704) (lf 7674521151578461880332) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 3293449) (lf 8560172056890246201400) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 128652189499498) (lf 15944730714125) (lf 15944730714125)) (node (lf 828762948696850582) (lf 1035947769116541018) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967087265) (lf 720657308400746516) (lf 14967087265) (lf 14967087265)) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1035913684256079900) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021381) (lf 1103483074781839396) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098538) (lf 8781587010278994346006) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 1053928084040663068) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 837769593765707830) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 693629113566707720) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 828753595062485030) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 105560632983559) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864788446912544912) (lf 981890279936835648) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 7453205258689818394636) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162391) (lf 8781541999571487998020) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 837768490630152216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 66524816023577) (lf 1103466580228128776) (lf 66524816023577) (lf 66524816023577)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 3473723)))) (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1026932871938015256) (lf 1318945) (lf 1318945)) (node (lf 102816283967642) (lf 1103478675124649996) (lf 102816283967642) (lf 102816283967642)) (node (lf 9003074085041039229092) (lf 8781343815899115896854) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 981879284283686956) (lf 15503581351) (lf 15503581351)) (node (lf 14027382981) (lf 1103496269726875696) (lf 14027382981) (lf 14027382981)) (node (lf 15906480301) (lf 8560117997202043240474) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 819754097556504628) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 981884782378696758) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 8560181037701221892104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941725) (lf 8560081977201117233194) (lf 1941725) (lf 1941725))) (node (node (lf 10330428896601853558792) (lf 8053751819) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1387139475112869908) (lf 1035940072535146572) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066955) (lf 7674674273965792755724) (lf 122610245066955) (lf 122610245066955)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 8053981208) (lf 12953329809) (lf 12953329809)) (node (lf 4362592289) (lf 1103509461987557396) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 8560036930209727168534) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 85771235328024) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637815461) (lf 837768494790950964) (lf 15637815461) (lf 15637815461)) (node (lf 1908873) (lf 1103496271203270726) (lf 1908873) (lf 1908873)) (node (lf 16040911055) (lf 7453376406470775062560) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 102262635135034) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 7674512144379207122956) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 909823886718648368) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 125351842578443) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680295) (lf 119854284357718) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909938719) (lf 675621312126959636) (lf 52232909938719) (lf 52232909938719)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 918820093407363100) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1103472079396962336) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642341) (lf 8560117995003019984918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647175) (lf 9329049624) (lf 647175) (lf 647175)) (node (lf 32438613270563) (lf 8412697181293080428596) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314784459) (lf 6493920521460625080328) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7674674287159932289060) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1026922978950807610) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 981890277923520576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712333) (lf 6272586616372495335436) (lf 1712333) (lf 1712333)) (node (lf 3244301) (lf 8781541992974418231352) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 8053981191) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1107986675685179542) (lf 1035953266137808996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810641) (lf 8560009907512451268628) (lf 1810641) (lf 1810641)) (lf 3424565))) (node (node (node (lf 581639) (lf 3309929) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 8412526040109193527340) (lf 15369412773) (lf 15369412773)) (node (lf 13758931139) (lf 1103496268921569316) (lf 13758931139) (lf 13758931139)) (node (lf 131407546245291) (lf 6789122479731647971354) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433759) (lf 85770967646236) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 8043645207327418089526) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 6493974564656153624584) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007221) (lf 7674674288259443916838) (lf 2007221) (lf 2007221))) (node (node (lf 86871553228934) (lf 105562176946240) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557187619) (lf 1026926276210622528) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 6789149493632830849036) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 8781560015069509140550) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1035926877187244056) (lf 2214846487) (lf 2214846487)) (node (lf 12416639157) (lf 1103475376321282056) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 7453277320681902964756) (lf 15504007331) (lf 15504007331)) (lf 3211583)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 35736342700049) (lf 7516880920) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638576148527) (lf 1103509461450686476) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 1035922480349102124) (lf 11879637157) (lf 11879637157)) (node (lf 15638077639) (lf 134702522941496) (lf 15638077639) (lf 15638077639)) (node (lf 62129856929871) (lf 7674737332057157451802) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 98965375320116) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 1035927977370370102) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 5534689831825006821388) (lf 5436465227) (lf 5436465227)) (node (lf 2015470) (lf 8560118005998136262698) (lf 2015470) (lf 2015470))) (node (node (lf 32437539397651) (lf 9060679766) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973740181) (lf 7516897364) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867162) (lf 909804095509348364) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 7084360458003596869660) (lf 2885984291) (lf 2885984291)) (node (lf 12953518256) (lf 1103472078725873686) (lf 12953518256) (lf 12953518256)) (node (lf 131407143297191) (lf 7453250300183650320406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 100064886702104) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 8486367063997741006900) (lf 12416589961) (lf 12416589961)) (node (lf 58829174317131) (lf 1103509465611436106) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856913489) (lf 8781587015776552484896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 100064618741814) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 981886980865081402) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 5682272791614206427148) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 125353654681700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93696104703966975552176150) (lf 125352379449430) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827035) (lf 6051225691885624573972) (lf 1827035) (lf 1827035)) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 85769960718364) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161633475) (lf 134700912328736) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 7453367393773962166294) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 810733704162213916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 1026919678603984948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 5903633718300100444168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 8560181053094384680996) (lf 2023669) (lf 2023669))) (node (node (lf 98966516703378) (lf 102263910432826) (lf 98966516703378) (lf 98966516703378)) (node (lf 11216124835161333661712) (lf 981890277923536960) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 8560226100085774745656) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 810733698323546136) (lf 86322065875085) (lf 86322065875085)) (node (lf 31339772813337) (lf 125352379547748) (lf 31339772813337) (lf 31339772813337)) (node (lf 1859683) (lf 7453223277486374420500) (lf 1859683) (lf 1859683)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 819749698234925100) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 1103483074916057126) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 6272640667264605274138) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 864791191529979958) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 8560009900915381501960) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147447) (lf 891803990382592038) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 112159246647372) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 1053947873438023744) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 7305676342096147333132) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162395) (lf 8191291228506517274698) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 1026920777309929496) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 1103489669972656136) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 7453313349478921994260) (lf 1876069) (lf 1876069)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808763408) (lf 119854821228568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732417495893935505438) (lf 1103472078591655956) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 56631493189671) (lf 6493992586751244533782) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589991) (lf 7084369478396991160372) (lf 12416589991) (lf 12416589991)) (node (lf 1712325) (lf 1103503966845255736) (lf 1712325) (lf 1712325)) (node (lf 13503521126143666798638) (lf 7674593220167616217120) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14027202705) (lf 1053941278180196404) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907596) (lf 100063612108854) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 6124985642184786214924) (lf 5302214727) (lf 5302214727)) (node (lf 991345) (lf 7453376411968333201450) (lf 991345) (lf 991345))) (node (node (lf 85231410240267290920763402) (lf 119855828041818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098979476296319124) (lf 1035953265466703956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810651) (lf 8781541968785162420236) (lf 1810651) (lf 1810651)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 819740901605031964) (lf 11476967587) (lf 11476967587)) (node (lf 106115221553312) (lf 1103489670912180246) (lf 106115221553312) (lf 106115221553312)) (node (lf 8781695141208057757862) (lf 7305703369191469744150) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 105562444922904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828759099600830600) (lf 8412634130898297126964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 5460866824533992112136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 6494019616045590200356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 100064618807350) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1035930176393625658) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 6789077436038792790028) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 999900278654746680) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539877081226) (lf 126452897874022) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802102669479) (lf 128650914381910) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 7453178241490100633620) (lf 14967070927) (lf 14967070927)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 8486529180390187106332) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128323) (lf 1103509462792863776) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 85771235786780) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 1053941276368257076) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 675614715057192968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 7674611237864660615206) (lf 2023651) (lf 2023651))) (node (node (lf 47830836387863) (lf 918839882200645639) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460909) (lf 105561170034752) (lf 12953460909) (lf 12953460909)) (node (lf 6107586627) (lf 6272613637970259607564) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 936857579513495614) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 85769423388696) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279136281) (lf 128650914431082) (lf 66524279136281) (lf 66524279136281)) (node (lf 7181492323) (lf 7674593213570546450452) (lf 7181492323) (lf 7181492323)) (lf 3309881))) (node (node (node (lf 1188959098322862084) (lf 3162479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 864785693971841068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1103509463195516966) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 7674593216869081333786) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 94567328825388) (lf 5435957261) (lf 5435957261)) (node (lf 11068262641749675245580) (lf 1026920777310175286) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 7305676339897124077576) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 7674728331454972461094) (lf 2023655) (lf 2023655))) (node (node (lf 31338296188951) (lf 112158239719435) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 112158239785036) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 6789194529629104635916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293467)) (node (node (lf 6375858207) (lf 102262634922008) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629418) (lf 1103503963624030216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 7453367392674450538516) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1053947873035026456) (lf 14966579355) (lf 14966579355)) (node (lf 12550815898) (lf 1103472078054785036) (lf 12550815898) (lf 12550815898)) (node (lf 128108474179749) (lf 7674755343157132083220) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 12282290339) (lf 94566053740588) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 1103483075587145776) (lf 15503777987) (lf 15503777987)) (node (lf 15906726061) (lf 7674611231267590848538) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 94567060668460) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 100063611895862) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 909801896486092808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1693419988264484920) (lf 792726997066711082) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 31338296188937) (lf 7516880907) (lf 31338296188937) (lf 31338296188937)) (node (lf 6863008549520194945170) (lf 1026932872743518284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275482) (lf 7231952416195958210572) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473693))) (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 106113677893777) (lf 126451891093528) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356228129) (lf 134700107022356) (lf 35738356228129) (lf 35738356228129)) (node (lf 131407277777063) (lf 747680005676646422) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637733513) (lf 819754096281436212) (lf 15637733513) (lf 15637733513)) (node (lf 1908945) (lf 1103496271069052996) (lf 1908945) (lf 1908945)) (node (lf 131407411994799) (lf 7305739403486046912544) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 98965107179572) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 918836586081779770) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 7231790286609372577804) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 7305739412282139934768) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 119856096542810) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930791) (lf 128650377510996) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832738461) (lf 6272568606372032331796) (lf 14832738461) (lf 14832738461)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8633941003393546321948) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1103483074110750746) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 7453313350578433622038) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385041) (lf 126452897726488) (lf 385041) (lf 385041)) (node (lf 1044936280432214152) (lf 98964100251700) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 129206509478091) (lf 5534689829625983565832) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 792723698531827748) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 102263910203450) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 918839884616663104) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 5903651734897633214476) (lf 14027448525) (lf 14027448525)) (node (lf 3326217) (lf 7453376419664914595896) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 128651921129578) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986675685277862) (lf 1053962167089184858) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827025) (lf 7231844334202947633172) (lf 1827025) (lf 1827025)) (lf 3326257))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 1053928082228723740) (lf 11611185285) (lf 11611185285)) (node (lf 11953868503918561476612) (lf 134701180764196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545428901930) (lf 6051252716781923729434) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 85770967580700) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 837769594302578742) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 7305604282303086018568) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7231952430489609371686) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 105562176880704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 8486529200181396406336) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 738667308863750156) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7674755369545411149892) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 864790088797028376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11511056563710617616408) (lf 1103469878763061256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15369789603) (lf 6789194534027151147028) (lf 15369789603) (lf 15369789603)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 18144022470681) (lf 112157702848536) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356244535) (lf 1103483073171226636) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003056068993060733092) (lf 6051252714582900473878) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 614411) (lf 3473779) (lf 614411) (lf 614411)) (node (lf 15503646887) (lf 981879284820557868) (lf 15503646887) (lf 15503646887)) (node (lf 1630405) (lf 1103503966308384816) (lf 1630405) (lf 1630405)) (node (lf 1067481769849749676) (lf 909811792090742810) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879456909) (lf 837768496066019380) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 8486529194683838267446) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 7674755336560062316552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16376496348) (lf 8781442906086034505770) (lf 16376496348) (lf 16376496348))) (node (node (lf 10330428900450345582600) (lf 9329115220) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387137825643986964) (lf 1053954470507790412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 8191183108030599725068) (lf 122610245066907) (lf 122610245066907)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 774704905331245084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35737953509409) (lf 1103512760522489876) (lf 35737953509409) (lf 35737953509409)) (node (lf 127008828350631) (lf 6494019608349008805910) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 94560952975371) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416491657) (lf 7527136372163099492404) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476048404616) (lf 1103509465343000646) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040911023) (lf 7674737335355692335136) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 918834388870463542) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 981886979388653626) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 8191020978444014092300) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 936845484885524528) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 125353654616164) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 119854821228630) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913148743045081579550) (lf 7674521155976508391444) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 918820093944234012) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1103473178908606496) (lf 13624729795) (lf 13624729795)) (node (lf 1621357445551800420) (lf 891795194289569814) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 385055) (lf 8053260295) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 981883682330198068) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 6789068426640514777096) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 891802890870964260) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 1053944576715079738) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333678124) (lf 1053947873035190336) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432081) (lf 6493947545257412608012) (lf 14027432081) (lf 14027432081)) (node (lf 3260685) (lf 7674755362948341383224) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305586188) (lf 9060679792) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1107986125593821334) (lf 1035953266674679908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810593) (lf 6272631656766815633428) (lf 1810593) (lf 1810593)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 810742498443296812) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 1103509463061299236) (lf 15369543875) (lf 15369543875)) (node (lf 130307900137643) (lf 7453205266386399789082) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695903) (lf 85769960259595) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 8412580088802280210486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 6789122469836043321352) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 8191183122324250886182) (lf 2023543) (lf 2023543))) (node (node (lf 100065692762246) (lf 105561169854475) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959873587) (lf 8634112159970596012096) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 747674508118507532) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 8781587036667273412678) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 98963563118616) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 828743699457835028) (lf 15772442819) (lf 15772442819)) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3375437) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 8053751832) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96111964126363120197550110) (lf 1103464382010146836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 7674566193072293806102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 1053936878321745964) (lf 12416508069) (lf 12416508069)) (node (lf 14027382921) (lf 1103489673193881656) (lf 14027382921) (lf 14027382921)) (node (lf 62129856897071) (lf 8781541976481743814682) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 981883684142137396) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1035927977907241014) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 5682263784414951669772) (lf 5436465223) (lf 5436465223)) (node (lf 2015454) (lf 891806189405847594) (lf 2015454) (lf 2015454))) (node (node (lf 50031738724379) (lf 8053768203) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 8053768276) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253801626) (lf 8560172032700990390284) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 8412526031313100505116) (lf 2886000675) (lf 2886000675)) (node (lf 12953518240) (lf 1103475377260806166) (lf 12953518240) (lf 12953518240)) (node (lf 135805189808295) (lf 7674611229068567592982) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 102263909990424) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637881009) (lf 8633941016587685855284) (lf 15637881009) (lf 15637881009)) (node (lf 50032947060803) (lf 1103509466014089296) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 6789149506826970382372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 100063074762763) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 981886981401952314) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 6051207673089068548108) (lf 14966972615) (lf 14966972615)) (node (lf 3416479) (lf 8781541988576371720240) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 126452897808486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107957927) (lf 126451354222678) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 6272586620770541846548) (lf 14967070879) (lf 14967070879)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 85769423863836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 1103489671583268896) (lf 15235375299) (lf 15235375299)) (node (lf 15638257893) (lf 7674728322658879438870) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187979) (lf 819740903416971292) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 1026919679140855860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 6051207670890045292552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007267) (lf 8781541981979301953572) (lf 2007267) (lf 2007267))) (node (node (lf 98966046916740) (lf 102263642062906) (lf 98966046916740) (lf 98966046916740)) (node (lf 11879702701) (lf 1026926274868330560) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 8781587028970692018232) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 819740897712504856) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279136309) (lf 1053968764158951526) (lf 66524279136309) (lf 66524279136309)) (node (lf 6913040483) (lf 7674584206371291693076) (lf 6913040483) (lf 6913040483)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 837764096207568940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 134701314981926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 129207851638955) (lf 6789149501329412243482) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 864791192066850870) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 738665109840494600) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 909818389160509478) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 112157702848523) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 1053947873974894656) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 7453250294686092181516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 8781587038866296668234) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 100063074762776) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115755) (lf 1103490769484300296) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731139264581) (lf 7674674278363839266836) (lf 57731139264581) (lf 57731139264581)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 1138821) (lf 1138821)) (node (lf 10625612834976674545680) (lf 1035953265466703896) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11732417495893667069982) (lf 1103473178103300116) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7305649325995941199894) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 8043600170231632674868) (lf 11879637129) (lf 11879637129)) (node (lf 15638077637) (lf 1103509464403476536) (lf 15638077637) (lf 15638077637)) (node (lf 13503521126143398363182) (lf 7453250305681208459296) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 98965107114036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 8633941019886220738618) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 6272559594774731063308) (lf 6375989323) (lf 6375989323)) (node (lf 991297) (lf 8560181056392919564330) (lf 991297) (lf 991297))) (node (node (lf 85232590831888008332066826) (lf 119854284357643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 125351842578516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853197) (lf 8560199054298754662412) (lf 14832853197) (lf 14832853197)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 819740902141902876) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1103490770423824406) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7674638250666331865110) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 112159514787864) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044936280432230564) (lf 918833287546896436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291179273090748661770) (lf 630578718783406088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161873) (lf 765702100767555620) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122323) (lf 100063611633675) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 1035930176930496570) (lf 11745452199) (lf 11745452199)) (node (lf 1513254010252525584) (lf 7231799293808627335180) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3211529) (lf 1044936275599540280) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 126451891093515) (lf 1286173) (lf 1286173)) (node (lf 135802102669463) (lf 8053981270) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070879) (lf 6272613642368306118676) (lf 14967070879) (lf 14967070879)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 1026906484464451612) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 1103473179177041956) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076604459) (lf 8781541974282720559126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 85771235803164) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 1053941276905127988) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8781415882289246978086) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 105558753935371) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 8412697187890150195264) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 6789122472035066576908) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 1071965570347876414) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 85769960259608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35737953542169) (lf 1103458883646619656) (lf 35737953542169) (lf 35737953542169)) (node (lf 6913024067) (lf 6494019607249497178132) (lf 6913024067) (lf 6913024067)) (lf 3359035))) (node (node (node (lf 1188963496369373188) (lf 3244399) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 864785694508711980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027664488512300269574) (lf 1103478677137915946) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1062978719843958954) (lf 6494019610548032061466) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 981879282806915083) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458404) (lf 100063075008566) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 7453250292487068925960) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023607) (lf 7453376409769309945894) (lf 2023607) (lf 2023607))) (node (node (lf 31337759301641) (lf 112159515148364) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388643) (lf 112157702930508) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 792710504392294412) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 10805829787) (lf 918839882200645656) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629402) (lf 1103509461182251016) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 7674728321559367811092) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 105560632983576) (lf 14966579351) (lf 14966579351)) (node (lf 12550750362) (lf 1103473177566429196) (lf 12550750362) (lf 12550750362)) (node (lf 130307497435301) (lf 8781587009179482718228) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 94565516886060) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 134701986070576) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 792718200973688858) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 94566053412875) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 7453367386077380771848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007277) (lf 7453277332776530870314) (lf 2007277) (lf 2007277))) (node (node (lf 10330320810210796666888) (lf 9329049684) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482805) (lf 1026932873280389196) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 7305739392490930634764) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 128650377510936) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 1103490770289606676) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608413863) (lf 7674593214670058078230) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416589989) (lf 8412553066105004310580) (lf 12416589989) (lf 12416589989)) (node (lf 1712265) (lf 1103509465208782916) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 8560118000500578123808) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 98964099989515) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 918836586618650682) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7305577262904345001996) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 7674674293757002055728) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 1035953267949748324) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 128650914381908) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 6493929535256949604372) (lf 1826911) (lf 1826911)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 864776897878818844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1103496268250480666) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 7674674279463350894614) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 128652189450264) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 98963563397172) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 5682263782215928414216) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 8560081973902582349860) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 102263910219834) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 918839885153534016) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448525) (lf 6051225687487578062860) (lf 14027448525) (lf 14027448525)) (node (lf 3178765) (lf 7674737348549831868472) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635348) (lf 128650914381835) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107986675685277846) (lf 1053962167626055770) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826977) (lf 7453205263087864905748) (lf 1826977) (lf 1826977)) (lf 3375413))) (node (node (node (lf 188423) (lf 3178857) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1053928082765594652) (lf 15369347237) (lf 15369347237)) (node (lf 11953940561512599404548) (lf 1103489671851704356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630361895557480490) (lf 6272613645666841002010) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 85769423388683) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 7527136373262611120182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 8559982879317617229832) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108019663920054450) (lf 7305739406784581795878) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 105560632983563) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 8634103152771341254720) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 7453223273088327909388) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277079) (lf 7674755370644922777670) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 918833285130780696) (lf 1302559) (lf 1302559)) (node (lf 11511308769138242404376) (lf 1103472077786349576) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15772475619) (lf 792714902438805524) (lf 15772475619) (lf 15772475619)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 112158239719448) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356244511) (lf 134699570151436) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074083391570215076) (lf 6493974572352735019030) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 1026915280557473836) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995717) (lf 1103509463866605616) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 7674728324857902694426) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 864790093830291508) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125901) (lf 1026920778115612726) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 8560199052099731406856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577847519) (lf 7305739408983605051434) (lf 16577847519) (lf 16577847519))) (node (node (lf 1269787) (lf 9060614230) (lf 1269787) (lf 1269787)) (node (lf 1387139475112755220) (lf 1053954471044661324) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 8560117989505461846028) (lf 122610245001371) (lf 122610245001371)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 774704905868115996) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 1103466581167652886) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941383) (lf 6789167513528898502678) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 94567328481304) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637880997) (lf 8043645206227906461748) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 1103512763877933126) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 8781541979780278698016) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 102262098280506) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8559955859918876213260) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 125353386246244) (lf 120409073901723) (lf 120409073901723)) (node (lf 65425170161703) (lf 1035953265466703958) (lf 65425170161703) (lf 65425170161703)) (node (lf 1576312102422429726) (lf 8559964871516177481748) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3244383) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 1026906483659014172) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 1103478676466827296) (lf 14161600707) (lf 14161600707)) (node (lf 1621361843598311524) (lf 999881586957074454) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 647199) (lf 9060679704) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 981883682867068980) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 7674512142180183867400) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 7674728330355460833316) (lf 679987) (lf 679987))) (node (node (lf 810733704834072708) (lf 102263641997370) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124826914795126800) (lf 105560633147456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 6789095450437302304780) (lf 14027432081) (lf 14027432081)) (node (lf 3293453) (lf 8560199078488010473528) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 8053981195) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 1053967664647323748) (lf 1515577) (lf 1515577)) (node (lf 1712289) (lf 6493992585651732906004) (lf 1712289) (lf 1712289)) (lf 3506485))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 810742498980167724) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 1103512761596231716) (lf 15369609413) (lf 15369609413)) (node (lf 131407411962059) (lf 6272631660065350516762) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 85771236081692) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 8486367065097252634678) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 7231844327605877866504) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 8560118003799113007142) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066162565254) (lf 105562445381696) (lf 100066162565254) (lf 100066162565254)) (node (lf 3691405347) (lf 1035933474928508992) (lf 3691405347) (lf 3691405347)) (node (lf 186922681532436) (lf 7453232280287582666764) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490073) (lf 8781650087062056714310) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 98964099989528) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 1103483072902791176) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 7231952420594004721684) (lf 15772442787) (lf 15772442787)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 7516897304) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732417495893935570990) (lf 1103466581033435156) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029942616103) (lf 8560009908611962896406) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 1053936878858616876) (lf 11208532105) (lf 11208532105)) (node (lf 1908935) (lf 1103490772705525816) (lf 1908935) (lf 1908935)) (node (lf 61030076833839) (lf 8781587012478017601562) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879587985) (lf 1026919680415924276) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1053942375879884854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 5903624713299868942348) (lf 6376005711) (lf 6376005711)) (node (lf 1949918) (lf 936842186350641194) (lf 1949918) (lf 1949918))) (node (node (lf 50031738740763) (lf 9329115222) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 119854284357716) (lf 101716973625493) (lf 101716973625493)) (node (lf 990912328639266970) (lf 7453376395475658784780) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 810733702350274588) (lf 6644097059) (lf 6644097059)) (node (lf 12953452704) (lf 1103478675795738646) (lf 12953452704) (lf 12953452704)) (node (lf 9076870068535266394310) (lf 8191120063133374562326) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 105557411430407) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637815433) (lf 864790092018352180) (lf 15637815433) (lf 15637815433)) (node (lf 58829979623499) (lf 1103512764549021776) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211025) (lf 747687702258040868) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 100064887177270) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 1026922977138868282) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 6272568601973985820684) (lf 16040714439) (lf 16040714439)) (node (lf 3514795) (lf 7674755358550294872112) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 126451354222603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101717107957911) (lf 126451891093590) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 6493947549655459119124) (lf 1827023) (lf 1827023)) (lf 3506477))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 85769960734748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1103490771094913056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908967) (lf 7453376400973216923670) (lf 1908967) (lf 1908967))) (node (node (lf 1187975) (lf 837755301926486044) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 1035926877858742324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 6493929528659879837704) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007251) (lf 6789167522324991524902) (lf 2007251) (lf 2007251))) (node (node (lf 810733704834072708) (lf 102262634921995) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783085) (lf 1053947873035206720) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 936856480001851454) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 864776894657298456) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953558553) (lf 1053968764695822438) (lf 35737953558553) (lf 35737953558553)) (node (lf 7181475939) (lf 6272640663966070390804) (lf 7181475939) (lf 7181475939)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3506539) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 837764096744439852) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103489671985922086) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 747682204699901978) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 94563637493771) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 918834387058524214) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 6789149491433807593480) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 936839987327385638) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301653) (lf 112159515082828) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170915) (lf 105561170247744) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 8560054939110678544396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244315)) (node (node (lf 4228112407) (lf 100063611633688) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 1103492968507588616) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 8191183112428646236180) (lf 55531981545509) (lf 55531981545509)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 125351842578456) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732412989545260630046) (lf 1103475377126588436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 7453223278585886048278) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815463) (lf 8412535051706494795828) (lf 15637815463) (lf 15637815463)) (node (lf 1908933) (lf 1103512762938409016) (lf 1908933) (lf 1908933)) (node (lf 13503516619794991923246) (lf 7674638256163890004000) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 98963563118603) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 864793390553235514) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 6493920523659648335884) (lf 7449731147) (lf 7449731147)) (node (lf 925761) (lf 8781541985277836836906) (lf 925761) (lf 925761))) (node (node (lf 85232590957989897477251082) (lf 119856096477274) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098977826827436180) (lf 125352379449428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853149) (lf 5682272796012252938260) (lf 14832853149) (lf 14832853149)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 837755300114546716) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1103492969447112726) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 828744798969462806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 9328820248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044931881714614408) (lf 918833288083767348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99740291233317385788735498) (lf 7231754255613330292744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161841) (lf 7453250307880231714852) (lf 7584161841) (lf 7584161841))) (node (node (lf 29139004497941) (lf 100064887242806) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 1053944575440011322) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 7305586270103599759372) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3227913) (lf 7453367412465659838520) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 126453166309478) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 1026940569324912730) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 6493974571253223391252) (lf 1827037) (lf 1827037)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1026906485001322524) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1103475378200330276) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 7674755344256643710998) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 981870490002604060) (lf 1302667) (lf 1302667)) (node (lf 129204227498147) (lf 98964100481076) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7674521149379438624776) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 6789194543922755797030) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751766673) (lf 8634058116775067467840) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 720652910354235404) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 936859778536783934) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 94566053412888) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 66524816023605) (lf 1103463281693196296) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504023779) (lf 6789167512429386874900) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 1188963496839159814) (lf 3260783) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 918828889500385324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 1103483075184492586) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071985919098699946) (lf 6789167515727921758234) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 100063611879478) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301325) (lf 8781415865796572561416) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 8781541983078813581350) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 125351037141003) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 112158239801420) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 10805829783) (lf 105558888153112) (lf 10805829783) (lf 10805829783)) (node (lf 1414162721943142426) (lf 1103512759717183496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 7453376399873705295892) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 999887088878043286) (lf 105561169854488) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 102816283967642) (lf 1103475376589717516) (lf 102816283967642) (lf 102816283967642)) (node (lf 9003074085041039229124) (lf 6272586621870053474326) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 12282355879) (lf 94566053756972) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 1103489672657010736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 7453277323980437848090) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 94567329103916) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577771) (lf 981884781841825846) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 7674728314962298044424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007261) (lf 7674638261661448142890) (lf 2007261) (lf 2007261))) (node (node (lf 10330428900450345598996) (lf 9060679764) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1387139475112869924) (lf 1035940071998275660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558295504352788506) (lf 7453313345080875483148) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522845))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 128650914381848) (lf 12953329821) (lf 12953329821)) (node (lf 4362592305) (lf 1103496267847827476) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526599) (lf 8191102048734865047574) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879620745) (lf 837768494254080052) (lf 11879620745) (lf 11879620745)) (node (lf 15638077577) (lf 1103492972668338246) (lf 15638077577) (lf 15638077577)) (node (lf 16040943791) (lf 7674728328156437577760) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 98965375615028) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 102262098264122) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7453151215494289850380) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 891809487940730928) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 125353386180708) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 8053981268) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909938767) (lf 6789077440436839301140) (lf 52232909938767) (lf 52232909938767)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 864776898415689756) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1103509462390210586) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 8191183113528157863958) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385035) (lf 9060614168) (lf 385035) (lf 385035)) (node (lf 32438747504683) (lf 98964100268084) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206375243971) (lf 5903624711100845686792) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 7305739405685070168100) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 981886982677020730) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 105558888316992) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712335) (lf 6125012663782550487052) (lf 1712335) (lf 1712335)) (node (lf 3195149) (lf 8191246182614638837816) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 128652189565034) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076626847213796245654) (lf 119854821408858) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966988961) (lf 7674566191972782178324) (lf 14966988961) (lf 14966988961)) (lf 3391797))) (node (node (node (lf 319495) (lf 3228009) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 85769960947740) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565910645915652) (lf 1103490771363348516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407546245323) (lf 6493974574551758274586) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695879) (lf 85771236016156) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 864791189785149494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 6051252706886319079432) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007269) (lf 7453313359374526644262) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 105562445316160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 1026926275673751616) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647124) (lf 8560027917512914272268) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293463) (lf 8191264204709729747014) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1026919677798285336) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719541) (lf 1103473177297993736) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 7231916391796985692180) (lf 15504007363) (lf 15504007363)) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3260747) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 125351037141016) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211759) (lf 1103496267310956556) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074085041038983332) (lf 6789122477532624715798) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 1026915281094344748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712327) (lf 1103512762401538096) (lf 1712327) (lf 1712327)) (node (lf 62129856929895) (lf 7453376403172240179226) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 918833289358835764) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 1026920778652483638) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8560289124092278980616) (lf 1695823) (lf 1695823)) (node (lf 16510730462) (lf 7674674290458467172394) (lf 16510730462) (lf 16510730462))) (node (node (lf 32437673631771) (lf 9329049686) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973740197) (lf 112158240014412) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253867210) (lf 891789696731430924) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 6715425576528734748700) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 1103469879702585366) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 7305676347593705472022) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 98965375057944) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637717129) (lf 8412580087702768582708) (lf 15637717129) (lf 15637717129)) (node (lf 50033081294923) (lf 1103496271471706186) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211049) (lf 7674755349754201849888) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 102262635151418) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 7453376415266868084784) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 125352379449355) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407855638) (lf 125351842578518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967070927) (lf 8781325800401094754324) (lf 14967070927) (lf 14967070927)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3277151) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 85769423847452) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1103483074513403936) (lf 15235342531) (lf 15235342531)) (node (lf 1621361844068098150) (lf 1044917583901868054) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 647215) (lf 9329115160) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 8486529193584326639668) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 8559955857719852957704) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 7453376408669798318116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85771907383428) (lf 102262098051083) (lf 85771907383428) (lf 85771907383428)) (node (lf 11216124835161333678096) (lf 105561170018368) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712273) (lf 7231817308207136849932) (lf 1712273) (lf 1712273)) (node (lf 3326221) (lf 8191291218610912624696) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 9329115248) (lf 88521223397517) (lf 88521223397517)) (node (lf 35737953558581) (lf 1053967665184194660) (lf 35737953558581) (lf 35737953558581)) (node (lf 122060556337312) (lf 738671706910261268) (lf 122060556337312) (lf 122060556337312)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 819749697698054188) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 1103478676869480486) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962027) (lf 6493992588950267789338) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 810742500255236140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8633941017687197483062) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 7674566185375712411656) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147479) (lf 8781478932684030279718) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 112157702848519) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405331) (lf 1035933475465379904) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470535) (lf 6494019602851450667020) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522841) (lf 8781695123058330501190) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 864791188308672536) (lf 2080595991) (lf 2080595991)) (node (lf 105565532897460) (lf 134699301715976) (lf 105565532897460) (lf 105565532897460)) (node (lf 8634112179769926238370) (lf 7305739396888977145876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 8053768216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893935570974) (lf 1103469879568367636) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 57731273252903) (lf 6272631657866327261206) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637733541) (lf 94566053969964) (lf 15637733541) (lf 15637733541)) (node (lf 1630345) (lf 1103496270263746616) (lf 1630345) (lf 1630345)) (node (lf 13503521126143666995278) (lf 6789149504627947126816) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14027071633) (lf 1035926879670681652) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907620) (lf 1053942376416755766) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 6051198665889813790732) (lf 7449747535) (lf 7449747535)) (node (lf 16510730462) (lf 7674728333653995716650) (lf 16510730462) (lf 16510730462))) (node (node (lf 50031738707987) (lf 1026940568519524363) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098979476296319140) (lf 119854821228628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 999919527894007962) (lf 8560181039900245147660) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 810733702887145500) (lf 11208532131) (lf 11208532131)) (node (lf 106115221553312) (lf 1103483073842315286) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394278) (lf 792716001950433302) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 105557411430411) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637880969) (lf 864790092555223092) (lf 15637880969) (lf 15637880969)) (node (lf 50033081278531) (lf 1103512766159634536) (lf 50033081278531) (lf 50033081278531)) (node (lf 7584210993) (lf 7674593222366639472676) (lf 7584210993) (lf 7584210993))) (node (node (lf 7748434236364146507923) (lf 100063611633671) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 1026922977675739194) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 6493929530858903093260) (lf 16040845519) (lf 16040845519)) (node (lf 3547567) (lf 891813885987242040) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 126453166243942) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107859607) (lf 128650377510998) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826975) (lf 6789095454835348815892) (lf 1826975) (lf 1826975)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 981870488190664732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1103496268653133856) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 7674737329858134196246) (lf 1908965) (lf 1908965))) (node (node (lf 1302673) (lf 85767544340491) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 1035926878395613236) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 6789077433839769534472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007219) (lf 765703200279183398) (lf 2007219) (lf 2007219))) (node (node (lf 98966516703364) (lf 102263910498362) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953460911) (lf 105560633163840) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 8781343810401557757964) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 909835981346619454) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 1026906483658555416) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023607) (lf 126451891175526) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778806307) (lf 6789149498030877360148) (lf 6778806307) (lf 6778806307)) (lf 3277113))) (node (node (node (lf 9739988966106397196292) (lf 3539307) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 8633941012189639344172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1103496269055787046) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690218) (lf 7453232287984164061210) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 94567328809004) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 918834387595395126) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 765686707604766728) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 999890383050096678) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 112159246712908) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 112157702914124) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 8781415867995595816972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277083)) (node (node (lf 6375596055) (lf 102262098051096) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 1103496267042521096) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 8560117993903508357140) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 125352379449368) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 1103478675661520916) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 7674584207470803320854) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8486322028001467220020) (lf 12416508041) (lf 12416508041)) (node (lf 1613961) (lf 134704133701694) (lf 1613961) (lf 1613961)) (node (lf 16040943847) (lf 8781442900588476366880) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 98965375549492) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 864793391090106426) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 6789068428839538032652) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 8560199070791429079082) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 119855828107354) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296204436) (lf 126451354222676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810637) (lf 5903633724897170210836) (lf 1810637) (lf 1810637)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 837755300651417628) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1103496267982045206) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7231952421693516349462) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 119856096296984) (lf 139275) (lf 139275)) (node (lf 1044936279761125512) (lf 1026919677798547508) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 113813212455107) (lf 7453115184498247565320) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454063665) (lf 8560054952304818077732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 864793392365174842) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 102262635364410) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099088) (lf 7453160222693544607756) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3260681) (lf 7674728341350577111096) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 128650377510923) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 1026940569861783642) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967087313) (lf 6789122476433113088020) (lf 14967087313) (lf 14967087313)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1035913683719208988) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128261) (lf 1103478676735262756) (lf 46734412128261) (lf 46734412128261)) (node (lf 1630363545429098570) (lf 8191264178321450680342) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 1026906486276390940) (lf 1433739) (lf 1433739)) (node (lf 129205167038635) (lf 8412553067204515938358) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8559964864919107715080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7674638259462424887334) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1053947875249963072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460881) (lf 981890279399964736) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7231844329804901122060) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 7453376426261984362564) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 819754091852234776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 66524279119897) (lf 1103464381204840456) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772459235) (lf 765693304674533396) (lf 15772459235) (lf 15772459235)) (lf 3440955))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 918828890037256236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 1103496269324222506) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726117) (lf 765696603209416730) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 94565516541963) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 1035927976699150390) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 8560117987306438590472) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147497) (lf 7674755353052736733222) (lf 8121147497) (lf 8121147497))) (node (node (lf 31338296188949) (lf 128649974677515) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824099) (lf 981896877006602316) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 7674638245168773726220) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 14966595743) (lf 1026926274868150296) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 1103463281961631756) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 7674737328758622568468) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p37281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a43d350c58d12140a03ec0fd00f9421e3d388a30fd2106283ac5a720ea107282ec32f0831121e03884868fdf21443f747a1865e019c0f8905d210d1de63bc87a0a1871b6c38948118fe220423b8c8a10ee1430604280f705ee011404e50bf806611ca85ec1fd01dd42ee01a8472a0a314dc8534ff1a0a20b527c8c0911f21034606886b91fe142e6299863e84f3019c13c50638b5a0344831884e8eaf1d5c06850b78232149c07750b5823214a407750b386ae03ba82ed05d0fd542c60319016a15f1ae429e50ad80e205a2855c7fd0e7121864438860a11f1104847501fa03e03427fbc3291fed42a63ff880b9146202a810c091066a03ba26ac09309a91d4603180d10ea2228439c8079000e3fe2400c0d12042057a3aac0d10ea21d5445088910e72200403b800908f5428e06887510eaa228444887391002428c23d44d981261362853c06f066e03ba850c1f1010e4282852c0632147002403c50038756400a850c1230756411a84fc2d50022066284ad09509b1427601d80a0a13703f428c8726a1331444031844108f91cf6031847c884f1cf444887bd084d425e40e853c884f109c1a75095805203ba3adc75b01a1424e068875111421ce403c509180c605dc0af508f8cb612f2846d04b10411c9e0318726a1170bc41a4506782ee419a844c75101a13fc67f8834e9ff33fe413c5075a0ea0342443c8a5110e1b3a83ec06320f9421e1fa8412a10b412c3de50839fde01f2840c0fb20ff018c03e507d807e01d283dc17701f60c8c801507980c6010403b5077884a0d3a801c063205a21443d082770022001c801502d80c61d043b3902ca03f407c13e50758eae1fb643f87eca00f03448038218a017005c068900b0e451eb642887aca0e701b410281688ff322443fc48078fe2201a3bcc8510ef141c67f290568f331e6406847538ea60342806c3f501a240340cc4f9b81a23e6c29d506f81a214fc7cdcf9b0ea141b68268212a0d7412c3a442d187ea0b42834c08905a11f7645287dca0cf018c07d81e904260574812878ca0cb209c3f8874e8e9b1eb4428874ca07f0234085830f207d418e43f8756907f229441f48979132225a3acc75901a120ae452882aa0c30d9c1c4505f86ce0fea82ec8910f3a3fda82dc291078541661138434a0af0d9c1c3505588723fb60848feca0a714ac0774731820e1cc2822c36720894146068900b0f4d1e9645087a4a09f22443ce504d8f1a412e448873ca09305dc109504780ca03448108162a08b0e1c7ef83fa8fb7229c3ed50438f4e40a41a6474791461d1a7f9cff3069941062fd8ffd8d9e3ff442a503f80ae02d281ec8a30f4d407e80f879ca077089c21c503180ce40c281cc1e7037e406e068809f0f331d4445087448e63023402780b48e5b201c06887310eb51c863cc87a10e421cb439c8805203540de3aa80d08e4f03443a887550e421c9c39c88012037406c03c503591222002819c7a110a22012818c23304f140be220857309011d8e03280fd02f603443a887550e421c9c39c8763205b01d4002815ca05702741a487472053228c3dd502781261494077501da03a0342812c8910ec5408e080842b1fe940863b1901f91221d5280ec7571f4e05723e0c72d0f81406e004847c9fdb02340e98fec8ec322843b0501980ca00fc07d8177202f01d47f7c0d11fde1ce23bbc87f0eed3ffe7ff8798a02b07bc0ae501388560d22808c8a10f31403e45187728ffb22843fe500d8ee6402e4518752a0131e2410a50079fde1e220dac08f0369401609281668ecb1d9443f879ea007057403a90018ec23ffe45087388ebb228c3ae4ffd914e22127d2c0931f493fee39687a090df22944374ff98f42034439687588373023c0dc4ff7846609da0dcc12d03713fd61a48ff381a23fc63dc8fef91421d427f6c05501693fae1348b888fab023c0dc47378e6e1f527efcfdf0fb53fa6055850c9fcf064c0e24fe5912a1f1e45287c69fc71ba41b883989fc308ec01b47d1914e1f427efc8a70f893f762aa85669fb7056c1d7488991121b3a7ecc781105b2264416483d907a229c3be4fd782b61cce2c1883f0e661db641b85748e6b1cd43b64fd5908a214c3f14fd390523f46453883c9f9f064c1fe4fcd8b061b3c420889911113f2e4148835914e20d27e4c403080a0dfc1734fc787123f163e68fc38e6a20c42b34fc187123efe3c087c991321f227dec6f70ae93eee2ab85829f73168c055822503bd3ede121833d05cd3ed60ad85749f671b4c7c94fb186760b9a7d7c5530ac93e662258f989f5b024c296844b09b12e2637483ed072d2e065c08b839706190c3248b8897072e3c3228b8697032e145c1864717012c865908b250c922c8a7d5c00700020c8c13c834d0f3222843dc47e791421f9a7d4c8031f4f21fc3b2423d86e60e5a073c0e101ce00da11dc23b047a1b927d2c52f09b12a363448a8c9f4704ac2b04fa18b3e1422424c8a110913e7e2cf850c9f3b14ec3fe8f9b914220727ccc0930a5a13422dfc5bf0e153e5e37482690c1d3e562e0870a9f27168c3854f91867a0ba27c7c23f05c93e3625a866290af229442b4f8b8daa3e263448f878b3e1c2a7c2c4b50b0d3e0e3188f789f0304ac09a81dc9eff151c2a780ee9efb04d40d94f7b86d6102c1fc4f79847e0cec1474f778aae16027bac34705f5) (ReplayFast.packedGroup 6 0xbfa8c7c7db0ef9463616f8676a317177c304518985be10028c3c36707f9461611c82e6a307022c044917ca3030fb41cf517f86b210c24ddc719137545f62ea8664a2f714c435651798aaa161a8bbc067100a40d47fd9037001a09e28bac08d021203ba430c8610c3945ce02c80b6a2e30fd420e4d7f81fe03cc07e8d7ea2df11048b6c47d215601e2444c0650ae622247d48162a2d70c942128412a2d301048b3c0fd00f145962f28674a2c70c9421287590fde104a8b0c5a103c5457e020847d22bb42ac03b515b809e02da8acc3390a561ab28abc12d02cd455604785b50b6203bc01281b2a2a7080409681b0a2a31a24285514f8b163df28a6c3a502b9452e21281eb00e945260fa83ab02b9451e09381fb039a06c28a2c0f9008e138c050509f8cfe427a865c1b1036a04d42c7504385e208c48214f718bda432a7b2cf710a2a147c7b24f719ee2144c7b35143806604a409584872283189c31686e4a10f0ca411983f5210e0b52227c3b507761136227844d0dc94036044832b0f2e1d6c00a880708f53fc6044832b20191e5e044832b07ea3fc2395c7970e5544fe7ff8278a27b00fc03d50eb862243aa89dc8731082160289cc5550b0144de2118074a26b3ffc13b5033a06609ea899c371072d44c686382faa25f14cc243512d8a2a214a895c02b02dd44a601d84e300ee449e835809ea24b08140b7512386720d82890c6810cf5447e352870ea23b177c30350bd80da42f288dc0e904554466079803b00ed0cb61969036a22f042c1878360a22b0fd40f88198a227053c0ab8129072d44462f2867aa21f10f423d510d84f2005423e5033a06611fa826d04d0429442e1b383f8a213138c04f44fd8e7201e20ecc10d03b213f405b51078ae6058a804c8532011425e42990968fcb1f943675105806209ca881c67b0bbe17b413951018e7241fa87fc5c50e1d43f63088486a1f70fc40cc50f9874201e487bcfff1fed43d601f80788c07180c16050f38dd20fba878c72f0f8941de30b9077206143be30b90ed887a11f2875c4ff017143a61ee89eaa1cf14d407750438642410c16950e5903a14ea871c031025e0e6413950e188da1a147d98606a1bf412c03b50dd83ce06f401e8074a1b7043427d80b8a1b3412c83f50d78d060c6286ad0890f79434e8008076a1a3027484487488893112422386e4a16f015c1898501017142be189870aa14307cc429509d80ee400480a509b8fa21f123d4c0fd064200fc178823105a642243d4502b81ee011417b902aa05f40bc39c509182ee4052847c3c904f94226825807887933fec3a0807887830f0436e83c8a0f709f483bd03308f940e63dc902f8fce106a03ec06300f940ae042902a9ff3019c7fc501f80ce407a80cc0f52071229e08290ae914b022c84d472180d21c82451c1e920310b4604482d0914303fc29d48998a2a14fa448c32520ed223e045908e911b0cbc85048898a3640ba441c071216d22060f4909090ff07a483d473d8a261cf243cc085213901e6031807880f7018c03d407780c601da0ccc087033109de03382768143021405042d381120b4a0cdc0870335067e043819e88fb01a423e409d810a027225dc08b097511ee034847a890301a4240447f80d211fa0cec087033909ee033827a84ff019c13f427d80ce09f20b1c06502c5057e032815e82c301940b0415d80ca057225cc08b0971027e042809e8147021405142d581120b5225ec08b097921ce44c888890c722644314839913220e242cc89910b11dfe452877e8e4b224439248679122219a3cac8910f291d7e448875e90a72284844471f91421c7a404c8a110f11fce45088088fcb1fcc3f247cf8fe61f3a3dbc7f30f6d1e1e3f987868edf1fcc3b7484590a6211241dc853107520c642988309033214c40c478590a61e12436c88310e5205e441881690b7220c42d472f914e1cba435c8a710d91fc63f8886a904f1fc441347fb8fe21fea428c851110121a642888688fb321443ec479790a21e5a427c87f109d1f5e43f87d68f1f21fc3c7472391461c8a3fbc8a30fed1e4e45187928d9f223c367488b911a1b3a442c88b0d9d1cbe44286ce802f1cbc00b472b8e56005a394c729002d1c9639280168e471c8c00b471f8e3e005a03ac0fb00c601d2867c3f503e20cac209506d80c6079c07e817d007a06f403a4ff780ce3fda80ac12300ca40527dbc0911f6d3ec60488fb0951b1a1454644d18126134205ec08d017902e604680b88c131b9c304439b8dd20e6a1cec6e907393e0e0378f8289a7024c26944d78126135a147c06f051d0bb604882ec85cb024417242e781220b9a174c09105d13e3e0488f8e85d70244175416d80da05b20b7c06d02dd02de04680b6816b023405a40bb811a02ea0b5c06d02d505a603681688c0f1b9c303460f8dce183a305c6e70c151836373860c87331ba41cc439f8dd20e7a1cbc6e9072d3df60478f7c8367023c0d941b1811e06c20dbc08f036d08f6374823c9ef301bc7bc4075a0da01d2866c1fd200b01b480250cb8bd600da864c6810e150d063538340a18f1f2c3d9c8830f65427e2ef867aa0531c2c34283ed04e53716342870a82cf01b40fe81668f3b1e7444887eb083535866b081bf037a349a6b0cd61038237123c5c325020210941a4477381121e3c3c5887f11461eac3b9909e8f4f)) (q (ReplayFast.packedGroup 6 0x244343826f063536ee046809106b236d613083148cf319e490b89569b6744fc03c4d6f905220d42ba4d438596056c70348ad827e410233cd235115a19e41d7912b120e23b46a1859f1ade36ec4d14d6f920e48d44768091011e064c49689c7059639f470383a51cfd24b62cf892c9abb15247d04d43a256037c049808d012200b4047897b0136357416589c711a6268c0c98d43051e179434f867c9abb0234048808f1a92064c46989a29a9f19443034d4b8272159a6a0c093011e16742c94d3b9a96350426e8d3a9a97137c2708e52928b3ce472683a71ded22b649e86798cf21c6449a4679915a48d44a2923f075e44ac6dd86790e320244047892d133a27040c982cb1cfa0f6446446798e32038406f8093011a00bc048802d011e25d44ce809b032635246a182cb051e270434f85e523de19e2496c093011a1a044964d458d1a1c524a2c8ad246a16642cf8945247e0b2c38c89750e32024c0468091013635cc25a899c928b22b491a859f0b3225126a1cd4d1a620e9c6a3494581260234017801b0122023c38c88e7138226144ce8975213e064c04d8473135611746a7494388ba24ae44588f99062159247bc831111523c62d1850891ab36fc6db81bf1a3d234e2cc8dba915b1c6448043afa2560f3491288d311aa24ac47883ed11de22b41b5802b0036024404788f702a605041c487c50fa20ebc47c492d8a921422495c359079a02340488319062a1a243418687048e1c644d589c112ea17541f6891f20ae1f2c42d85fd08ba2612494c5fb11c3216c3e548df84ca0c5246ec365027a0e2246dc3650711234e46988d592520f341f688b312160d9446d88d5027a0e243e68831128641044a248d387da234c46dc2272455236634d88510eb1234e1f683cd225600ac00d814d1a8610bc46988d911b622f46da48db8056006c0a6808d07ea22f469082f31bc92366217802b00360534177808d012200b404788d9121222c409e8c1d1b66346c6ed819301360bdc496892b1b96166481448d98056006c0a6808d0122023c46d8d6f117a346c17b88d91bbe372c1d582931ba9236e6a48e071cf639fc1d582f71ce20a4c73648d3811a024404788d311a20dac46d88dd07fa352473d87df05ee1f2482b48dd85de024c00d8091005a0b2c6a588e11cde427c13948db9152024c04888db02b6237416583f511c2427c46f48dd812602440478e310b8a172c2c98e350afa237246fc8d105de023400d8091005a09cc46f824f1ac63aea6a1d225247e00ac00d83ed029a0bbc8958093011a0244016808f1ab20b2c6ae8db51cc634c46a18171118a22bc84f82731182093c6a24d5d87da00ac00d814d1ab202341fa8d5c9cc70bcc17a81c31cce0a947314db5811a023c68982f305ea36d41528db09adf02340488d6f0382376a761c2f505e235ea6a5c08d011e0bd41788d4a9ac7358c1798ec29ccb17542fd4dbb8126023c2d885929ab302447328d59037e07046dd4d599cca02340488d1b037a356291fc71911cd48f638c89aa9b4712d432f4911896a16021d7c36b075d23666d18da8917b236448888af028622f2488c13f027a244246cc8a911a2050446c43af8dee056c6d183aea477367468881bf1b3d368e6d183f51b393f6e37b8fdaa44b0f344ab893d246a23b44c5922506d6050c1c487cd106241044ca52398f9a20c482052378dee056c09f85751f973f2c2b35235811a023c2d0822703bd48ce2ea82cb246312d4332522f871248b63e78832a4570234015801b011e054c0ed4e6f811a02440478d451cda0bcc73752298e12077a913c5571f0948961f68926a257037489552238b4a1c4a910c08d01220d6418c521f85960ff4330921d90da1f8290dc85b0bf139960468091011e352473281c31b6545be28c916ea42b098418d4dc18bb221ca6aed2151b8207046ae52198dd21c2a86fd0df0f1941ae01d807720d621e26aac1c3037a355290bc71912a148560de81bf1a411cb6396847aa42741e4800815ca423016405c520f8482090c372520d81120c843ac520b80ce08bc38f52098116146c4295207865e07e481b4253845e094a902c0552407042c18280b8a40304548ffc1ff01dd47f611c82e4a3f717542fe51f99ef20af28fbc4df09ba348a8fac71b23e71c745ec51f18e3a2f1a8aed15d08f547be33e868109a147b608b81091a51410e32d9042a3d700ec26f809ea3d315f425c51e780b6054a8f2c631051d06660f781230331478e3408676a3c316740f051df8d0e02e28eec11f0246344a8edc7230e7520060328800a3b3017c01b479d865608cc1d5879d04fd475e1ae8689015a0c628eac32106921e9c83451d3864208c417882d2a3a31484309847ca39f1ae41a751cd840204b40b751cb8622042c05c51c986f210028e3c82f10b647162e985faa083154c2b341578ba641020a8c157003a05428e1c5f910b221c28e0c10d017146fe3e78386a37b1b8430651bb9086205c27451b986e6101a8dbc82b10ae17e43648564a36b09a41cf51b386e20e6a8d8cfdf20c146be16f8406a35b20b43ef51ab8bbe19d28d4c2270865469e2cd84c90b1d46962ce91a3835216428d0c841105a159a8cfc465233b1fdc40f519b8bc6178401b51998db6163a8cbc08b0112198a8cac225043e03ba4ddc2090b9d26d64dd89b4a327050c0e451918f6e) (q (ReplayFast.packedGroup 6 0x22ac42185850b62266a455c08b010a02243d9881710da0bfc2748665048e115c2e885d90c16194c4da481b8116021434389a9230621d4409c81909d211744c141c7a5d6204c0e385a5010e022c40d85851086205c455481b8cfe1a0c0e392eb010a0224455881b0f6e16c497984e711f522ae97589730cfe021404584e911561c644c441c7a5d6071c4b9808b010a204c33f88d709d222ac38e895a91af204c33f868310361edc38e8085011223cc273895c9027204c4cb48ab88ba4bda40ac6dd0801071e0e392ea89cf093c17f41c79026071c27392f70cfe265a273c81312e6022c042845d09d2205442c882d0ada15940a086c91cfe17e4127864911561a0c4e241c792e61c24043808b010a02244bf86830cfe23d44be824f05fe1ed43c2881909ce14e42e78209044e071c46b49978e32271243bc2271ded204e4b98877010e022c04280892322460c3318e6f0cca1a344da86c9217e4bb435a84e70b62204c4cb8fd10b0d4bb634392f0a32325cc045808510ea2064274871910ee46444d7845d13114646343890490ef022c04280892322198c43b88750f6e206497682fca323021404491910d6e0bf28c8c08b010a1ed440c86b509cd25ce8c8868525ea25ca8c8d19113524bde38c89aea5e716c44cb5191810a022497992f712e61a044df88ff2306093c8c88876a5ef1a244b952f3a5e64bc434492f58e3225e2979c0850112093c17f87af10d6460c38c89c50d0225e2978c71912094bbe1bc83c2a5d74bac48e52ed8d82139a975c71912491d563aa8003001e4572974c6e10c754b9e2ef867f0c114b960bb9002a5c70dcc20152e1821a02ea96fc2f10f154b76298833d0ce21ab2390d16d0e41485e1199216a5b3016c0aa4fcb8aa63f2c96c49e187c20f744f052db88ba47ea96cc5530aed282e50e8a0b08ba28422c5c1350b154b5e117832f04ed456e083915aa5ab17a401b52d3887e137425c4fb1847e3ec2958c18325614b4602685f708c94b3e34085eb098e19d289bc1eb226d4b3611b828ea5970b7c18b52c9864a041435f906ea58f0c14962c05901694b0e043812303de402a92ac61b24a94b062d181e28f2b1d243ca8254a57f073c05b52bd8aaa159295dc5b10b9d4ace15992b2a57316340d952b78b921c2a906d0690f5a48326b6c085011635b295ac5610dc940ae0fb857302bd094e17b822f064640ac95a841f0e921e54827825304ee0e141d083eea56b0bdc04e52b3854a1822958c0fb00ed4ab60f480fb25594abe0e180f5013d21fe1d5887ea55b05dc955d04d00ed4aa639c8076a54f0bdc050489b91364a7a952c3a1203d4a8e11782769ef70b2c7bd52a190661f3c1c6529f931e1c0a94ec4db10f14a6e1198ff8a533093c1c688e10bfd40c619490309a171a7c3884cc19a161384660526d8df649b294bc6e70d0a3e4a94ac7030e5e224a949c5dd0c114a463748f92a033021c80c5003865e400a31ec7c7071918e631e86d90c713a86344870a9c7f38fc0bb8ea0a51f003c240528d9e1a0bcc791528b8ec20572944c6e70e161a144b85287845e4972942c44109714a0e4818923049e26b26b7c6f70aa635bc2b4516d802a001c8b6528188ca1fdc39d4d9f80da01ac6cf4e2d859638b293fc8270a7549f6343870aa4f705042b6515f887a457a93cd0f1070d377e6ef91c49c1f42141a64d9f8302367c7078ccb198705e46614e0f80da01ac0bf8cd782e2335a6cfc06d030201ac6688cc702ea33aa0c0c181030605dc0be8da6830306046df817b1b3d06060b981811c1d337613f876502c5333666e8171199949de2ce81a903b949d63e383889b5705dc0be8daaa4e71674385527182824994937d22d20c149b6037806d06f20f2a8dec68704de46f41cb526b80e201bc934c5dd0c75499e037806d078149960a0904084af08bc3ff88050f263fec434825704f60f4c32652638e7e200c23d800900ed498633886730c6945ae0f5916aa4bf18a4372525d86463fe2390c72104f1496e52682eca4b308048565257845e49561988278a4a714ec928d089104127464ed89d507ba2742927c6a10bca18d2926c4f52497111426852498df61c422c5c58b0fa9491e210834ea48b15f40cf524383de048c0b1524180ca07dc3ac523f8212073c05a522b88a61b92912c58d1f31485e194827ea3df017423951d7826205ba8e1c1df22c2049c3ea51bf96da1a7c5b8513f8a6219b422984d29f73465477b4abf90da210a507c86b0f89263e37686ef0de21bac36286c30e321c6c5078875108a2c044c6898f17663aec2d285b10b6e16d43888ba90d561a7c2c1858101de2edc0c684b516f63ee45298193165a29361bc8402941f2c045ab898d131e2ecc75d85b10b6e16d43888ba90d1a1aac34f80ef176e197c33084b5058a2dec8eb8a850596472459645f38f8a1f3c397889f0be61c0a4ebcabf141e275c0a08a4c941f04f40a18a0e957f279c519813f157d44460368169005603ba731c09b1cc542fe37c870ea05317542fc46c78d8a1b1c7e34ef78b42173a75dc6fb0e2539fe36485630bf939f63848e7b83be077402a80b89a9f17746a74e718baa470c32f4e6f8d1e176432f4e6d8d1202cc18c4e6788d611bc01b4e6383963f642b54e4d803a42fa71ac059017938c60498091222137962ea85fb1bbf46fc42f4dd5811a) (ReplayFast.packedGroup 6 0x205c41747298eee1ca29dcc1dd03c2042405c53b78aaa3e129dac26b0c1d4e86236850b8cae181a057c5a30d0a008405784710a15277e99089df13c60f5c4f6437f86fe10029cfc08f08054c8699093a1273d4eb60c693aca76717643478660a76310cc1528434a75f100c202809106fd4eb62d29328a757023c0488404a7530dfc01b93a7834a100a9c9ca4d034a29349c981a102d10dfe1bf8381006d4e96047808d03c14e8e37886ef15cd4e66202840301224e62994d3290e254e861ee83cf07b627d29cfcaf307a2281a990c3d307be0f744f7450ba642142a9cec33505cd4e6e135860aa7333f2420286dd27294e5e1628404a72b0cf4388539386f21bec9be83caa72314dc388538f88021f84372538d888a134a9c5c22308694e2637e828b0bba194c31b52ff8d0a4bfa9c3c73109554e163e38836a707111426b51a3a34620529c0c1cd03654dfe5458b61269e2c229becfb1080127c61e983df13e14dee37084009f830d9409e83d11f820722431c5e304ba182230ec3a310e2218c30e53798e362d2a9bbc379081123e681488f910b94dd62aa93738aa62eaa9b8c3db13b93fa62d18fe8a6df1174969536d8282159a9b5c18d058a101a9b4c45d236d4d0614593409f8715547e1885ca6cf06cc01882e6a6cb042405a53638da21b4c31a53618ae634aa9afc5310e2945f6162917ca6bb21a44025331a66221720d6c1ad21861642922c36521e249129adc5d926b30d9437a872ea6af0d941c3535591c20e3299cc6fd267148be9179264a6a71c042fd535186ca0f3c1c3534f86ca0f3c9a6c24f070d4d2e02b80bca6930d941e9838692fb16744be522b88a248aa9a3c38926621f329a2c7cf07154d0e29880eea6831bf497745518aa2159a99fc6db0b214cf6470838aa677217442f87cf10624cd41c551b587ba46d299cc28b0c754cde1328316a66b1b342b55333821a02da998c8310ad94cbe0a1845d0ad94cb6161915b06394cae2af81af0b214ca636e8402a64f14942695237828648da992c45d1f5d4c8e225852d09a5205640a8712907b20f48bc4adfa0c20e241b28adea6431364292850ca63f0fac1e0531d9faa0ff298dcadb0e362aca98cc0330042054a98bc86d22f94c569168564a62700c43ea531187ba0f4c575530f82720e22986c71b16e1152e2a580eea6170a2c1e1530986b20c72983c56b260b20c442e5303957e161a31fc6f90c7d4c0619e8714a5ff11b46a752fd878a4bee100812d03654be644a87c710560e2497bc6cd0acd4bd62a485cea5e7099430752f186b2099418e51e58dea4792976c2c106060afa31ec63d11294bae7d186e4a5a715548bc8fd30ac94b2e0829096907b20f48c952c78da21c2a957c35d06393f7e8c38fdf20ad4a9e2ec87e4a4c70d9c47b525990e621c4332525382864102923c46d0c1949161e788daa46f1f3c46d520794ce050c5d351e590e621c28e7c1fb01dd46d61e98aeea35708fc19d82eca3471c5438986f925b946460938154a307082421a517190da39ba8aac6431bbd453607f9252a28716848e14ff183e23fc23cbc1f10f2d438e09290e29f971bbc7e55137830644da894c0ff24c53b0e19292469ac73b0c6b15109820a473a875c067240d1e760fa879ca0270404809488983ee222286ec32b22e13ede10191549f1f14d48a148a78a2e229a782c6e108053af634192ca9cff01149534d9b83e649126c8c0f9221135f62a992369ae707d48a64d6d81f244a26b2c17d21b90b4619582d09133040c44c489182022242447c519111d265e2ce89969aaf14449694d5184064ae26a3c10b258d33ee02192ae933707f40b44983825a49624bfc643238925ce19f91e492bb0fb48da48d7821a43aa43cc0f310f122ae1b98400903719fc8d5458b8406162a409c203229d076602a81d88fc319bc7db424386763e3a0e3d2eb011602140448973038e090c341867f11fe26a412782ff10261ed23c1c05704e5090e0e392eb010e022c042808911ae26fc40d82431ae6354c3c18fb11ada364438986fb126647341d58d3e8f070214044808b1ae625cc05f8003018e0bbc343830b060e26a46b28d7d23060d3443a87bd1032412c27485f71b3601e42548cbe8487206c97581c711ae26fc4b984db0e12021c045895d11fe1a2c45587830fc2210c4ad894f13062394121897f1335260e043808511e707240a189828487021c0428fb119f603b4298852d05ce0ba401a824309ae06a42c88d471aae354436d88f299f71354269803508a2468c17548fb8c361c8240dd2eb038e235c384881b11f6043408485ce91f726fc47d897309b61c24043808b017623fc34588ab0fc2210c4ad894f132e266e4cd91791305265e0d4859291f725cc3848705017e000c063808b010a02241778687215e0c4418689a91d7a3c148c18875069a20643de84e9209617dc03c8f1f095233ea40dd2eb038e235c4df897309b6021c0448e7f01b613542698021103623ec4cb80bc9cff26fc4b984db010e02244ae80bb0172007c01084d709a603b4173899792fe23fc345894f11560d9c3f083fc92ff1c244bec1a90b221b8c203495d937e206e40d897292b7021c044918691f7036406d82e7006a134a46bc1c7137e4bac0e388d691eb14dc19e80ee91e7186c31f89b491af25cc2d2881b09b6021c04588ff0d16)))) (q (q (ReplayFast.packedGroup 6 0x3f5e25f8227086a4e640d481a1031a4e4c41d8719246a100419a82e7004e00d48da913114ee502c9f58fd714f22bd42a588771f4a29bca1f824f08ae4c127ebc401004e089c21a8335246a2aec5508ac50a9621dc2d28fd713d5502e5658a79160d44c65408afb15820d941279130a36b12fc559c22707da10ca53bc5550aa62ea225fc83b097e1b8c1b9837915661c6c5a5944b14ed2ace25f837906e61b8c41d8ab30e361c645788ab5289629e42aa8b5e956749e441d4a7795662d7453b8aef049e46d41b285550de20e1c3e685f3282129e62ea9422897f4fb425f883b28161c6c4c78ab5169a2d7c5b88a79049e15542ea942127262bc2a05c719107512fe41d85a10dd24fb425f940ea81350cc1cb53f78e361c6453c44bf8e321c6c93c8b5f0aaa12fa9d3c3d9140912fe9c98af116be258c9a793a7273e100c5ab84bf140a06342d28fd696a315542a98b50a6ff1c645d152798e3223e638d8b4c907723e436b85a1281e0de41b986dd06c61b8c9bf883b281248d411385a128964e6438985b7086a1c4421985a50d1a0ce41e692791772502c5e25279831a175493c944527ee160c2568841105a4af42b3845702822334a1f527995162eac584824f0aa61bdc93c540986f20d8c3718b9315062e9457e824f0baa1bdc113944b172e10cca22941e90772b0c56d8ac7154617542a986f7111620ec2a4887713da3ed62d28fb4a6ff0de41b983630dc6512c8f99453285217549bf9445264250241c38389049e05044ee5409a6421f1439786c728120504503537f9756154c9bf542997262a0c5d28afd169e2e5c2ab9428a89f006c0a993a4a89716c48d25449952e093c56e5305a60a4af28f9d1f316e5510638e89caa8172c5c5138d4b8aa61bdc0ad8fd70aea063441b81dd1056352aa03c80b103d4b062ea824f06ca502a47cd34f27da4e9c9cf85a111f2089c9cc9393086a100419a82e7003e009c01a856125824c5690181e328961b44a0752c1831a089c2a588770b4a16d407784d9015650fc960845702724c54a228583108220b495e8b9315fa3f5c5095315972e2eac5849407143123e62d093150da21c2c47c868a9377061c2d289ba91f31be437d86eb27da47c4a2288f928122dcc2ea9440a8130e1438e9408a88329ec5798b7516de093c1b2931b9ffa25fa47cd3ed23e25114a2886f90df64c6c38e88f916e54c6e9a7931b15b94d3e0d08402a6371bec58c89cb177651149d3939f0806063425f85a51fae28a225fd4490a963bdc0e69195073a50cc23484bf287d23e62ea939f12d22d6455b8af316ea2dbc321868f11f24b8c22b818d03424fdc256943f289216947eb8a06a62b5104a279445263651549c99457152a2dcc5c68b1708ba4c549a754578baa4fac5a28a7f16fa43c457b545597262a0c5d28b4f0baa43c49c98afca6375104a2785a128a24c6ca23c6e9281d4c6e55e93eb26355106a27944528821ba4a2994470e3a4e4ca0454298baa43c2a04cbd9152e2eeca148b190baa5022878c6f721e24d3aa23d39f289e5114a2086e928a629ec5b98b59049e1754201818d27262bcc5ba89690dee0d94a0088851082216c2c1897f0b4a2dbc2a49449288d514e55b94438e3a2b72a20d3ed274e4e7c2019441288551465a7871d174d513e9f691f1a3e22d829bfcb0928124dfaa26c5b50e29512ea2186e902a551269808400a88f1c3c77b86a9232951162aa85571725510e9c78710a883068436d856100521124228943f272b4e54200543f8b42152c28281cf01563bdc2da80ee957f2afc7c249f193e22a741ec89e6a827504c1c3543d86be03baa1dc65f157e1612a1cc557284150de24e82bca5ab179c96a54238de2508a2f4c5e9050a18ea9e3c5a5278d4bbe37d92eea86b2d841e78b08a867096c1338036a8631bf414585e7090618eaa17c4850c7544c61628433086a0f341a19131070d50b622e933125b550ae832853aa8532b749a78b18a84f1fcc3a2520d86424832a12c1050d720c9c7f9542386ca0f4c397892b0be6224c1c385f70e0550861b283d324f1507e1e69278a7fb215c4158e6527fa159a7ebc6f71fad50761eb83d51425506e916856aa7a74f4c3e254198dee0d94445538ba71603baa0bc5530baa24aaa0ac36507a248ba84dd09b07111cce2ab8732a82723848fd541190624af2982d30523f5503e345870aa70b0e249c28574a81b1d5c42785aaa5df0de49be92eea8171cbc42a8e64a8131bdc878c36521e1425604990948edb221c3b6540782b635baa02c36507a205041c454038aae50061b286f710e54ffe0c681dca20b016c88253fd8272091c1ce53fb8baa19829fcc7c70ed5152e2a1854aa7ef45e49facabf0cbd439e03890e6a7e715ac9829028a7e312d427253ef849e4d5a9f6c1a908054fae25a845d257a4b4c8bec82f031a21b48be8406a7d3113424353e788ba4af498285fe9f8f0d942aa8fc6a7cb07740ef93e380aa054a9f0c13102d54f7e37c8710a7bb0b1445553db8cae4f5a9ecc52f09a94f5e134860aa7ab149426a53d39fa2160a9e8c14b04e20e729e7c841105a4af29e6d3b900b20782326c8690c994f2e237860aa45f050491744b18962197a9e4c52f09a54f1e346870ea78b08e49ce53c38bba182a9d6c581275a161a9e0c4e905ea19929dfc5a50b014ef644a8702a777) (ReplayFast.packedGroup 6 0x16840d95321809e4c82aa0c057238139a62ab89109aa31a0c16f840508021b840998d510cf53536aa08d4d038239a2307c6850c1d552627980552381551e093812b0b2155161f49132aa871c1c0ee554183863532a9fcf370c2e3b82a9ec67f0a1554ee197827caa73185ca7f507b8c2e0cbc83d55378ce20b9a47dc52111f54a06020843f09c24a04a9ac0f300f154ce35685370e2554c619e82ecaa5f0b140c683f5080a2ca2a96c28b0575356e14d95129a9b356c0de8d4caa5726c4483824f124d1e5602282f70f2a39faa94c2172a4f1e3c3df552580760272a91c1230335548690782e4aa3f14bc2c6924aaa3b15ec2d6421ba1be086aa8dc1e902ee01d2842d0850691401e1929006aa33110428c847caa2f12d46dc55158a4a4e32a62c09b13b90fee1b583fa9b3b0f4c4f54cd5840a05b2661c17f19853326a628cd5199133166ce81771989330e10481811986335aa89c3b7086d034619380d0aa2308c417891d4aa1f28e438c8a3aaa1b05c40bc8d1e9feb022419082f11fe9542e190834eaa13542477283ab1e6d54261d383a51de1541e3fd874eaa0b1a1c3035475825a51d2a81c05102a55406296844b090d095e30b825708f953fe8bb847d29cf003c00a8ff8a793539c2ca85910c1611149e454c18cfe5302a71c5dd29c553f6291869ca9f716642d88590a9f304940b55275828249d2a7bc14311b553d61f583c2a9e703f47078078a9e30cfc96654ef86ca0f4c91750bb80be42ec13954ed8a2214f2a75c05f04e553a61348396a9cf1b7c2c8859508a64f22425c52f09a116ae2d5819b201e212aa72c6fd0bca18daa71c6530c11538613494daa9bf133c2c754dd87ce3f8aa6dc3e72265536602f94289ee7146c28a85231ee5535e2be8e72a9ab2c4c5b783cf15ad3f2620186d7080a02447c986810d123f22a69c1fb0361424e0319092a9a304141a6853d299f209c3e15487807a04840de80fb0336521c03b54cd89ba4b42a65c091067603baa64c519088211ea883c1f7220d531e086852509e602dc01084d0a98b05f40bb8da4a31719fc32b918aa9871a0c32b85df04ca1822a60c5df0ced52fe9418359057952f639f8076a9771fe423254b98bca4632a5bc6dd27d952d633884d29c4f0e941d18e26a96705cc0b88cf0a4170d9c39744fd807e482c27e54b186c61cbaa57c6550c75476e8ed8078a1370d9484d83b0a95b01c4037806d0dfa520437083caa957463416f937aa31b1a0c8c65109864e442286ec1f121b951ae2d2946aa8631954a184e7f81ee39fa0d3c59d034d097e343825ea2c704944cd425381e6094a806c1f120194076032901c8a0f07ac8b145058a0e1c24282515d87464b5a894c3250eb21f04761435d82ee44a47d38881002600148ae435586ba0d5407752bb8b324aeaa54c3ed0731529e1079496a91f523c58a54a584c20e5aa51c6f90d561c428acd1590e29528630388631ccd527e0a19060a93b16dc2e7549b822e414a7dfcfe71f7e4182a4cc711067a4e5420281330365525e2aa813f0ace3f647f354958e221c4c219843129270ce490054918e220ce482c548f8e322c5a577c71b15dd4e6e1be837b0dfa49ac2ee94311cce4e6ca2a52af81524aba574c08f01261652556c3c505260f2a54dca9b155a0f4c5744a9b87ba0f5c54d548d8db61b7409b548b919e25b41ed8926a643041c05c4bc39786277e99089de99ab05f40b88cd4a9131b8436c83c4a90f403c39d462f8c5e1b92a42c22722c1520e2aa856aa9031bf431d425f8bc6097c304547f83f61f52a3ec1e303be049c8f3547b80ba054aa3cc37d0fa951be0f181df029251ba675c3bb0dc90bee16582fa99af06046758cd71995283e5078660913f1f3c44f8702a8df023c01b5313a6260b92a14c09328dd069e0d39428a8ef0cd41725475840205a26c8c0471b2151ce11c82eaa8e30dcc1cc483b975620ec5dc546f888a00daa36c11f02bd51ae28d8f64a8d31144268546782d20f02a32c59d0abe069ca3293c90b2951962ce94390b22134c0d380e6a6e751149b98b96a8c7068c2c854618dfa5154372486b90d61982a2fc3c728bb04c4372545b8c121b842f085e3073a51660a48036a8af0dd41bb8036a8ab0deca2a50db80b2436aa2ac37d006d342666f85731a111b16362856491e302cc478475580d21d52a0ed41d15f9513e094812b0dc9512e341870aa87f0df41e1543d840607fc0ee54398b3a163a3cbc2330f2d450e8ca80ef0152450aa14c55f0b21507e16f941f03521012a0fd2970bbe1a0c16f86770cf614c4268844504ca1832a08c683281f1684385540b8aba134a9f5c02b289d4e4e278870aa6ff281c9a6c71d1451390e0ad8e42a62b2bbc501815b16a94c36322864915a92b6638c930c95331c6456c49df93be0f841ec8a98a36b2dd41ed8a28a26313748a64bc3a6422f0a7ebc5d50cbd3f3629890949787277c55b83d5154520ee25a8b7c897f20ec7e691b526fe12fc1139399031a06a421983cd1fae0d8c36e87130b4a2f0c2aa858310821f2438c8ad9269a2a4a5e1c71917853f5e1138435273206940d481a10b42100419a82e7003e009c01a8561262a48d42a588770b6a50f27e6c83b0e3217549cc898f272606340d48fd706c61b741b987130b4a44c453b8fcd281544c65408afb15822e545c8824f2871)) (q (ReplayFast.packedGroup 6 0x570c20f91c9246a255c4768d5d120e358c4e3924911a63aec67c868d0c62268c2d2899512f61c8c0c98e690aae3a047458e77287621043ce86c3107215e26b1c6831c61357666c95c3058e48d447680912392255c049808f2492234c75d868d0d3e268c2d28995138e064c2ab82cb1d02160c7c68d5d108625ec342886d27f626c267cc191012602342cf868922a212247d04ce18d123e4a66cccbb2b8525b67ea85868e47357425a868912f50b1e0c880e1005e121a0c8c72319c2064416389bd12da5384adf472399c21c8c0c8841f07d201cc3208cd904d2557c1614cd9858e57020c8cce11382255c67089cf032225b24e7c9c11b7619e20c8c2c701be00b4147912b0e46273c49e840b119e33e40c8861719b2392a67ccce104d256fa4e7c2c713790b2636e86e10c690b1e320872300e6338467c89c1058e36ecae142c7a25624f44ab806301be034c049808d0122023c33c890712da102c4e78361068e3a147818f271af63ca471b82c9058e146422080f300764b0a67cc9c112ae0fa41b8828b294a18e4a4082c1057e241c34685d10bca0d0c12389c710d70bec165886b0f5d33863208cf9237225b41f58ce1137a33e407080df139e190c4d895bb19fb1ab49244cf999760fbc4b68927127a233c06e802b02de0f44011802f0036023c9d78957081638f466cc15b1329237e2ab93588323018c049808d010602440478ed71cea35ac7798e231de23ad411880f30076048c22091da831f063c0c8900a8e471c8cab088df120e358c4de95bb138e336407080df0122023c5268957059635dc67c86130d5a33f26bbc7232ac2237c48395bb138e33640478a4d12ae0b2c6b189bd01c2037c04680911db60a5435689cf0d1e3c2c6bb82f71d813b6e391956111be241cadd89c719b2023c52689570596358c4de87232b76271c07080df01221ab44e7868f1db63c72ab0cd6319b21c8cadd80e101be02440479561149a0d644e389bd12ae1ab44e7890705961a3c67e8f1d05363b6e30b8edaaac31c8caafc0df01a6023404883610d0e099418d4d6399b21c8c32085dd2671336639186411ac633649d585dd2abe182433c555f8bba1824974c0df01a60d8266cc0d301be33646b18cbb06c1336639195bb01c2037c32086090db23362946c6e10c153c869468d849ac7358c3914eb9853e18ea6b1d5bb138e24f4011802f003602440478cbb12da237c48389cf275e0d1c4ab840b05963c0a66cc6ad0e21237e046809111bd32ee1d78cba8e471c8c66c89cf1ac60ac475c4d63939e02340488d63062a0aac75cccbb2abd358e467893d011a024448393ab12ae19e44b683d508160d1c7818f210556358a681c6dd25d11e8e3f887a299ef345c2fb8d2299b31c8c4e78cf30c82255c4d886fb011a024432189bd1a0233644e382b105560fa41f583152a5625b448382cb068e3ae2679c091011e4dda391c7232b81338e0df821499c31bf466c4cbba75645fc33c47238c22338c048808f0c821be46808cf3138e32ec66c872322fe101433c4723927a26c44b693ab079e1c8a66cc28b0c761b841e14cbb9a02271c4d886f90c22038406f80dd01a60f341d7896d27561c8c145863b0dc244441e5472392ae01a4049808d01060244047893d06ca44ac2058cbb1a06338466c8cf70a32110409182cf08fa1ffc3918047008a504a1d7c091011e0fac20283ae99e71be404789c7124e4b8c6798dbb07da558433c4cf38c2225b467983e92b8933ce04792e312ae01a4049808d0106024449e912b081632ec6818ce119b233dc28c844102460b2c167847d120e1ffc1308723008a33caae2c37101be034c320828b294a0d8416055c392da46e638e89ce9383024404791b8920324044e082cb12a1557e38e896c9a031be42f2955e99c7023c671809119f2008c017801b1a024ebc1fa89569abb024c04688d3134612d46ae897aab8326f4adfc9b10c86273a1c1c03500660e0aadec6850c0d50062ab84b5280221c432f44c1898216bc2c755bb8122024c84f55b985be3af4adbc31b021602daadac261062d40a622e9028ab670c1439855b183da0862ad7c71d156d5686ad08ac2aadb1ba456e956d174d56b638c8ab4ab571c6450255a987c22abaad3c4c30ce9569629a90bcab4719145104acfa61a2b3c3238ad0ab43117455e559f81fe03f4644559da14e18daacdc22f04f556663658386a7170d549c55597820a0d22acac2df23913ff67fe85f8ab272d3c38c8b4cab2308bcac7c32304f156363fe87f4ab1713d4239558989f645caac3c5d326b156160a18abcab0707d4a36507981fe41e2ac0c4df229955fe3739574aafb191c50e557b93da093c50f55798dd20fbc5e18c92aaef29440a08a36aaeb2e745d38643174155ce37395731733191c3248b98aae71b9cab8cb9b2adf19145cf556d828228a2068c10501a14c0e37e83ca9f1b50ec25a8f8d0d924c0aa1dc4b5287555ae1b382cb07f955a634185e50ced559e7768e4907563ceaab2c1ff03f64ca2ab1c5e50d3e19da228c4510b121362ab0c3712615557e34f8634aabb015405e555b8d3e4922aacc68704de4a4a304c2650d0e1822a49c537292513262648996aaaf0fbc15d55558406100aaa9c6f90d3e18daaa8c06301fa0c843ab554f806a00b4013801f06fd5536842907c94b3192452c554b8b32) (q (ReplayFast.packedGroup 6 0x145c6928d271a5634bc0499501292635dc68e4f279ffe09f2785c44923b13c0e035810f093e07fc6918497094a3494694843d0a2612a469680231c4e14dc077831f067a0cfc68d90771a313bce81b8ef183da07a40f38d2b1a22344c76dc12d20e53b5e11783230a2601a408285370a6234ac693808b1dae34540f6925d10a6185c40e8d2d0a2614ec25091f69daf022c28980691dae201481a8ffb206e09dc0fb81f3074234448ab8d129daf1104254847d0c2e34b24a4cd1d020a00fc03c87390ffa143c69b8d2f0a6e14c46958d27011653242b98d1128ea344c69081f112913b0608791ed19723ad601f8e809d1700fc8b74e8582de344271fc43d1a45388e21e85130046389c12b85f71a3a041435f8e230c2e346419f8e3f08f63a142988d27121a4674a664e85821e01ac85e80ef1a2207fc9b04e3f8bee013421e87ff0fee533469388070e8620144348e811972389c12b85311a3a1afc71f864a9d0303fc03c4e3f8c2634bc30b8d19067e01bc4038743206a008c2898069020a45a471f8cb9021e03bc0f290371cef0c946904e239c4611f212bc49f1a4610f428982a71a2e33dc02682b11a3e095c14d8d189c4f127c691843d1a5e35343588d1d054e389a73ac1050d7e14fa735c61704f1392e24f8d229c7f18440458d270112346c6a692dd1a5d38de178834c9c631084a854e278c2633dc8e88e23a6ba192a228c52f08a138660fd8d149be3022494d4d59855e34b435983310a42186c6ac861b0a4240d4827847d002a49526e6cd4d1a5a36e46ddc2af197136e6082833111f513b627695149b6f16347d64db38c9e1c6c1a749098c2a368c484482590a220926aecd290c220c8c6d18bff0ea2144c28b85151a4a34bc6958d771a2a348443f8d11040a35726d1c003001a36ca6bbc1ff0a6601c43108d2d00461aac6bb80ee9af7022c28887509aef1884696810f197218c468c861103fe2ffc6908d5d1a22122c1d58d231ad754ec7ff91689abb120c01186270c2201c46ae83a12a76404439c8079007205a409894609abb05bc8eb812f2281354e68981f11a4135366a691090d720c9c30985131aa6356643d869a9aa71ae430988670e36193a6a6c613064e1ae428987b910121a6a69bcd1d064e1ae428981051a6e34b46a688050e8242948e84d4d8c26214434d4d37864e041447d8d190d72144c14b8d17007e01e43a18d33904e14fa679d2551a4933668d8905e99af1e2c21281eb2a510c3e18790da95570e5c7f1805b029d259e4b38aab07be0f6c5a24aab95560f8455e48d59a9a2352668cc3105ea3002663c0fb2091330e66182f505e234da661cd3305e638624fdcb4f148e050c55b49e58b3a518a4dbc5570d8526ae127942c934b168c28149859c7e060c0bd8e1092cf28344f283dd13f525468fb8dfa9297252c70184e11a51252e27184dd1a4d25261929092928f03fc928890c928305dc0b0493580be11ca48cc0f320d5055602a8154922701643738912922f01740aa4913888a562a486c4dd29d92426198875091df419429e48d1802611ea464c3cd1c4e2512030c6e107220e3c1ba837708aa018401b45818aaa46842c04181826606c20bac18119ae330c663817519a122f62ec8da291630a3c15e48a98de2508241ccfc507151e7614582c08af3023404791e08323026c0a181ca80470644046808f0c8215e441c88bd2b76008c4548cd91226247c48c879d0c8e076c48b88d10bba356430482cb11dd22a601188a91382234c4a348a990724eac48540238af6008c66c8579011a023c0ed88bd2b7620e445888a8804720e42bc8023011a00bc00d802d1192243448f88e70b4251ba464c02b003622fe0dd814e917b064406e802b117a22fc46486490e36259c4e783ed0516519a464d23d032123162aa813f0acd22fe41c8191123e192448a48bd832222f44d58647134922f64db81909177018c8ed48b3811a024490a48a9922623444878919096a024c046808f1ac222a473581c31aa522a6049808d011e35846dc483983221c640c888c907be26140a088d3133a15542b388330f9e418446d895119e624d22bcc8a90af224344c288a9121a064466c88b1119220e44ce83df0aaa05042b388330f9e41844a445798a9215e2458c191123e1924323891525fe245a454ccd910720644049808d0056006c32088a9123e244c48786490c8e245448b95bb0bba246430484b511de2424113814d11a2026c45e8d269153064467c8cd910720644049802b003602440478227029a3574add894b128222c41ef91c9115222cc45f88bb118a064ca8b494b99b222f24a0c01b00563364113814d107256ec0498091011e0ebc6db8ddd1be210146f583f5128e250425a894a9abb006c0158cd9044e053441c8191011e2434464899d11ce0f7c09e83af1b6e064c4a4d3ab1291243638c819091731a1c97848af917222bc45c83e1121922e61ee83df1171242638d890c9163242445783d3116124261ef83d91211336666c819119f31c6c38c8966929306444a4864912a126de3228649136d33664e794db07ce10c406e802b0522519a41cc08f012616642e285928f3b008c046802f0056006c016814f02a61674a374723811a024486b46c3896a4fd42c04579812602342368504858f0bd41798dcc83230b1c308819108ea024c048808f19b2) (ReplayFast.packedGroup 6 0x544c1de83bf1a42344c0ed88b513c627f44ea93e9116e28041928d2508f211dc8118507049209340c7546f8a2a424a852c2030e2540e628f81fd076e348468a8d1f01f6108c8af907f1a461cfc24c878f1afe34a2817c20503fe34443aa8d149c7f3b0c81c8d2d1c7e34540fe81fb03fe34446898d2b1a4205ec05f8d1f1a320acc817946e9c7f3b0c81c8d2d0306347c71f82a11a3138fe76190391a5a05dc68884951a4a03ec0f280631a420ccc1008d13010e40dc81a90a5093a38fc23e50a58c364292a37c88d0ae6429624a8d24a073079481c8d19066218548528d1102ee34540fd81ff1a2647746958d21010e0eac13e901f0f3e03fc7d38d29220e519e2478d24a14b0cc40f281fd1a2a03ec484503980c6079405f945d1a22348410081fd1a26345404380fb0306214c68f87b928cd3b0e2908517128344ac692447f8ae611fa05fc1e51a420ccc05f834b05460a6c14f8d151a5a347468f84250d6604041d29039069d02fe6908cb91282021c001800b017e344c0fd8d1502ee1d5403b8d2d0e720a843b08d731a3d250665c8d21066607944a0817b02ee347c68a8299052607fc68e8d171a5603f401f85232125250665c8d210666250468a81fb03fe344c69585231d8600fc68b8291214a40be07e8d1c9d8707fc695852303f64774199806503ca405c07e8d1d0532347c6b98fa70e7e01ea4a0ccb91a420ccc0f280fb0eaa34b414e82a1052e347468f8d17084a41f41d2902e8fb3148c151829b053e34b468e8d1f064e1acc080842b24821f041a747559d863484a40946f1a5e32e407d81e50eaa345c01f909d00ee344c39c873b04061d843fb8d2b128205742b980131a4a18c42459501091e348c69394cd1a511d56a378d2f197203ec69087d91a4a1d5483f8d2b0e72080c3b090911a253b0ea378d2f197234840f280e91a3a0c944f783a11d8527be65c8d21084a0c9407d89ef1a2e00fcaa682ef05e2346c11f8f831ef20b9c69286110ce245bc693546f997203ec69081e528ba51bc68e86b31d8622441d087bd13de412ca70d07d1a2d51be65c945d1a4251bca40c3a5248551be69080fb03ca40b43f7841b0846490e14c8d1e9d8703ec21292428fb327bc1d08cb901f6082469081e50c620a441498d1d086e347c816842514021f043ec83e50c8e3b0a3aac0fb03ca15cc28f8755064a0a4468e54678532347421294638d660d3a4f7c2091a420a441498d1d086e347c21283a513dd4296091808703ca407485883a5007e4292a2ec3331a4150b602094218916348a9fac0ff21254d86318935d8a6a121a745c02301860c7c08c90a7110614ac2928d251a5e349c309829b19720a447458d16a5e30c941998d1d1a5e046429590a6a5970a4468b525183ea3f128abc11521794146289803f1d021d0c41380ff0d7614fa6bfc0ff030656c220ac53905460a8414e82970c4632e468f8d1d1a2e00fc8288d251d021ce43a087a50fce1f044a48cb91afe347419f86ad0cb2474c68d8f79074234842108325082a0d241f882ef0485414601f86230a7212347118d230cb23a0439c87a50fe6474c68d92dd1a4e252c781c511087e12ea725c6b10d7234b4713c29d1a39388e19f85350d5925be14d82a31a3a353469647a7842634823bec2b51a59084e2528d2902c301a41a58d1503d205e4289810312de34641d284231c4605843b390250fde1f643c68fc507c6084c20b80870eae0c943d3441783921df43ed9187082d05861a58d1503d201a40b0815d0ae6002c8ee8d2b0eae023c101832506663474697811120a1388e1a58d15020605e40f4878f043125be1d2822f065e09dc3cf904f1f4e40dc005815c869712a469680110696349414a8d171c464a6a402c3a51a210d2e008834b0f4f0a6c68e434b821e12a46968023002220147138d2f093e348435987a7053e0d2c2108d1e8f4f34b469786b3064a348c28785330a4e14b46958d291a4e14144a581f9011625bc8ed434b80220a5468b8d21064a07f42548d2d0046043c03580ef29960a1c68d915705e208c4689834b0f4e0b42713c33f2b49201668880111a420a7c14d8d1f1a3a0e9492840118022095e24b8d2480233c0c695849f1a46389c68c84a91a5a008c087806b0c2e10f428f847d100a40d47fd88212062346c19e80111a2207f485e949b0a6234a469382571a3a041435f890c802334642548d2d0c2e127c691843d1e0634ac28f847d100a3fec4018fa7002209ee1d58d20802309ec00891069c4f12a469684a5092e34a47138d249c47388c725529b894a34a292ed35d0c9d49460fa83250842125c65c80fd02f6490e81687ef083548f619284210835485619d8d1b01120cdc68e833f1a5e019418f81050a2e1ae446c4cdd87ea067a13fc1f500ca0eac66e9037208e413c008827e99bb002c0068cdca3c309fc3b29242a3b71ae496551d9825e51728ebc1191a52475c08a8d15022232e40bb81e900c603c483e904b1f8a34828ebc5110a2646e669395011a4946c68018d20a34305dc742519d9a6e32e28a8c5731d0941be28a906ea257123c69450a59a3e0a4c68b507780d60444077506b87420fc46908423082d031e04380c70006344c209807520cb0fc4824c1bb03613ffe0f5832510a53f5623e90ab20fd3f16044832b206d3ca67fb8d1a9aef031428985110a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc30d91e0900b145c290851d1a523494693809311051f5e68a81e9074203c40698d1d002201cc0bb811b0fae347c69092f1084a106c3f5904b052653823ebc17703d20e84008842b205a1fbc83587d7100a05726bfcd17052e34b23ebc17703d2047400291dd209201d220bc03f1a3e057c008829d1a5a008c20b8079214e1ce439f811506b61f9c3fe87610f1e34540c18d7f1a2207a43eb80131faa475c68d824320d63de26bfcd1f1a2a2ffc69081eb084635fc695870d20020e84835841b04860cac68d5001867e4494018812f0262497c14747d79a3e35cc69043e383ea412c032815f1f8a346c04887390ffa00440058013000a048c429832f064a346468e829b19723f541488f79053a0a6468b8d2d1a3e105c1d090a707c6045468a44178a6a414469243e38e7e1f5c39c87e703ea05dc2119137082e0f8a7eac6110c621cf46924f83853a34b2675c03f25951df628b8333206d0a8e1be813119d509fe29a8011067241dc011877c84af008c696424d8672414a109cd2d20a2345a05fc08905e23fca008c2a31a52057c00885151a5602fc1268cb88023004465c80bf8426095a008c0111a2a0a8c694815f017e346413f80870006002c68982011a2234840bb90d3229109fe1518d2902be09fc05f8d1903ca22dc3a84e3f8e3a2262008c2a31a52057c13f80bf1a32079400881fb1972344c6908087065e1d420afc0ff0206057a13fc2131a4a09fc24b8cb884ff09fc05f835d916e346213fc611042634940f2848b1a460104849808b2a02349a109c2a31a52084c68881fd1a2a040c28982011a26021c0f280bf1a32019c690832f10a620741028d2b04fe32e429d84db0eae213c07585ad0af615f4693909324960104691427f854634a428982131a220804689808703ca02fc68c806703fa34540818d21065e40dc81a827e84270a8c6948513017e346403381e51c7e345408182130ae634ac1018d211a26477419783ab010e40dc80e903502ee32e413fc4a9093e34b48778d22842734841518d291c7e3454289810306ba32e405f8d19065e09fc30b8d2d055e345c1098cf69c7f0a8c6948513017e346400881fb03fe32e46898d2b1a4203fc2b9888c881f108c20d42a38546103a70cc3ab25ad33de15b8d1e93ab124469242a3854624262518d2c854702fc68c82a3121203ec68a81fd1a2207fc6958d2128ce25ce1d586170ae641ec00a903292130a8c05f8d1903ca123c692861729fe22de1978d20900b400483f47bf866224223aad20f05d90ef62f286710c6d0a8e062824d054634aa126c0bf1a32079410281ff1a2234849728d14817f079405f824d1a2a0d2c0fe81fb03fe32e46888d131a5634840bd80871a3e0a641498d1d1a2e03f4192803f28de0ef2151c51f28cd093605f81e50412093465c829f05460a6c68f950d1a5a3474688842b020208041028d21086e344c69580870eaa34a428a86bf12c244a23aac24d081f129465c43bd9a52123c692851f2125093605f81771a22060c68f83b70526345c01f82011a26021c14c8d1d1a420c941028d2b1c7e34bc07d81e521aa4b7c68d8f791f061844692851f0e4d02fe0f289d50ec202fc68e829b053232e468f83bd1a421cfc3c7824d1a2a03ec2118218849b07f440288b6817f02fc0c7c10101fa057e68a834b197102fe4ea81e501d2093468f829f05420a4c65c8d2d1a2e018c1de902f0e8234ac3e08d21064a482469380bf1a2207f468a842525be1e2c45a8d1b05de34bc11f9536817f093468f829f1a420c9465c83bd0e821f041508d2d205e34ac8258063031e0a4c68b89d50ee21d8405f87551a5e34540fd815f23ba0d2481582f11a4a3e0c68d415f83ca07f40fd88b71a22344c8ee8d21081e102c0af8087033e169c81b424d849a1084690424d83ca09343de87bf20961e3c1de8cb90696086468a424d879a0d0c0c78cf7049a34944b98d17058618947bc8d1b0642422a4b9c237052e25cc69688b51a5d093667b8cb9077a412c031818f03ca03a469083250692093414b92cd1a5a18448178d2b0a3e40dc0078fd4849b0bbc1928cb9079a0d0c4ea88090fce063c0f280e91a2e0b0c12682f1074a346c688823f1ef20b9c10286110c46196469594fd1a5d33de4ea818f01d20d2c15182951a2a34b468b88b51a5e33dc68d823f1f0634940348d210f160bbc17386711a4e022c28c8ffe93ab1ce43dc83bd13aa32e267bc32105e2404a4eac2a31a5a0a6c68e834b1a2a27544488d2093ab1afc94d48b5864e518a1f2c0fd20f90ef603e8d1d052244f468b418f831e32e41de82911a3a03f488083bd052234741498d1f074207943f3923d1a410ef60c78cb91a2e00fc03d87391a42063c68b88b51a3a0a74696902f1a560a6468f8cb9007e0a2c14183a101d603a45ff87e70ec222dc68a84230eaa4ac4688873f04020ef41df878f0fae344c9f48d7f07ca433c6928d291a36496c24c9039231633dcabe48b783fa07ec68890151a2522d60c78cb9007e0e840f280fd00ee1ce43f38d21049a347c15083b71a5a344484e87551c32344a126c0fd08420c94aa6841305de0bc445a418f853e0a540c7824d1a2122d668d83f104851e9e50086471409093668f8d17092e1e9c692418f852a0a7c8d9828b0742347c1a58d150536347421581011a2e07940758bff0402) (ReplayFast.packedGroup 6 0x459c3bcc00704ed1d9669082d51a220d7408e8033004a07d40ae84870c22125c65c81770916123c24a8d151a4634a46968d770082057c253869d1a3a346435f9093051624ca34ecda3203d129e16a8d1100ca0d74019869d066e0cd468c8d211a3607d404484a7206e057c89547178eca485a34ec2d51a220d7408e802500560044077907701e2045465c8d1502ee07a40ae901d1f4e000ca5e466fa07234ba2bfc2d529023442253d04f21fa485a210c775209e08cc1d6c3ab04ed0b5601984a71a5e15fc44783ad094e34bc19f8d1905aa0cf468d8ff70742414a16ac3ad094e34bc19f8d1900ce04b46898d21067a346c1fa8233067234740c7842101da021c1ae811d00661e6c827903d201e40dc16a819f0a321964337457f875a129c697833f1a320cf468d8233067234740c78d2101da04b46898131025e0d745ff8611228234942bf877904f1129e1d684a71a3a0cd419b8d1b1a321a743cd87170c2240c238bc69d0f360eb42538d1d066e346419a8d1b046633cc1d680ed0066121a34ec12d1a260eb42538d1d1a420cd468d83f5066e3464119842101da0d7408e8033207a403c16a819f0cb2196c337c57b09b2349a253c66f1a4a129c8358d188cdf129c68c866f1972018c0968d13075a348419d8d1b07ea063c21080d9010e0d7408e80110a421d647f887c103761a7420f84250456345234ec18f2a2222d46bf466f825a344c1d684a71a32348419d8d1b07ea34841a58d15084a063ca8882951a2d19b60c7861b250e356468b44a79d86019c0c78421025a344c043835d0eb21f04690866d19720d2c68a88910d661ae469684a71a5119b6210812d1a26021c1ae83ad01da00cc008866d1a4a186c80f83a102d919b624386110ea110860968d528827196434e43bf8cda404a1d6cd21077e3464033812d1a26021c097835d023a00c40f8842108f21eac3bb83ad0a1e14d429b85310eb634946958d27102215f46cd844107ea1c5c25e43ad8f561ddc2108479025a344c1df8d19026204bc0188bff075a18448a08d250afe104c68d457f83e20d7408e803304660fd46f89031033e14643cd857b1a4e40f426c865905a9104e34f8412875b1eac3bb842108f204b468981f1077e3464098812f023a00cc018887d20f60eb4693894108263e9468d857b19b90eb6019842120f611e40968d1306ba07c41df8d1900ce04bc098887d0f561fb43bb811d00622ffc33784131a361c341fa8ff121ba1b940cf8419075a0ea42e8857f10e61e0421481ca8cdf019c5ff86590e1a1b943378796a0f7108423c812d1a26021c1ae81f1077e34640338033025e04c443e875b10221eac3bb811d006234ac83d8d270afa366c1fa8d1b0826196425e8441111d41ee689894120271364269859b0b21250603386590ce21e5e3cb8d1a90fb21f4695851f111f4d74692487d97fe4d74692887d0a32349a3d5c42108f204b468981f1077e34640338087026204bc1ae8bff0eae1eac28985111a4a349c8a095008f5704bc0988421025a344c0f8808706ba0efc68c806708f21d5c28787ab1a561e7c0188bff2256349428c8d2710fa18448188d1b0ce2104a43ec6ad101f19b438686e48f57145428f894088f30094015801101e2057c077852b1a5110860968d1303e20efc68c812f06ba00940158031002234bc21080f102be03bc69485270a5214946928d2b1a4e186c2be847910fa203ca7e888f0e2f19642098d1a88f3057c69485291a561494693857d018a213c2d644219a5e11e40968d13010e0d740f883bf1a32019c38b875b10221d6442887ab1a56108430d86151a4a34b4a8084911a4e1234694857d1aae348a210c35d29fa196421047ab8e2e00cc8978d2519aa0efc68c861b025a344c043835d03e24a9238bc5210a3a46e223cc01108f21bf40b64421825a344c0f883bf1a32019c097835d0062108223cc6111a5e04b468981f1077e34640338131025e0d740188bff0dca1794210c4131a3608cc1fa842105aa196c6938df10066009401580110a1e145c269854b1a511086043835d023a1eac81e87770ea6067c290851d0af634947d68d268827100c17643bfa0a60a2c82983bf004a00ac008841301e2057c0778d290a5614a438b4413a0d63494034812d1a26414c69081f1076e347c097813117fe0efc37283a1010e0d748098d2f08f234a428987590fde104c2108d1d05220a6c68b8cb913fb00fc849441383e20d7401890cf0826346c1f8866f2a6111e60968d1320a60e8469083b71a3e41ac69290131a5e01a40f8808706ba00940158011293614ac68a80ef0846046408995131972060c50089fd08f2420a809c06903e2021c1ae8025005600c400885210eb21d5c3f787c1109e41bc694907b01de47b408c8d151a3a404c211916b05de433c1f882e51a3541ee694852103e214942948d271a5615f42d6506f8a4225bc65c8d37053a1c9c3098d2ca0d7414c097813117fe0efc37280330c564d7424385330e2d18ce31586330dc9414e008816ca093543414f8cb89d1734a48f681131a2a32e40bb907e86bb5174697835d1d1639de73b8d1c9d170044148829905360a7468b8cb91a5a105c7458d28a07300cc9b04fa9807e18be869815c82c7058c7d494c88c5318a4317503389163492817c1f91a4140b60f6906ea04701048a650018662)) (q (ReplayFast.packedGroup 6 0x4d4099806506ba0094015803100222ffc31487570a6e0a3c42980ef0e721bec55683c51a2e0a6414f8ec1023511e621084131a5610741648d13026a04cc16a8d1106ba04740188bff08f232e41a58d1503d2120469786290eae0a3c1d0901c8903129c4b78d2488f3129c69282d51a2210842098d2b083a0d7408e8031090211e42bfc1f51a4112062098d2b0592344c019808b0006349c03b852f0b1a13443a184db24fd11e6032901d0eb642c41d0880700120a3c308873c8843104c3b2441d804a00ac00880f102be03bc2948d288827107468c84a71a4a009401580111a42108423c80f102be063c6948d1d049a0cdc69784130c263e0a23ccd2108f2129c692811d05aa344421091070ed2201c812841d1a3207dc2b982c91a2604cc032835d0062411c7e2800f1a36120419d8611051e1bec1e244798842129c692811d05aa34448838769100e107468c81f70ae60d7414c8d1d08f6063c00790468843107468c82d51a2207dc2538d250ae60d741d0857f074a347468f818f053e0a4c65c8d17007e01e43a1879b2126201c308928e883b1eac68e84a71a4a1074697861b0842129c69282d51a22047419a8d1b1a420eac38b910688430b54688866d084110763d58d1d05aa34440fb84a71a4a15cc1ae811d067211e420e87578592344c01980310112022c68d87571a4d1efe3389530874f186c1d347ab831e108616a8d1103ee129c69285730592344c1ae803300620e9c30d8d2f084202240458d1b1a4e0cf43abc5310ce20bb40d784d888430b54688835d03ee129c6928573023a107613d9046874f45dca738480859310741d38d2f0592346416a8d1103de021c2538d2506ba0474012802b00220ce423c842101de41dc08a81191972345469481770a2609ec80e4421874e34bc16a8d1103de021c2538d2500ca0d7428785310a6e1d6c6938d2b100e11042b9847a883b0b5468882c91a3209ec68e8d21083a063c1648d1905aa34440f78087094e3494032835d08421d6444687ef0ae634ac2e2841b084a3452210c4a71a4a0b54688802500560044287851301de34a408991ed197221fc68a441d831e0e9c69782c91a320b5468881ef094e34941ae811d006603b419e8d211a360eac1fa84210f56067c28c857b1a4e1a9c26c43a78592346416a8d11074e34740c7827b08390e9e1d384a71a4a0b2468c82d51a220cd468d8d2104660eac800841d1a561c9e0af85c31a510e9e2538d250592346430d82d51a220e9c336c27b08250e9e2538d250a420b2468c861b05aa34440f7808700ca0d743ac875b1ff6201c20e83a71a3a19b492a8cb9002a001c240815b202d0e9e16a8d110592346420e83a71a3e129c692852103de0d7404380650eb23fec30d82a524ae345a20ec4a71a4a148416a8d1103de0d7404382c91a32186c80f4413894e349416a8d11023a0094015801101e2057c0778d290a52149469588891a4d0b262538d2505aa344408e8025005600c400882c9082603c40af818f1a52347419b90a7049a42d414785251a5e34ac1d0829d1a4e34b4309888888270b2420982d51a2207bc04384a71a4a0d7420e8d2f0eae0cec19b8d1b1a4234743d583a51a3e0a8414f8d2d1972184c3934757883a34bc04382d51a2207bc1ae80650592104c3ab8fa7094e349408e8031051e0e8483791070ecb34a42e18d2a883b021c16a8d1103de0d74032818d0592104c3ab8fa70eb21fbca4684a71a4a0474018833f051e0e841be91071a56171469083c51a2a106c14c84251a39104e2538d2505aa3444012802b0062004428785210a3e144c6978d2b1a520cfca4d90b5051e03bc08987d719710b261648d2d0826063c7134413859234b471382d51a22184469082c91a5a188c697841d00ca129c692852103de0d74043875910a21eac68d876507e2104c8d54765894e349416a8d11010e07bc08e835d208e15cc69580650ec91eae2538d2505aa344404381ef023a0d7482385731a5601941fa87658a0e19be2e28d14883b0b5468883a50542347a164cd21031a129c69282d51a22009401580110c820b2419f8479083a143c28980ef1a5247b474581190226345439c8d1d19721d848488177074227ba20ec2d5094e063432082c9067e11e43088d1103de021c692806506ba1d643ad87ef100e19bc23e84411a4e437420e8d1b07e219c48d5466f85aa34440f78087094e34941ae83a51a3e0a7c3938cb88593523416486350dbe04da253c2d51a2201941ae8bff094e1d94308866f0f56346431886251a5e34b43df8d13010e07bc43e875910a234842bf8d1d111f1acc34d487d8eca1eac68c8289004a00ac00880f102be03bc402c5271a511efe09981350c651eae16a8d1104f6129a3a8cda30ea119be25382d51a22123c694866f0f551d960198765090d1eae13d8d188f370d747bc8d1b0112424a3b2c4a707420b54688803101da143c29985270a6a0a3c6958d291a5e34640fb815f092e32e43df84951a59129e16a8d1100ca0d74253850f0a6614b429385351a56349c6948d2f03ee022c0af875b104e122c24a8d231a5a1ac448644a78eca3e9c39f849719721e6c68c84a71a3a122c8b48d228cdf145c33744a78022129c19b88050cdd1e6e24b8cb90eca3e9c39f87671ff60d743cb879b1a3a0314253479b86ba1de63bc80788f2f) (q (ReplayFast.packedGroup 6 0x58465c8d37082a34ba207c3211c6d0cc60fb8d1082bf057c68e4257892234b20afc15f04ae34644848d2902c232e469682a91a2e00fc1598d1f1d021ce4808915d1a4109ee8d08d1484af3e0c0afc16119720044011815f0c2209ec68c806f08460a4468b82571a4a184c697824d081d095e0b08cb904ae201213dc15f0046004430a86171a5e349419c90e682bf057c036806f1a223464198842104f624ba210c15f02c232e4198806f1a3201b423c8d110742108468b82a51a3e05ec4614421ab360d2e01f83c88663057c0b08cb900de34640388d2500da11e4688864102b2004469094ad065e07d439090030a26468420e8d2882bf057c697816119720d2c68c8331094e34842408d1103ea0eac761869c86970d2c01181611972004485384851a4a0a4468b84790eb10d2e0118161197200441a58d1908460cdc1488d1708421d64692888304ae34a23acc161197200fc8b78d270a4a103e8288d288697057c697816119720044198834b2042346c253903120221ce42078d250a421c82207c161197250b403c434b8662008c0b08cb9002203b4287834b0e42349444185330a5a34a46958d27205e35ea1a5c161094d057e01181611972004412683391a5203bc0af850f0a6a14c429b8d251a4e34ac84c808b206a45bc01f8d17052234648758d2084ff00dc221844b1a462434693416182c234741538d170536346400884a91a5a008c035827f02be34a41268d2f0c2a495c3cf87ed0182030c1588d1f0696345469083a3081d15c60b48d1084ff058468e829b1a3222dc2548d2d004600440b08d1d0ae241dc287829b1a320d2c68a87591a5e09fc29b8d251a56185c0f694fe8eb312a469680230022058468e857120ee143c14d8d1900ce0a9c68b834b1a2a185492b904f1de634b468c86150d1a022c4da8d270a5a18e22b8c1611a3a0a6c68c84a91a5a0d2c68a831f06720cd46978d211a3618540f58ec31be110ae1d58e84882f105c0d84161a536125c69285711a320a7c2158d111a3e0a5468b81611a4110ae1a58d15095234b435f8d21112210ac3e18d25104e144c73a4571895234b40ac80110ae2344432e90ad1a49197619185130c2e39d44109035209e44322b8c323031e12a4696834b1a2a07a424b8d250a2654e22b7cd250857056400890ac87e7144c87642759a4a34641f98d17045e09d46978db91a9a495465c8d2d209e0d2c3de8d15221210ac67b43f3864601a40af850f02b200446e68d2f0a6214dc6938d2b0116110481794ff0eb2214c81b86171ff61ce481a8d2d08f645441d087791b7509d61a18ed7129232e205fcd2f0a62349c29b8d2b0882022c116806902be143c13a8237047e345c68d832105e240bc05f8759206e483435f87ad206a474c23d847d0cba15c42b7886107e63482068cd1d0d7e063c29a852d1a5e349c0688237047e345c8218d1a81a314b4693808b0a6634ac29a8d2f0d7e143c0c78159051e40bc3ab8cb906960a7c68a8d1f0fb210ac68880d11ab625823abc06301160c9c28791db212647dc01c844301cd095e1488d17007e095c29a852d1a5e349c14e8d2d0d62251ca10425788460a7412b402f8a66122c69184872a021254020802f1a4e34b42118d1d0d7e251a211c011018e429a20bc3f122d5031e08a8d15018e060c92140c78522345c01f81151a2a046469480f102b2031c7bc8299082e346c03b8d2f23ae1d0c7258d11104e22648928d2a818f046469481151a2a0a6468f8ef107420a4468b806301e20564008907f0e72412c3f38d210846031c3be84171a5d1c9e07880788e2f14e4191818f00c618446d188531aba145c69686211a5d19ce2ef860c8cdf4b740458d268cdb126469144a788f232e2240c159002205a223cc0fb1a2a057c2e68d288843063c68e815f1a520a6c65c80fb083b173468a441b8d060c72209c15903ea07e468890731a550d760f69208849b046412642c99a2a32e40bb82c91a420314066806f05ab400c68c42c985aa0044164833921690b5604980231a4e34b428c89d48593345465c8d1d05aa143c00880ef059234643eb8cb905aa05dc4f742d5867e3464164c87f1a4105665ff8033094e34941648d13026604d40ac850f0a42147c28c8d2f1a56349c2c6880f09b105662098d2b0e4e0b54688857f1a42129c69282d51a22056468c806506ba0eac20d841d1a5e1d5c81b904b209e108430b8d2d25ae1de46dd8d1688430d740ac901f1a3110760ac8d19094e34941ae861b203e129c69281591a32186c34684131a560b2468980330112022c4da8d1b1a4e14bc2c684d90ce618fa20dc1591a32104c69582c91a26129c692803301da106c044808b1a36349c19e858d09b234bc339861b0c7e26d220dc1591a320b54688806506ba40dc827841b1a5e0cf4794441b894e34941ae861b04f905660ac833b1a3602241ae83371a3a063c16a8d1100ca34840fa88530f121d643f79037204a047420e8d15084a106c40088812091106e0fa821902b6106a20ec413042717146954159882634ac1648d13026a04cc16a8d1106ba04740188bff083a05641098d2f0c521d5c14783a10afe411a109c421090232e42538d251a6e0a4414e821282b310842098d2b05aa344423c81591a5e120465c81770cdd056616a8d1108f205642108539082634ac20e82c91a26) (ReplayFast.packedGroup 6 0x34540bb8d2101e20a4468b803f114601dc00587390ec235cc921400d800a03c40b08cb900c612046888d2103ea003481b904f10a61ce40078d1907561e5a007c0bf0902344469081f502c232e4031800501e200344298739001e348c0088039007e345c11b800501b203540698161197205641478611006e50a42218d27114a3492008c4811a2234840fa81611972018c00280f1001a214c39c8162801f058465c80410021003605f8d210902344400280d502c232e40ac80890116000c005800d1a36349c0078d170472536469180110e721d8480883ad1a320a4c68f817b1ae5004600280f102c232e40ac801104fe01dc8f6827a801f0d0c2408d111a4207d400280f102c232e412380d11a2a47b40078d190756031c15e849d1a45003e0028d21017e034468a91ed02c232e40448d1b0006120468880f11ef2003c0bd8d1f054234b435f842700f1003e30881611972003c00584811a2207d400280f120fa3ea439c83a50ffa202468f8fd5054234bc4478d2c81a3058465c80871a26000c2408d1103ea00140788159002205dc212914b20fa06ec39c81b10fce0fc420c40bf8902344469081f5000a03c406a8161197205641d080d11a32057c044808b0016346c693823f02ba348ca6c8d17017e47b468a81771f5102fe002800b00060e842408d1102c214e405f811b02c61ce43b0848b1a4a441c109416382c232e4393800482bb057c00580030742120468881f5000a03c40b08cb902ba347408a8d1502ee18ba0aec15f010e344c00583a1090234440fa800502c232e40ac801102c647b468a8177084a0574833876703761fbc20b41638742120468881611972058c3b0815d02f6347c0c78743104e0a8473a8d2c831f058413f8cb882c7058465c873904fd057e1d084811a2207d400280f102c232e40318853206e1ce43c4902502c6057c13f8d2282c7120468881f5000a03c40b08cb900c605640088d2923da046468a8d1d212210942838d1320ca331a0afc4811a2207d40b08cb9000a03c41d080d501a605645ff80bf1a3a1d8c68f83b30772057c4fe8d1682bf08dc78540bf817e0012068c4811a2234840fa800501e2058465c9003074212046888d2103ea00140788161197205dc68a91ed022a34740638d23091634940688003001a44d48b340c7808209fc8498739001a404413b40bf82c232e414580c6800b00140b1857f1a21001613a8d2904ae057c0028d190646058465c818f02b2004405f8d23008209fc8498739001a404413b83a10856348205fc33b1a36024412b80bf1a4a01c40af80051a320c8c0b08cb9031e018c0088331206e022c693852d01de0cf469783a70c22368a1d3c0bf1a4a001468c848d136a1854696433b84ae057c0028d190646058465c818f00c6022481b833182c232e413a8d29209609fc69180bf206509fe0208e8084eb02fca334257817e34942458d232256058465c8041019a02fc692815f000a34642888e811a4e1ce438b950082c715bc05fc159002202fc0668162817f02fc69481611972057c0c780051a320c8c12b872082c705a40b142578c2e24220b1c0bf1a52057c0028d190646058465c818f1a22058c30882571a5e1c8428f8d2b059202fc2e38d2884af058465c815f000a3464191818f11f5058e688815f000a346419181611972063c03181631a5e186c29083a7136a3fe480f8853000e056c9544163817e34a40af80051a320c8c0b08cb91212185c4528d2725ba346c81890110e7245a433640bf88ea057c0028d190646058465c818f002236e413a85131a5e1c8430880bf1a36024419e80ef00da34442bf866f01a3018c42990372126428c39c904f000e41fc0ad8276817f34840028d190466022428981611972057c191818f00c605640088413206e413c13b83ab0ae10016002833f1a5e057c0688d290d72145c19d8d1b0112348418f80df00de063c0b08cb902b2004405f8d17046e058c69282571a5600bc308828d02de34440fa921484af058465c806302b207e4a3788530072207413f4163868605848ce40d1800a057c19d8d1b0112348419f8d2f063e063c0b08cb901a21acc69684910936349469185210082424c0fc81eb1a56171c68a40d1863e0cfc697833b1a363484068816304ae1ee4448841c84af202434c4163863e0cfc697833b1a3634840b08cb9031e02fc68b85211a4a122469191690e821f040b140d182c232e40c780bf1a2e196432d8d2709da348c02080790e721d043fe87c101a2058e71882931a3d034635986910d1e34b424890ed1a4902fe0448063007e0bc411880790e721d043d287c123a641a42078349081a1a44429400580de00440028d29204e349c06880bf1a4903460028d2900de004429380ef0046095a05fc0051a5201bc00880bf1a5614a40778023121102fe0028d2900de24240af81611972004401180ef0a5634bc3098327205e2292002c06f02be063c1a181611972018c00884151a5a008c35f80ef0a1e0cc40688d251a9a34bc05f85370a620a3c6958d27074240bc04580051a220edc68f91291a4100162b981632992001440387431d010cc60b08cb91a5a057c0c781590022108469286310a6614b46978d2b1a4e0a2c142816f06621d5a210c6110a1e058465c815f1a9a34bc2988d27213240d44108e74882b1254692815f0686)))) (q (q (ReplayFast.packedGroup 6 0x34fc2718e5c9c631a2417c4e2b8a2e1ae429f4d0f8bb21a3c3614917a5b2245c30649e793ce34265b48a1f07b62b4a2f6cd091a1d0b7634185ed05ba19da713c2df21ad388e29894b4826f06bc2af813691eb024447a4e17810e4282707c22f1cd50d76288810306ba43926f8c0fd1c1e45a26efd0710e053736384867a9b930e9c4ec814313d536ee6be8bba858f0b1c0024db994e229b41e889dc93cf3474ad489e695232a4454b8643151d368e38894930e25366e01e80fb02fa01da6c0c261073d35fe0448321206d35c604480851ae1345668a90a9299135ee1f48fe29aef117499884148a13142496285029aeb155c0c987aa9ae714c49254d678df635762d887128853064c83087c50f9a1f6c3c2905f08523f9a6adc2030369356644f90609aa71a7c8b24d4d811a0c52697d15b062927864f08d2f07b627e2485c90b07ba255a30dc43d0c3534de08083492a4e086269ac71d167d34be4f08aa89a5b49bc7ee4d2bab5a2ada435c20910d534a66949577027e04f45614d299426276c0a189ec86630cc45144d279b9252cc70a4a3194623a743598eb094631afc3588e9e93a327446938a3707c228c2693c9d107be0f6c5234d25853e0f2a691cf7906290cae197832b1da9348689f858e9a3f2d9c38d8bd09a3b0f741ef89fe9a371b7436b86e30ea9346637086dd0dc6483c8d595310c6d1c86390859492c3079c4b048518bca2142211c37d0845106613484188eb7079c3ad43ad865e0eb223fc51f08fd345e044955093fb00c44fe44bf8be212fa68ac5192509344e26e8f02916b1a2445a44818b3e1202688c513221d341e3188e229a0b046489144c18b32130267bc3eb22fd33ce2f2955299d7177ca9e4ce3aae655fa66ec03b2a69331e03794ca8973074c25c44ed839a13b2661c67f223906e610081b899730434ac44bff80d2403256dc37d28bd2a6e28b94249533019496149fd803a51924f7c01d21c522be457948a835b16ec0d649e5953650d456649d582124afa4b7c05b1fc1258607a8ce292930cf4338918491b307e446c49478b3e1a142a4846d0a0522262e98645111125063ea93e4911322247d7492f95322b6a484c36b1fb5108632b842091f70a1c14586ac91e31bec526837925f9230e2aa8fdd0b0622de09c93fe916b11b4452c65725e5228e145931e911f1914446c5d308ba4c94444d21b105d220e22e8553027e398a440c68706b24cda43ecf79080121ae0a181c490c317ec47087ee90af215c55a8add07ae2a8242bc85715e20f7458c4857879e0f4c5ba45b98b7203bc2dd87128b7316e488f48518d3e459433e86830485204637d83c2901f1b741cc46998d32330c69a480987d20542402c15b0761200617182448fdf0d9c1c547e7a6aa25fa3ecce971c4205dc67a47378e6e1d623ebc193041e102c7f3918f07f51eae25a8abf0cbd1e6e3408f928e4f1c9c38946738cfe19ca3bec36b110d1dee289853c8ef3011c2319507013d1dde12788570f8e56642fd476782be18da3b2c35f08711d8e0f482148eb705f4a4347598ba61bcc36747578df216d4354870e8c1f11b430747298c8a377a393c4330862524c3884721836206dc101858e8e2f341c26f8d048d3b34ec7284699812a330c70b82f71c551a4600f8031029d19be06c911a8cdb052c0a492d48cb70e548f3462f8df21c4a30dc08704621ca488a45c78a4a13422bfc51b23d115c60ef805503b915be02d805703c114ce16593b28a4f11749f943f98cc248741fc4521824e06ca283c055266513b609381fb036512e608484a780aa02da24dc13d07a2061c9fc88da892316cc4f244818da23a8223cc03505ca0bac19e92ce8857466c30544278d060b7c18d426d829609b2211ca4d025a0fac1e24421a942218c8cd8e6727691076a2b839c88333fac32b928c882f182c370839c882b11742fc44138bba19449e5440f86b60af2206cf3b1e220fd474443e384c255121dcc37129b60f9c82d843084db09b400643b3806600840a643a7874e04fc0a08a34874f293c09e8ac0874b024c037833f26850cee049852f23fd02fe05f8d811ace0bc46ba433194ce04f456e42f98a923e7a16ac37928f10b26373927c84f70d9c127956b0596139c0e0838a84ef050c937856c84eb0be412bd0c7070d08fe97393c884271a0c16f867a831f043405a416383f64c4ca3881272701058634488f082bf1b8436c83c282bb1a3c2ec886a82b31a1c13294e281a314540fc8852818f145407c84df0afa066c3bd877710221d2c25c8009013d02fe05f8f0905ea3b1205fc2f705e63afa017c4f3238200849934011820644b2007c0592851002e27980ba800b1204688800b002234640028d21064a0e949218d1c800b002c73b8d21000a046469480111a32120468881611972003c68a81770016033c06580f1066633ac69780770e720f8c9454011916e002a007c00b000a045473b400b800a0354005800f1aee47b2007c1610022001408d800b001e519a008c00b019a1204688800501e2058465c8119022a34a468a801102ee46c468c4011801e34940b08cb90a2a145c6958d2f0c6200ba007c4811a2200140b085130a42147c69491ed1a5e0b24695400d86e60e72005c4811a2200140788161197234840fa800d1a3a045468a817705aa12046888161197200140068d1d022a) (q (ReplayFast.packedGroup 6 0xd5280bc0192925108600c8420a01f0064a2d500d8032515a801c01928a9400600c91428a9700642a54ffb803250ca7dac019275d399e00c8e669f5300648104f7f803248027b8c01922e93c2600c919481df00640774e8980323dfa01bc019006d385693283db254113264e085b10991377e52694750789367e34492189aef248c8c64d2d8b62469a685cea10f3612fa681c5b129f6502c2c94cf190520dac3974cc58baa20c41b586f71115272e1b5892a9387466448146cf8aa61bdc36749b98ba61bcc98d49b3a196164a4d6d3692779269e3688d5c933f1f3c3ac4999849e050c7ee882f1066216c3e7838b071a1b2c9a94991aa621c424c6c14107a234b21fdc193118a46b41fd4985930a39924c3c86d27f51c9e00c83eb0e4d17d63818ddf112a17d48db43b98df60ee24c2ce8910bd0fde2ea84b50aaa117472c9325125620bc1fb9316930312d4738419780321c9a0cac195032e402a428cd0119e63e6442849778db651a42c4911e92e31be468547e58de6174c3f2496385be4dec1094953817a38d402b86728993167400c81a9099246940a587b6929b48b49924941849e45522b7c0191c96537c01b44c9801a0dcc0d484c90ade46bc9dc49398cd21c52498c38106e60532491c0191ee1246e34f94b8920716c4387426d84da1d32474c0192811238e2da911e919b1a9c38848c78e261b6c2cc91a30b1d203e00c93a88e9b00644be91a505b6392a38bc69f217d19dea3f81e28bf31a147cf44eb83f6073411540fd81fa3ea2168c04505ea08c404e874d05a1060e00c814b28b105e608c90a681cb04940b440e3a3b205a206ac717197901c666f81831c2901be0bd817919e101b63418676804f05dc0b88bdc804b04fc6bb40198032009c1e6806d24ce1c64498401980de1c6401383cd12c6009400c88cd07a2248c4c88cc500e2035411385c50e26053c40740d5930e009c46683cd004a00646cf92bb0b9e053c4cf85a51a9501c64c38027079a258c2a484990b9a25dc20c898508ba26b2037c9cb004e0f64463406d804e0f34933893880d7026c180402982b60d949c24027804e1c644c6896301c6009403785a1044e00a449892671d7649b41f385b1128100a60138719118e26344c094ef1236056c4c7806f037600a42a489710a72154c0358139208220bc4148833102e20d43b780710ae901ae4b1822700da01ac1f6817480e3258c20f8189030e03ec0f682170f1a412c03c8cdd008213aa037c8c71302258c03680250032238c0a7813f00de3aec49894ef02b6246c1f68da680df16942d88071133100a60138719131a26044b180290412089c46388e3115a04fc419876f030e056c49885c51d7500a60138719131a260407180d5004a4aec4cc80290dce231c03785cf0b4a01c447192890e16352c26d8687126239f493687d480e3154c4628d7d105224c47e8926d0b06064c4a6406f918e260407180d500da009400c85bd2a9616842cf8ebb11c6053c05b8931027e056c91d4029804e1c644c088c7004e1c644d392bb133226342a9898f12c601c4037806b0052006407286410c8a12ac4d9845708e6340c37c8faf0b3e53d441485cf126220d47da40e592c61c0c44a882b107e4da4456897111c6167c43b85a51185009e4c888cd004e115c4c38f09198a03942fc88330f9e23a44918141071249c41b2895324da24e2474c41912c517e64b180d5003241049328139027e248c4749219290a1a148ef40e59396154c4dc86f312c626b42e980e512fe215442e872f10620d8c8209265027252a449140e58aa61bcc4b1824701ca20a482092650272460449140e5848e26b42e989630e5e0d8c5c4892325064d6467b8938804f261c78489b913223ebc417885b0bf225dc01389ad0ba6400420a40278dce261c78489b913223ebc417886d1052154c37980e5004e272c662870b0cfe1a1c4e182e7120617649d9872f05960d8c7fd4cc5919a261c071806d00d6009400c85990b7a552c2d0899f265223a40a78953032604fc66294968bf3167c2fc89ad1b8b1b9c6e245f98ba617e4800c64313953fee20089529e131be478485c30e253c264c389911e12270c37c865512c601c4037806b1a0649ac25589ad08ae3ebc417885b23f6091c5c494be9fef091c8c54fe3a0221ce48b34fe18a2611ea714c57b09a1258e4b18e29288125ce28f89729fab4cd41c44f938d1e24ba7c1c0b30d120c72794c82f0c86174c90d4f2583da0852788c139208138a638d8962930b01b4035898519b605e467649698ba635da1d1c3a31c51258e4b1871912d13c26038806f0bca1a7c31f4ef38ba6190c2fc47b78dc6392c171840684f7215442f87db0f6e1f3c13d4ef18dca0ffca904ed7a7561c9a762c6750cf60cf4a904ec388da56f2760c13527713afe26f88789d3f167c8624e9da3560c5a745c08f239d35e67458d89020a35e2745c0f701f23c92744c7b705f53a1604d80049cef1a149494e6b89c6011c21e83f32b1a1192731c6e50b13162429794689cbf33e4ae1482596d21c745e8469b9c56209428b83270d721a6a72cc4b526dd395638c8b669137399442d889a8fd31fa472a851b1cb11fa628f85191cbd06760f890dd07ea1fa4807819c9693155c5a44e518dca392e2af855d006d38de58c8b7508162cfa69dc71b0e322d0a34ecd3b0d3a) (ReplayFast.packedGroup 6 0x2c34a478afb15ea27cc580814308ba44b499285f31bf6379c1b4882f020a1a6c8ea89868ea3456c8fc44b191ba1f3439a87c50fa21f2c436813d06ca056c24d909b041a082c7ed8189065e1c443a8868d096148e652f864514b532e62a4871919724b8491e923914d62aec8bd8a34a47b32e49708b771502293c04d815114220e9c002523999721c0497092392476276652994ef13b148eea7b81430f9a20c48208a8522f62dea91cccb925c20b540a88a9c802f005c3fd8466a45b0b545868645162145668ac8434997332e41ac85cd0869486e31785b729463a22907c68d217d32e62a482d50c82486c0ac88a50c12099465c86d9241e487e1a99090a4371c642d7c5af05aa347c38d8b43169a2ad45228af123b711748ed52158dde1bc4580520f862a3de4aab520d86ca2b82904c2d515f6192457c5201894a0b022d7c2d510ae19242d751ff864653ca74ed15b05790dfe74e82bc835700cc00e837f1f6a0b5c0d580eea3ef21a432551ed8aa62bfe2ec84b521612a7e1b5921e8ddb1bb457f49118aaa24421eed501270d0e061c083d307ae2ac21c0caed07ba2a7a09bc381026d47a68f6826704b647a24a1c36b128547b61cb839f029640328f4c183201a0e622d9c2210b6547862a988f691b3148c46c51df80b600da828c37520a1477625586310579476e1b291d6a1630dac8584aff8dde1bc457f51b1813646c28ecd3bb09d134862cc8d20a3af050c9a34d218db234828e7c6f9273222ac38987111027080c40951b995420f7c4f951b78b4a18ba8d8c13f000946b637391ab8d0a3e1a8d3cd5d20c946765228a05027e001402e814e9cef09a473b51858b6218ba8bdc09b1b9245de0a88004953b29bc51c8a9d15e92abe95e8aca953b026c0a1800490c7527c0a192388b5f4c4454e83d7155d111e092907285ab1bec2d786e70046190416a85df0cfe4b9c661860910c6111c1be86e502622ab2223c67f0bbe1b9c22342d585aa45ac2d747a78b62240c2cc8e4b22f6163a16ad149233a1bec3898711212216c419e828705aa4ddc8a485af233a45dc3d342d5a8ea0b541e551778df61b9c1f5911f249245dc47d815ea1d351d45564d218dbe16c469089028f4f43a438c871b169a2d5c3d38ab524e22c720afc15f01c545de37d9177078143a68c290e9156a191c55850e9a1d2191c4f451a3a38248a28d0c71b1639467601185af2292177437d86e701c60a2c320939b2605442638c9108a337530484f86a509a146661aa8229086946566e48a770acd463e02b805b03c546161ef83dd0f4d460637d83cb22ef0a1c84848a58d0e22928bac4ab2a024fa44d2850501b602d28b5c2692a8945761ac903a9d8b2aec49784b51595111e8a890331e16111c1bc8ec4a2a309ac12e8036a2973a2425545b38b66173a4f4c3e107ba27a28a4c6fb20bd450e4158faea27b16643854721a25e12aa1e2c01d01710a3639081270b29059637e83c3078a0a340b29110a26f03ec8af458b8b161b92894d44f0739157e2ae855f09a6534c2c950e7a8ea4b8a6efc3791bbd3c16a3a8f048b5f439c2d786450c9244a438d8b6ca26b0d9c896512980461c9c89441b7824e06da2f9c3670aa6527c2f98276a25b0f7c91751298b5e1924894912b8e362d5a894c5af0c9243bc88e85af05161bf4324871b140a2d341ef927121fa2c7288fcebb0a6e492288ec71b1569446e8748a0507be2ad2874c3e121d1443603f82bea2131c6c522509da13a41823b2c3eb0ec91d9e37e83390ecd441e38c91018e362d9a2d7c0230e321c6c3938b668997089c1f58432898316bc2c784c110ee132c2669326a1fb0de45269475079543be37e837121db0fa4985502f8a6e40ba207c081081d43ae1f5934080ff50c414586fd00fe400c1e143c7824a0f1a873c0230e4d20e62a98143107143961148764a1c7049c0a750dd8686416286bc37307da5292869c0b30b46077a865c3ed1b01367e2cf8d9e8d431a84927852d22c9431604d81931f8142d61b590a9859642a2859d2fb079542c61659258a15b0d9439450a9896a155c0c9931d0b0d2afe55f92328fdf093c3f750a1a0c2155c84ec19327a54246a998710a1171be476b508381c60f0283dc35306b603ba838c1fd02d93cf606d80eb0455361e47a87109b0706841aa4d158afa3452660c6670d1532fe2ab80298dee0f4401440d58d3a03540bd9071197e137c26e8d82997f3cf42718d8681ab035466084dd09c632fa838cd891e96138479f506f86423b52835c711067210d2834c5b720cf1ab438a50658faa417e2db8712a0b748d405584ff10ee16d42db80ef06ae416233bc67703c1414e3ea81dea0a31a441ce5049a75640761af901c8e4f1bec3934813902606cc1c0938ea08f167c9d584811d420d6438986d7086a16d42db9395208708a4077416382c622ae2d888c682c74b8c455837307da10c421994a506ae058a3dbc10b0175006600c87b691eb006447a4e8b80323a2a81cc0192929394600c8e509c9700647254ed780323b5a4b7c01912dd368e00c8da28b7300642dc442b803210aa20ec01908390cee00c833a9f7300647dc466d803219b2813c019204d003e00c800e9e170064785503380325362126c019049940be00c938aa0430064a30501f8032466a030c01900c1407600c90b286ff00641bf43558032))) (q (ReplayFast.packedGroup 6 0x2b638c85e905b62e6c3228b9f1746175490480ad00462664560836514222e440ad898f0e3626ac113921b1dee4aec2d28b950aae1db24ccc5e905b62e6c3228b9f0046257658a88f88bd30b6c16a85e912ba27cc50e8a15133227aa4aec0ad05b617a44ae82d5245a2a84580912d0e3644d41b18af115c21d5c9a78227209210d24aec5e905b602b438d895d116322c455a495d92ba16840118227243621dc95d85a514ee2acc5db8ac514f22eba559d4ef1a962b2a4aecacf29de2962463c757217e1aac7dc45e9815a1ba42d0898f05b61c6c5bd88c70bd22acc5b38a9d16e22d5c2ea8d0b0aa6056c58e877d106e46dc2ba48c78e3628141f688c68bd31c6c5bd898f004617a458a8b6716862dc45ab85d5264a117437c87570aa6056c414892b106a0d8c1b58575163a16949a793951d123ee22f4c71b0b422a741f6903b06b2511a16dc2db05aa02b4011871b0bd232e455a895d11f132e611385a10df21d5c90d94910b9e16dc077835f086917a638d82d50c8232e42f48b4c99731c6c16a86410bd22ad44aecaf1140a22c6a778b568bd317a4135846f0c161b64a4890908bd3168416486e70e16089c87084190bd2054c01881271cfa03641af8081116117a611394850172042c21a4419844e4ec216dc0ad04d219040118bc9073a05249e8842b1cce04e416d82d5131e1c6c47c8af1140a2dc45ab841902b62db47e586f908ea17a220cc2d500460b6c578864117924f441348b5702b610644ae4bc98dc20dd41bb8e6727ad25765ab85530bb20b5457886e7004619041ce8139029241047e5842b203e20bc414861308ae11ac372886d0e5e197c6b78fa306d612b42d28997163910662a985d905aa008c16d8af104d2190436e86d9073a4f5c09c814908ae399c8208fcb125620bc309836b10da198458e82c52a9d0b6e4ae8feb0832052c16d46ff824e054a34dd21b1f024aec2b04271893221da056c69b0dfe1c6c05682d5004619041348bc915e229145028b71169a04fc1388b6d0bb22d5c820855302b620bc414872f1f9621b41b58613163a4f7433042718e3628145228b4d027e183c5a186e90bba556413893c30df24fdc05e809b233a513c0024bc992ba3fac20c869106ee399a5bdc2d500462bc49168b1587da22a254ecb670c8a2db252ccbaf0c8a2eca4ecd5a3143926ee1f686e904c20d6486b94a51a320c5a34dc0ad0d36008c1f689d913762e6c454956e93b3008c454827693771a6c05683ed004626ec454922c93771a6c05683ed118e04fc37f89bb14b22f345e481630bb22cd41b589d9175d296609f80ad0c8a2f4c2ea816316720dac5d989d9a3c241024ddc0ad07da008c45449878066134a463c023143a191451088a98df2065a34dc2d50e3628145b38a45169a2bc43228b6d16ae17ce37c92231af909c6138841285b711ac80640ad8e3202b416d8acf146a2b545608dc9158a2b0449785d913d60b54550898f0aa622b46be815b105e20a42d28fcb10da1cbc309836b154e231c32f91ad1d890b6e38c82db09624bfc0ac80bd015a13a651a8abb14d645ec56042db8e3202b456880ad146a0b545508cb9158205444f58dc907b21d5c274859f05b62b143b5882b115913a655d845d0ada20bc41988170ede0b6c2cc8ec515961354274936f0b9602546b042db958a35f40ad89ba84ef48e43238a5883230b6c12240ad8e3202b416a85f2815b02b465c82d503222bec5d18b9f14220f4c2ec88dd0f8a4d6416a8afb1722056c6f34191815a37240c8827707a653dc3e68831208246b416a8bb30c8a16ba13bccb90c8248b4373846d0d0a183cade88b50bf209ac37086d90e6245d20c8cdc9015a32e413b83d306ca4d1c22b869b114a37241e994f70f9a20c4820878516f6465454292bb0412064234dcb8108ba261a13bc2d5162a27cc8dc8af51602218c456922f15c220a41b1840311563f440c693b7160d02b638c80ad05aa190438082770be7293c4ec8a3884ef05440ac92ff096202f413b8a1116ee2a041d38e84896309ac209427782a24bfc0ac86e704ee115c9e1826b017a48ec54e4277a3ae09dc1b291cf15c102b638c82d5015a293c51c8a6314b617545298553284502b625880ad08ae32e416a86410b5e1c6c380869b0be60d948eb88a917211a6e22b86890d360d948eb8ba3169a504c8238359048e127c1bf40ad89620b542d78cb905aa1c0405685f311522e445db8a79230a29da454c99917462a0450885d5049e056c4548de78936155c10492bb17292666a77855314f228922f9c98f15f629bc58085f313322b844558b06815b167c3448e310a0602b43ab86f90b3e3a8438989a70b6e528c84a49ab91f253bc502469b931e2bec5808af10be6411c57045af930e2c32258c6110d36115c2d786f905aa263c6fd8701096116be34d84570e020b544c785af0c22008c37c89ab09630d944c38de723ae12c45c849ab8eae1be44c78b0d15f62c042f991d715c20d8c3178403272a16dc8cc8fb68d370b544c786110e361c0434d86f91bf60d944c38de7074e12c45c88bb7150a26ac5bd4dfb961a523c57d8af514de050c4d5469b8b5e0d640a882ef131e184465c86f90d360d944c38de711ba1f34258883117224cbc5bd44b1a9de2ddc5d185d50961379e5088a0b23ad261e5cd8a1d29de2eba34dc2d5131e) (q (ReplayFast.packedGroup 6 0x17b642e88311f9a41542f6489b9cca25fc5ea45ed97422e943478dfa8ad30fb44e78b1521ca36ec4d585470b6a1d545058ffb04ce40341cc812b024e53ec13486e90272091c38c84310e2a0a9c1548f8f0956115c2f68a770ad202b4417889b10b62f4c8e28bcc8bdb02b42f68ba2913720bc418885b113a399486b929e8bdb2bec44d8b9a80df0fb44e78b1521ca36ec4d58547141609a4130816304ce1d547fd900d073204ac09394fb13de02d4726868b09ae486412385cb08720d0c15382a900de22247888a2913f217b44ee4dbb87da273c6dd8a0a9bf729445948b971bf6064c70450d787b22c32865c5ff238a11745c34dbb9b7637e62da86a50e29282e1f68df891131c6450588888eab0fb44e780330042053c3aa8398935710c41ab80ef135610cc0ff8714911328545108a11111228721d1ca97074628a2851c6e12076403284dd39d1f620b02727ca51172e2ca45bc8d75172536ee872843127620d5c11080ee91072e9c5148a67178e525c59f45ed82ba288a1d1cb8f174e299c5e88883177503565d38b191b76299a037c06f01aa2e020bdc0712ace17b40bd83a31c9d42565d38bc7260a2f4282ad3750acd411e37086dd295d40ee2639120a03f25fc50f500f893e12741604e478a96391c2824fff971e2f445eb8969174d3fae22e8ba69d4b2f047ee8ba09c9311a42a584aa80df01bc67f8ea502ee39227e5cba716322f4459f8bc717ae2f647c0c6f507ed37e61cb89cf0eab1b740cb4315862a0c7434187549a4f349c0be81771b59254652e8bbf166e525c5ce494b929625446fc45e38c16105c2f185e10305337ea598cde8d33056c34c4f11944e03545c64e47a07e41526c4c359087125169fa909301e63622309c6130c2a185c7a446139dca184c77748c9867a0b92038c8c9128a391c1d58eea80df01bc0384ec1806600840a74eb9a2260e7a2a8c6e902720e442a84e778dd227041b98e509ccf1c6457a4e3186064f12715c0b701b21d52686c03d00760012672c0fb043117b668685ed19ca15f45d54dfb9726056c57e4de799aa1c4a4d5c3390d5909be8de826f13560e7a6eac13f1b93190c4b44db5851619548864b89867e1c425b5c5d924152d9668586f90eae4e540d680ee96bb0244046831a96ab48dc42f4b4b8d0e1b9c9394b1b8dba2642395c72b04a929e65a88a7895e34544a714aef88ba2602521c687281d280e38d95aa92bf2d344d68b4287af05641328687062e3de432b82ba85b71c6c38c8af084db37241d38a1083230b6c57782db14062e2413680ad03221bb416d83d70e06225441593790e3609a44af8bc91e220e72501c71b16a909b65c481910dda0b6c1eb826d26f21c6c05683d70e0622544158b6b14062d545b285d3115a154c521877d097e2c6a1ebc3d707b2280a136cb8904c2064437682db015a1c0c38d8893106a225441586ed16964c545b58a0316aa2d942e988ad0aa6290c3be857516361694006826d02723f745ae4b8985b62bbc49789df015a1bc41b28703112a1c6c5c442db8e360b6a5b3cf7905712c763378f7093c7195c134860e866f0cdc14748b184d2195c1f0cdd50d0e2f246f342db8e322bc438c83e10e320b6c0c88db514090b6e38c8b57015a4e8c3818893112a20ac38c88b1169a154c820813916da17643be8b1d001a0b6c1348b6691631c645a68553116228049ad89e29bcf4f448074db591622d326b7c5a51a89358604d82c505fd2f2632b8bc8835700ac0d545b38b3216ca3b3c3370ecd1d366a0874c84db35041364d19820a38aa1dfc6df077d2ebe0818bae9a171b746ae48dd87a223724fec03313f9341e03490a280c31b8c03042538076094a555c3711555086e07d821a99af03a4a4c45ab83e616aa3cbc3230f2d04060808ffe802307b40084cb98202335a063c1f3018d0efe22983be976f1a0cadc4baf83da085a1c0c38129a92e265a5927514052dc638d871916ce1ddc9fb4b018e3244724d5c05d2225153e32993c285b717542a994b127f90a263298e76832326ac6cf86551356098416d800d047a0dcc4e08b010cda06440c18483138219b41b986e90df24d3c31d863508920a2435489bb0a9e03ba22ac4550db618ea580c9ab04c20b6c006837313821ba437c81590eae2acc9ca8e8901de0d6c04082bd1602053c02e80550956046c68390fe960304ac7268b7085b7195416d495d863a0c6c1a982ec85b726ac13086e912ba0fb48658b8906b20b6c68c8db5097210e24aec9ab1b3e33e44d5815907c602b438c871b131e25741f08b0096f70d4c15d4b718c6612aa580cb43135a2d9a4f9c44923dd26ae4f9916b160226aa5a4c71907c126ae37c89f30ca609a42ee93d70dd211ac4d58373001a1b94a2791850ac126ae4f986f919f2194c2ee93d708d612c413486e9179244a44d549f3a1de27ca5a3c6fd21d90f861f083d7274d27ce4f98b018df20fb44e7819693e71c644f98b01097e4402580c71913e6270438d895d15e228145ab85f3148927ce90a80ad220223e438d8af116e228145ab8b1d07b217542a9836b25290f8657883e113e5226e1ec889a956755543174a7996922d1a4ddc6551d7212aa4d5c0371ff60a141228f910c6d2666132835905851db611385a1290a049c0ef45e98e121b94a278ec083230a140c845518aa21b9216dc6891375) (ReplayFast.packedGroup 6 0x462c09c864111e31f5c7ff48b38faa080c38a47d78e3a1a865b48b6f168a37245a745bb96321f5c5e3441d940e2dbc5a28dd5169d0cde010801f0d4e1a9417284d10cf50b7685281b481631c741dc402580de1ba401283e303221a0c7c3802504c202c403783e303221a0c19b8d530df21a7c48d88b311f233cc68086a110a22a7c996835b0b76429a058c02500de0f8c0c883370d3e0b742f286f90d0622cc13086e911e24b3c47c8cf305320c74058841d289e00da47cc655066d23c6012806f07c6064434183371aa61be448d88b304c219546798d010d42214422580a7814e0a6420d40a78d3e0b742f286f90dd2029c1c880551ca1029e34f9569083a029c66385bb8b7642fa19bc6e9004a01bc1f181910d063e1c01283e300de064434183370ea31ba4a074337804a01bc1f181910d0609843a883971a163604478835b094e0c6c1628375047a3ae402883370c822d2447c48f18ea2009403783e303221a0c130831d139e349a3a8c02507c61ba403781910d06503c012806f07c606441308ce90ea2109e5db8055084d1d4601283e30dd201bc0c88683227a33a41e68aab04c223c43a8835b094e0c6c1628d2d11f123c6037802507c61ba40c88683227a0f3432082b3253e349c44a82c511e133a60128261073a0ddc555806f07c6064434188b31b7a1d441588ce89b7b01bc01283e303220acc69382c504c219041ce800d079a342c47c4ce982d61b746d18ce91a5b1c6c54e4ce997a62222664ccc91b7a33a40b98e0c8ea3009403783e303221a0c130831d0ea2349a555c02500de0f8ca618190804b2aac1b8802504d20fa41cb4cf984d2462a555c02504d201bc522d18b032123e694f889511e31f7438c871b05b640ec5af8a4506d63f3a400c2c71b95112622492b48bdf17bc975463f8df60a1c1e14595938216548f440259a5a0dc431f80250dfa4c2a3d3c6fb21d22932012c0251a5a0dc431f8397048e35ec09c82d500de1e9c40087190e36441c56c88f916be3f0c73247a78e321c6c88388f916be4f9c5a140259a5a1bec1b8863f004a0e5c12d8d7b029601bc82a8811050e33e43d340259a5a0dc431f86fb261618fc696802511e229340d78aaa804b34b416a806f1c121c6438d9107207623e45af8a05148a2db42aa9497118a064c2e98209105200947e88b430b06167c2d292f49c13359c696c06f169201bc0c886e91a5a0dcc4e0863f1d4a47a411e85eb1c12391a752cd2d0c7e08f412d806f032227041338ea528e238241b986e91d823c445a48e469a5b01bc0c886e91c562d2469650558b4216c446981a723d200d4010856ea0771c648d04fcd8caa18da696c1911a5a441a7c7cb0d0c8e2c2a54eca9d0c92191c5b14e0980de0644400c6e91c551bb637c869f0caa200231fc3e900de064431f9107079a1bb40c88d2d8e32263c38d895f0c822a7442885b10e2d1bb60c883cd0d024a443764b578b62430c69646ed8e32064432c88f90e36291450286ed0c82191454e91bf12471be440046eda53e225441588ad16ad18fe3748e2b079a01bc704863f001a37ec7c7463f9c121bb43748e2b079a01bc7c781839382052c0a48923072a0dcc37486f90d3e060c226863f054218d2376c6e91c560f3403786ed001a37ec7234ea58b6216643aa856e9c8f1c6c7528e548ddb1ba471583cd00de38247e685b10e2e1c6c376493992721002376c6ed0e32391a7e6ce090dd23b041e6837300de3c443748e2b1f1f1c6c7524f118df217949754ea58e32263c723ca9d12bd38ae3408f869c1301bc88345eb8bd61be434f844d0c7e0a5c31a41c5841e07126fdc2ad052633ca5bfcfdd0ada11745bf4dcd88061484458c0e905ce1002307c2690cae183c374868711622294304825f08de1b7c36c895d1c5627ba6ddc45d260e1052697c2b11a5d19de1bb867709a237326a0c49101dd20062f291e3048618da09ac6e90906450409a8ffa830727040c185e51001349e34195b499bf1ba495b4801850a2002667cb3f14ce2c645148ba707f62f1a5eaca1f173a2efc59b8a5d294e2da21dcc3b9145113c695b85c309e2163a5e9cd2719be333a33bc17b00b219da5e6c2690ca64b9a5b3cb3705962a3a073c44d01ce4fa258acd411c961642263c4c70ced26962e691a28d332bcc5038a7b0d322d620bdc3770cee05ec9dc84c78172035c3ea446988d21a042638549134916560d4859d0aba133c2ca4a9f8126112c8f44a778dd2432223cc5eb08f240ea22ac5e708a9282e28f913693df56dc18b49cfa2b62d9a4d5d571174d0cde1618337057d25463409121119219d244dc9070596255a3aac599265517b6a0e8b4e8ad31a047cf43ed8c8628a21dccb1902b62eea0bdc373201a11e4851416381d2035c1b0415da39a100a037c3b907da46a41f689cf162a058c3aa8a0b048e098413482671ff640341cc81390256049ca7d8dbb00de05745138a2913b628644fc8a1f13ba288c4fa85d50d1e064c54f415d815a1c645088a15144228748e3904080df0fb44e78b1521ca36ec4d585470b6a01bc2cf85cf0412058c505826904ce1d547fd900d073204ac09394fb04c227bc2b48951110605743218ba114c22f04a4b8b3a82bb43944d585b501da4b340758139048e226c42e88311d4a17b4723848b201e127424f834302f6523c571815d14e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0128bb704890a363488dcc84a328a480f8a22848b2aac50340b195062de404d8a5080c30914058828d02960e441ca813900c2009403786e9281e09441f086830d4211dc2d8874c88ef11dc38e8b8f17762f1c5d38bd9096a41048be8e5884a31ba4058940f048a151c12884c90d1511de5ce8b8517622f3c5e58bbf096a41042ec882f105221b47e8866526d64eda128c025051a151c1f48139079a01bc35081898e3a2e3c51489cd16322f5c1dc8bbb152e2f445d386f50ba6154c5bf845d125620bc414883306da0dbc42d88350ede17f42bb81870312094423b82111175151e12280b10a8e16c4a5b897d132e4b74481454781620a341ca8061048a27042f1845725ce0fa4a7c8139004a01bc9c1856d0e3a2dbc5a28b6116e6151c20b456d971e2f5c1dc8a97178e2e9c5ec856d096a17644178e1d102e21b49e04547905e12d48b84245851a0e540588061048a0fa437485a1281e1a0c2b788d30fae4aec2a384a51a06068c0e8907b1a460af22b7c025048a0fa437480b1281e1a0c037828d02720e5403083e105031a8438e867c848b02c4146814902960e441ca80610dd2503c2bc823f0fae4aec4d281a3234e234c2d8940f0b421a2c2b78e89050209123ebc5b1039a1c864788712847f234c2d885a10bc608fc24c92ba847f073438986db047d141e57e8b9717262e845ce8b290a0e51141b587e48af3009414683e9027201bc2bc85bb8fae2e3c58c8bd717762cfc5e88ba70dea174c2a989428af3009414683e900de0e5403092e70af21c745c78b1917ae2eec54b8b3f178e2e9c5ec86f523d915e653d8af316de2d1458f8a7916c22dcc37a8afe8a0f2bf45d28a831ef62ca220bcb5920822d3a146c0b1051a09841ce83770dba1b8c00683e9004a01bc374940f0d06141a146c28d016215e40068417073915e6058828d0b62069c374940f0af2167412d826904ce15bc34544178b62069c37186dd01490a36146800d04d202c42d082672772069415282ab04b6439c1b983e90dd2503c030802500de1a2c20b91612a823bdc2d28721095616ec073472187d202c414685a1274a003413393b9034a1ba4a0782690d160094030841722c2550477b85a5054a0aac12d90e706e601bc78585bb8e1a4dfc263cbd3084e2c645dd8bc71a962e9a213ccc914621afc20ecdab1999105e1b986e9281e171449c428d81621684030828d04d2099c15593b9098e00cc239835322c255043908ef686a717342e284ab26ba1c52146c0b10b420e7436e837720ca06b620d81dc816302c420e8391082e098403083e900de16642d888d32a8e0a340d6814f10fa014420782bd04560d4c74492ba851b1ba41f4913d0d061664130806100de157c95d90511d822e2499386db051902c621383e9083a53e41c88139082e0984030802500de331c76086a123de135c47c840110fa103c25385bb060e337c058469d945228345118a131b92287a058cccf170202c434e4ccf8e3a3ffa2ddc2bd00a216ea663c3e9082e109c20e839104c20184343825f0c123e5c36c805d171216ee8718402884f0fa420e841704c20184012806f084e04e42dd92e70fad107620b8261073a342c20e4b1b963634ba5c4c9911a5e261c90f82bc930f2e24147441d882e0984006802507d20e74030806f0dc2182420e43159d3a0c522afc5b10b323cf42af8d030b1e261ca69475194f6291c5798b4516b22c7c5b090b516e5105e0378025082e04e43a88a5da6fe2974350c6a116e91d4620b83e9072a0094030891b00de4b9c9bf846f804a0fa4a7c839100de11bc760869109ae1d446e68bb78e3a2a7a237c5991a4216c4aa393db08de053a20bc06f004a0fa4030891b082e2d269bf8aab14bb1c741d1ca67041e0e8a4e5ca610c86297220bc06f004a4dfc1348061082e115c00692e7004a0fa448d806f15561c745ec8b1917ae2eec5d38b3f0bb21bd42a989ca955729ec5238b4523622d3a4e7cbd9171e2c645dd8a9714ce2f1c85a8b3e826f003409b8ffa92374d2c3db8731017602f415e80d9003e0a3a478c6db29f50186012864100c204e4037865711e11d4653d8a4715e62dcc5a28b5916c2026c0ad84b51a7d106e2e28712866f3e44388406180de00941f48061055a003420d839d0dc61b741bb83370a0f168405282c90e26169433e85070e3a2bcc58f8b7316de2d145ac8b611f022d3a33ecb8f1f962eea283cb9d170a2efc5e78bcb26ea343a20dc0610dd20cdca0786570d150cde156839d001a0fa4012806f1a16195c20e406180c20cdc3418750866f19f415982ad00c2106c28384b925760cda47cc7d70b7519f6156839d1a160cde1f482b300c20ab419b8ebd155519de037841c866f530c030c33702720184320802500de1ba489e867f11e109162ce86db15d21b64a0785b1287215bc3358244866f0184156800d073a1b8c36e8377014b469ca7d4061855a018447c800c80c30ab4320802500de01848c5813911e1018648d89cf055a0e7415b8b4906ea2334370802100c219f4425870e80c3008400d8375119a1b8435386a526ba0cdc26886770e12018405280ef287a1c4a466c8cd05c92d262d0817ba74a05ea2ddca67167e28a42dd8b74939f0fa44e78aab80de009420eca9f0e3a291c20e8b68953f38dc66749cf855a462a48dc2ad0dba0e7447cc02500de) (ReplayFast.packedGroup 6 0x47ec7d78bb8826b0e742d193a500c2009422b8549118e12ac2d285c503ba04d4263418980de009403080a7051204fc1f486e91c560f34a28882526ea4dfc37c95c30cda052c4148550829709443e8814b0e3a2bcc5ac8b730dee0dac2ea872e829738dc58c89091775029e09f80610df216840538377072206b2053c02502960984053813f07d21684164806f00c21d5c37c839d0292469c681815d904a057438e8b3f16322eec5ec8ba70a8e0dac37b941682bb2bcc5a28b59163e2d845b98b4f0dee0fda0a5c061027e1ba4a0785a10df225c434582690a9e052c1bb8391234e4f320a5c13f00c21ba4a0789710d1609a42a785dd0ca61be41ce93d10bd208fc22440a780c21be4341869f1ac655a40bd91650caa0ef426684cf014d04fe09f836307d20184012806f0dd2342c0a582891c564dfca288a9f17aa4dd438e8a4715e62d645b986f7031222b20a5c06f00c20fa409f8d0b06ee05ac1c7839106ea1b8437180250dd2052c0bd8b1b02ba19543ab86f9083618bc2db85c313764f7c3558631062a41ec0118bd3119d057601283e9027e05740308d0b00de052c0bd8375071e2c6c5ea84570caa342c0bd86e106c61be420d848b09320e5c82386350baa0a64346837f1c9e1c249ba892b0b9e15942d2882f105221b47e8865f10761bdc57b8e69161105ee32a885082bb01bc03083e9027e342c0128159179a0e8a09fc0610df2357401283e900c201bc09f8dfb04d205ea09fc0610df23574012815d00c20fa46cf86ed00de04fc0bdd451153e2f549ba871d15e62d6458f817b16e6331420b41898baa23da0aec061230a1ba41f480610df201bc012813f02960e747608fa32b86057434889911a5e27cc3ab8655031212ac8a08633217e0af42db907a831301842e1862e82bb1be434185e50e2e398c6a9414b92e246141d1413f80c200940378159179a0a242a7937f1c6a11bc1ce40e78a963e82030c0e700c255141b987a680c30184374813f19c2039c09f8189004a052c03784bf104904fe09f86e91f12018209fc06100de00940a580e706e627040e2815d1d821a4414688b1080606bc0c690e31ff601542a492bb0cde08ac08a82e7027e1a620e2c18900de0094073800d048e07145b48b6f16ea0f8c4bf41c586e6100c0c6813f8e3a299c5148bbb174e04fc0e28fd91159035606a8a2882971ba4715806081cf01843748f8900c20914012806f0dd20a041f483710df618fc6bd95451022052c0a4825b052e0a5407395c3229239248f44281804a15b4030824500de0e6409c8477073613141fd85ed073e4dd414083d58e3a2c641ea8a28898b04e41cf945126fe0e6c9ba82510b761c74140caf305022dba1cfc549073d11de122929700c10e660308245098a15e41cc439b96d20e6c90e8476898b01bc012856d00c209141e6937f0b464e948d68595073a091c12d82670992392c2d89439034e13147fd44c98a0e4dd42af82510b761c745798b6f09922d622ddcbd71c6e2c645dd890906d61cda2cac061048a15e62d186dd0adf0ddc0d6d1a7035915b603082450b4629da283c507169d157e5b48b3717962e74587839b179e4dd437a836b254d0fee58f8ae307aa27e2128cd35163d0916122806f004a157c12382691ace2f5410783fb07c609448e28b3b16de29845d094a71781157eaa28244841f2dd45338a29041e220a1f1c85d10621c741f143fb97aa272c3218b3b16de2e845e094a714450f8e0bd8416848b01bc0128061031209121cbcb7314ca2cf45e28ba5294e289a122c3970b622d5c2a492bb1e7a09121cbca9f17aa1c745798b6f163e2d3c5a8817b0503105c37a85d319e1091633790668313278c030417b948e281c09f8b4e814b29c453a8a2d150629ec4ee8a8b08160fea030c061014a0dcca52823d04d20914374817b0d16503a0bdc245014a0dcc03094a5047a1e9ca38802504d204e403785950d421a740c483d5283a2c3c57b8b131b922c62052c061072e3604a52837707c605ec012806f0c1e04e436e86e3014a0a021cbc17b048a1ba4a07839722d61a2a1cbc6e9048a503c0bd839704d21a2a1cfc7d725750e5e03082450b421ba41cf83970296052436e8375130e469c20d870b0ada077a0bdc2450b421ba4030802500de4154a0786830cfe05ec0a581490abe0dc437d863f10224524aa289f305060a5414b80e72b86452a2afc24500c2168482a86e9281e1a0c0bd81390cfe157a2b6d32123960ae22afc02500de16ea0bdc399073e099c0bd4245848a018411e8373294a51c4134802500de04e452e45479fd62e3a264c36b137111de5e78bd117964ecc5b38bce87372c3c5e78b371ef62a3a137c67b0cea1a9c8fe424584de359c122826f00c2166468585b111a6551c76088e8848b01841378245004a01bc685855f11a60e6c95d825b04ce392ca7d84a5239a05d49bf426f84de091403086e908ee0dc437d88110506132476085ee899311dc030826f07c6009403791b326962d2223bc0250cee09be030826f048a45ac037802507471d4438e89ce848b09146858245074601bc1b88393231604e401288f88747091468583a287c3466c222909e874709140308d8106e20f84030839e848b33e4122806f004a04e43508061294a0e8a122c06f004a0184a52839b2696091467c83a38e3a0e8c51443e1a696)) (q (ReplayFast.packedGroup 6 0x1c641c78ad088df003494f88950f8e20ac38c826d071e2b042378aba8adb36748dc456586be0d5c65d80ee874732ec1d184348ac3050470a43bf8b3a2c521bec531077d0656043819482cb0df40b2455f866623622a8c103205914a637d90fc8a0f4cfc38744e98b6e13368cc80ee89930b7c6a88814898f093c856415d94d22ae4519892f154a057456444c58aa64a52260c71915a112c604a9484894f48d42d084c11a8111de16f8963080a52ac2988d8288df117436289ac889300c40d94383870648aa18ac71904d9071618a81c507d31bf42ee854f0ca20a2c245863a857f194c1f4828b27120afc0889122838b11240e284268893462c18a9149038a003414686e7253e224c224846f1ace0c52237c71915b21c6c4c7903b14f22ad422acb6b16d911364f48ab107be2802224c6fb06f2460478280e285d701541754427801a105e38c911a88271c64884871b169a0e5c55a440f82863f520e2c315038a103ca7187090a9e11ac20985dd0dce089c91a869b2041103e18a918b07ab0f541ab8268838b00340a8840f23160c5414686e70df6492475d911f22920ce42e286ad0bba153c32880e308ae127c21983cd0389103e18a83d59d76171421a43c5878a0f521fdc2270b4239ea1fbd44f122d0fa6329952c87c750fc83983c087ab089c2d0876d20a50ee61f586d90dc218fc84843a38442410a0cbc6fb032d0c560068315073f0e7c38c91b8873f1c641bfc3d307b227aa18ac37f0dce168493e831507aa0dfc1dc8191001a0a341cf8719291e0644550898f15c2356494f8139074622521cfc227073e0fa21eac37f0772064418a800d051a2d2c1ea929f027222543e3882b0e320e3c55043b98cfe0dfc373940e862b0dfc3738a430e320c521cfd399086610d40d28357056651ec9e1860b0db2424218ac31506fe462c0c8828d0de21c0c44a883f10561f743e3800d073e0ee21d1c227107e1f742d081dd031a0fa41d1956b16622c8c9138b2c874729f4544922715090e7e11385a1073e236c09c81dd031a0f8cab583e916620e8c5918b270ac63e121f4c2270b42077421a81a1209216d411e887687c72e8c0a08a248773089c41f882b0b420ee218ac37f23160644113828d0de21c0c44a85a1001a4aec45583d502721c643ee87c711b60c521eacd21044e4aeca4290db077b195c305431594d624bc55382cb062a063411e8d0287732b2c55d8ac1073624ba1d1cb31257a2c9a1cfca9314fa2a041cd8a88873b2abc560439ba76e22dc7ee43998e322aea1cbc1430d8e4be438143918286506ca7b437f948a0dfc3439309110205641ac915b1ef2195c15e438f91b60e2497b8afa86ff00341468719072213a41c7826d072e0dfc51c809b14dd0dfe1b283d306fe0e221cbc15104da00121c8c657017a12c448d438f96ee2bd452483d329ee0dfe7f2929e86ef19fc2ef8433256610d21a0c325084a34da19bc2f71b090c568c383fd06d62a82175c9ef094e036417642e1a166100a146c64125ce02b2144cb7901362a0a140d4c110360b94076924a84d31bec848415d85960572133cb25096a2cca130c8cd05d5096e38c8b6c848b56ec0c1423f943212d4506423d8a5614a438a420f912a4a7a0e2cbd3253e1c6444a8a15228628420d6c2e1068106265a28b73096a2d820c1c6a70d4a03ba0aec1931f19052e1fe917902930b1409fc4ad213d04de38e8af2826b04d458186f3162504d637a86f71769035638c8b9a814b2a1c04d8b7c80df190466180ac80c303a40759068804b15242e3400d80c202941b98b47014a0dcc01293ed0dd2029403086f906e600344e080250cda1b940a484490ac2113403794a50df21c4c2e189ba80df1ba4052837300c21be4915934f1382503c9ca80d504d217ac03740d5814a0dcc03086f9272a1ba4a0789c1269e08f42a7818300df100c34581d10a961412012c00d004a018437c86911d8202941b989c1120616c42cc939515661d545b286551d1200dc7fd80812576017408a91dc804b02941b9800d08021a4403086e90df23b047d186e50bca373416b82610bba27043ab8d9f156627cc07786551d12103c040862b0955003603086f9014a0dcc4e086e928e20034873825b055a0a4c201806f004a06947fd8f0b089a48ac22a406f814a0034133825b1382018473b85e7026d009601280a5001a09a437480610df20dcc13094711bf6100c12d88b11efa1b942e8806f054a0ab4155824721ce27049ca88251d1204d422b84ab0c4e42fc2d285c501aa0f8c2fd871d084e281a09ac5fd07c642545ec40a78d660bea052c061014a1bf41b880a726150296030918500c204d414480a7014a00946cf86ed0df20cdc0378de704a2570c41291e90066419409f8a7b140e2bcc5ac8b6116e629e416586f702b61754858877d1c0e20dc2be8574827f0f5438e83b9152e38b45ec40a5826a01846cf86ed004a01bc37c8d5d1bce0cdc16e820f014a094438e8a47140e2bcc5ac8b6116e6064c6a1413580de0184012813502b225c48c2815c826b01bc03080a7004a1ba44b89185026a503c34594e92b862f2209ac02500de01844b883a2814f04fc05385a300c21be48c28135031215ba09ac06f004a029c09f86e907d238ac1e6945100c20a249bf86f91bce4dd40c4839d048e0aac15682a5104a04d40a588551052) (q (ReplayFast.packedGroup 6 0x4db4417883310da1f3c299838b1fee2dca31ac57900fe34221eed2ff07b918ae39887b726960b0a2a1c54313b90f762a489470d0a11b41ee8f9e8c1f19fca074543941a054469480bb1d0a276a281c18d10d5109e02b9364858f2a0c0a18a2c827b001416382f71bb501fe21385f1001a01fc047801b0056008c4678927115e29344ab923511da053409e860f06b2150c39182470a06271a307c01b012200b4047952b04e6372c6d883f51b9d17be0c98acc85074cf44bf407f8e4e01fa0bfd3071de501fe213800d07b601fc2fa85e90bd60f340bf85e30bf505fe37985d30aa61c745038ab724c6499203fc427001a17a41ed85f1079a1bf4141955b286219548a493410eae528c4c8807f1b6a3a24077879d222e04541ad92bb29d61364282800d0bde155c2f685d50bf6259c26a84b502fe27440da81931aea2afc35b85ff20f63a1a0bfc5ef096a17ec78490010bfe0b2c9198e9b10e21c743e48a07156e05fc3f745ff94f64dc453645fb93c22c7a1edcac7142e0f6c5ac45f594462dbc1ed8ad68bdf2b3450c83db16c117b64978a2707b62dca2f5ca13169e0f6c56145e9a36a2b7213dc24f04f5179e38e8bd68b8f2b743218ad6884f109c06f801b005a171c2f8800d115e09cc91a815d125a1bec75d856f2121109e2138579879a065a1dcd11f229215e41dc80ee8bcb016c13945e38df6377a2e3c00d19ee105a2ddc28716f5168e01d94f28a8702446a6428386f60a0c1e145038baa2182234c2730472440a206c46909861032234c4c3001a150c2a483ef0322083c2d184db08d217148648c971932326c28a849d095255e48118bec88d3130c00681910a92083c23483ef0d02168c26d81bb293a173c0b6912f0a06503a2a1c5f11a59140e64b8c4f192a30dc081851303d214ec411878f0e36085a261c00d04ef09dc2f880ad0c9225c452c930d245a55c4a7789d882c302cc34093090b460584a3e4223844610ca13bc39f04ed088e10e82230d02168c7d992c704b640e216cd34f272a1c4c817871082c3088c10e83591cda0b6407784c30a86058223bc4771c4d133609293e484ef09dc1078503099a089c43b85678c5e4562281c5a321921b4438984cd8b6a16dc2b2905884ef083c94f889504ee1ddc38c84cd098a29f2266c719253e22543bb820f26d22a04262c35920b100660d4859d234a15c400c43c587f60f143ea420f801a083a12dc6810306569a107c39f001a083c2f8825b0e3616ea12dc25b041e442438d8719072e2d3212dcb01041f003410780ad0c92096c26282ef0d02107c26d859f0a921c2c0a8826d184e0d6460f810506a2533c2a044c584b6083c05686450c92008c32080e7056e4c3459c8a5f1766218c5cf42b78d3e248a107c00d056e096c45593ab098a083c15b88ab0acd1316240871319ae16dc2da84cc856f096c262859f1d420bbc38c8359056d1316107825b0b3e13142ea8659253e159c44a85b110de18bc03089b3095a351432f44c58bc6171c262871917460e5c53144c589921c644c7856d098a0e5c593826d1ab113165278a3d14a617d426240e78b3e432436886d70d02100c20093950e261c441018fb70ce2152c11480e70a06351c21a45e38b8e083e107871915020e5c51545c784b624bc5ab85678e32103e94f8ac1159622542aa882b04da159a15bc15104da30846148c1f05420adc1568c1b17ba306401f91fe84b717c4006825a87330dcc8c4425b873202b412d897117050e661cc825b081e171c0ae82471cce0d9438c8de51715103e4b8839904b6103c2e3c3d31ccd103e0ae82471cce0d943948719170d09ee13d8e6487330e6412dc40f0e02096a2ddc0ad12e22a7212dc40f04b616ec3228649015a0574123897116224d5c3e68831265e55c22ddc40f0b5f02b44b8930c881f0e7c12d840f04ed15b61b3920c881f05741238719081e15b42d7839715f516be1b293571bca1f2c42d85ff08ba25c45d1456d973e2c445aa90ca881f1c6439491c506ca217442f8afb10621f3c22e840e84ef1c642b6425b84b602b44b8827684b7096c2d7825b02ba091c2dd83650de2227c1c345bb8e3228e22d7c3d307be274a2cac8312649096e38c8a3482bb05740e2825b220d0bae175895c898345240c1924884b7096c0ae8426882b11742b5420f8eee083a12dc25b02ba1c6438d82d5131e257a12dc00d02ba277c12d815d081b25c40c8425b82ba34ec0ae81c51a5a0574206871b04b51036006815d0ba61c6c16d91090e322ad493c94f711c210521c7c2d51f1d05761c78cf709820f341c794db038a1bec75d91491dae16c492485a50af210340ae83df11821c9a0aec68d02ba24540c1440d881a0f7c75d86fb0ade2222206c6fb1d7615bc16a840c8af308a43b2440d8e3209b456a8abb12d22b0214ec29d08190ee637d8ebb0ade49241f586a7050e0ee4841456f87d60a2c451943f20e513061c783eb29b6054437d8ebb229233dc76b85b105ba447c2e28765086e02ec1ab88d50e32239c077438f801a0e3c0e284c108de19244f844c1838a15bc26087190b5d15be1c781c5015a15e44b8856e8af31924056930d13d62b145608aa1146a35f42d287168adf19245c08277245a476c4d5456d931e2b044d68aba871f00341cf838e88df46e41ec856c871f00340e2929f112a1f1c415846f13ae) (ReplayFast.packedGroup 6 0x7b40888cf502263ba428a80f101b61a4c2fd8ee308fe2084426853b0b5a136c3aac57b249511fe06b9035209611fc88c87551c411e7674b808502263ba406b80110e721e72268c08500d2044c77480f1064e346440e80d11dc1000e3a78ee51dd6000c773810719ea044c7748eeb0f6e134477147b78a2a010489844d19dce022c0848e9702163b7403481131dd2134476a83210aa2180e35f849d1dd9134602c8ee702123a5c0858edd020e044c77484d10c3e0c24301863e8c3f33d475a8eb289a3022c03481131dd214543db400382123a5c0f6810b1dba01a40898ee90a2a03c463880030a7639d468c84db1dda3bbc30f8ed51afe1f9481a84d08c3f388c96e861f24551f9621e849d1dc513460898ee902163b7468c8eef0a2a03c429d84db227e042474b81ed020e33d406d80d718e211ec39e85730c22388496e8ed51a2e213c2d6857b28d2134437280330df605ba001c1091d2e041c67a806902263ba428a80f1103a1f940018e170fb22006a3a8e728fcb042c3bbc84b1db91d3e0898ee91dd6145440d88011dce112c3a78d69020e042c67a8edd064e0c843f28eef1daa2084711904b09ea20da3a7ceeb1036200477381131dd214543bb87490e9e412c41387e51dba04540888e9719ea4464428817d1bad1dde775881b10023b9c22580d30eee33d4088810f1dba3a5c19383211dde3b54711867109b63eb473f8cfb0b363acc6eb95470472477a3bbc8011dce032c0898ee90a2a03c44308edd022a3a5c3bb8dd702fa070c431d04d223121863f2882110bb412c66e477782263ba428a80f110a21d0c413877690a301cc06b8851223120060898ee90a2a035c4008821103e412c3a3884b1dba042c08a81111ad23a5c67a84df19f644646eb885181ca1f62425c3251dc120de13f8ee29003044c77480f10a76137c26e8d691dc6042c4008edc9037044c7748eeb0a2a02046b481070216042467a8edd103639d43f28eed1dce12342f68ee2903733d40318e9702263ba428a80f1103a000c70b87d9130639ca001c063104220748258011000601da3f2c1131dd2346473a8eef1dda1884a80408182263ba4775851501e202140408e2100ca07dc42987e48103044c7748eeb0a2a03c406d80d901a6020474b810f22ae33d476e803b00f245343a184e3104e3b8c400ce75091a3bb23f7ccf50076044c77485152b01020604281131dd23bac28a87ef010200423f7c1131dd203c43f2c81d0eef14ec271876589163b8a040c063010233d2157ce7f055e3aca089c10d022635a467a87770eca44623eac1bb037e39cc09392b88ecb123c0898cf500c6045c74b810d1ad2046476e87650b860f6a3b2c739010a1d923bbc11319ea045c74b80d70eed1ede3b28738888f1f640be84471bad1e9e82591688f3b33d474b877da2321dde3ec875582fa1d523b2c1011dc11d560728dd68ea307b40f381e91dd639cc76d8e208e9b33ec6eb47379d2e33d43ec817d200a375a391cc290e151c5e1b3824f130a37941a183cd0861183e38e8bba881706445b98b1708162cf20a4d49f0f8a3f443ed91790292461a2f3c555028649121c0c60f0bce2dba16bc60f00fe00341c041ab835603bc0d982d70809183e38b8b13001a2b5c5d08a23282a2ed22c3c6e70c1d04fe162813f0b0d1c5e4de87268e0303ec80446f193ae103469446ed9476050c57e46cd8da21c4a363c58d109515fe21f84e10afe509c04f41e3a3821bfc0f145c78b8e2b4a09ec13d10011b1616a84c307dd0cb6044832c8d2b21a432744bb8d2a12ea355c6b10a791a9658c827716191a86add8726853b0fac8d4917f07d60034238807f0e4e023c0168091003600ac04980dd004656ec1398169263e52244a8815d08620a744ab4673858e29b2238c379273e1c9a07ec11f01f902be2388673015d1a763e3882b0d391a7ea0f84c88d3b0e24366936c8d370b2c50790608d33343403b467d89ba243421f919e8cef01a40458519206d19d619192a28cdf130c0c8466d80fe2f0a31fc239001a09ca23bc4770991084e8d786e104250f5e1e6835907ad18d634292468bff093c0068aa28b7f277416589f88627550418985be8bf7138c7ce83f28beb03dc6bf45ed8a22137445045eb820a3fcc84b82ef09b64c822f4c7610ffa15cc28f88d12055178e020807720f203ec74c44ef89de4e4a2e8c8b10366100a1e3cdc719de05cc70943b38766053480183c687c71bec1f18eba862b0c5469445bbaaf627722bcc5372171108e0188421803a09ca1edcee50a3e3baa176c90b127d065e44d89c681c3008c04680911e36365c17a8ed080ff003403f88af032d01fe03f819701c2037c06e80d32222228a03fc19700fe56ec07080df19f901fe006807f032e230448a83df1361065e0068196857f0b149d94197857e0f340cb86e704ca056434388b5114a530c32b81c50842115c12f86090b76174436c82ed084611341ed85ed0bd61a3c2a9940f0bd617b42268d290ad620bc4368578832f0f3403f819713cd15e632f871d1ace0622226d11b0bd1108e22685f485db220421182ec882f178c5e842bf857e15e420b45e395a20f7c50e42bf8c6a15e437383cd0bc61bf414582bf0bba09ac12e8adb286200da2f1c5790bd256bc2bc863507b617ac2a985f50bfe17a41e685e30bf61c741b38a070282)))) (q (q (ReplayFast.packedGroup 6 0x3b8a120c1131dd201d477581291d2e145407880430386134477181332856027a099c08102263ba406d84db09be492c773412980ea3bac00180db01ae03647b881151ad23b740948dd702661dd416982ef05e6162476a8e7303e6090417281c1024243ea169c1330e92035c06c80db1ee235a40878cf5007602040898ee901e2451475f80a11dc63b9c26d924a826704a46eb80d701b2036c7b88d69021e33d4001904b223205cc710812f133504a604080751dd613b473981f301ae036406d8f711ad202140878cf50076045476e81131dd201d4775851510962512040c57b010204cc73982d31ad206fc0e08e971bae043c08a812900b60ae2094c0030af602040998e7305a635a40e08dd7025222fa169c07500061b8c2bd81330b22166c38485971ce602040dd80d302123a5c0de8dd702520154aae815507260dcc8068375099e0baa099c0810376044c77480751dd6145400180d7026606c477083ff06f207e476a82d31ad2041c085810919ea3b7474b8d17084a1e3c39b8ce485a7000c04081bb0266035c0d883ff1daa0224770832b00ea3bac0fc82d319ea043c74b81c30e9a375a169c1131dd201d4775851500764fd2040c4471d2e043c0c08d6900ea3bac22880cb01021fbc77282d31dcd11460898ee900ea3bac28a81811ad2111c74b810f022a3b74770832508a1111e2238ee089a3138ca158d90888f01d477581ed02263ba4104800301e2035c2238215175e109476e811108ff1f640978168888f01d477581ed02263ba428a8789055f21242d6418182263ba403a8eeb0a2a03c4083810b021233d476e8e9700c606047708425064a2ebc3c48e17100106060848e97020e03c471087d90ec61e3482584d080eb044c77485c51d2e1d4423f8ee3030233d42fa85e300821cec3a382af1b2201d2157c47f1dc6044c2e281810bea33d42f1873f0f1e3a5c3a880f1055e35a40858edd0e1a0862157c47f1dc6044c2e281810bea33d42f187390fe6111c74b80031dd2035c0df82af1ce63b9c09981b30af6355a0c0c4470b8a3a5c00180d7020e35a435581bf038639cc6eb81810e9b0144498444788fe3b8c2e28e9702263ba42238e730e9a04440838edd1ad248a402384e31fd23b8421b8425064a256480c85130e9f125c772474d837611fc77185c51d2e1d440898ee919ea17d40208d6d00eb01d46b4810b1dba1c362128ee0888f06ec23f8ee30006171474b87510dc21b7437181131dd203c406c8c710e1a33d42fa80630bc635b48258d690216111c05480ab1dba3bc49128ed51dce14446bf470d83761aae23f8ee30b8a3a5c3a881131dd203c408881071dba35a46c8874b0f1e3b84212821688ff11fc301c49f19e90abe0e182ae8bf71d6c739447f8b8a3a5c2fd8e2103d201cc2fa80630006044c77480f109163b94289847f02163b74840904b1afe3b5412086030116021c7738e730266003a301cee100e6171474b848b1dca11fc0858edd02263ba428985f500c6040439c84d08bf7000c09790728beb171400186e10dba035c63880e30fb1162600186e10dba1b8c06c8c7105de0bcc7788ed489a3420467a445199ea00ec04280f121250abe3ea8dd682371484739400382263ba408d8ee500d2144c2288d690006134477184e31dc2043c74b81111dba02140898ee901e20c940f58101212e1d1435f82af1dd9134624f800388a235a408d8ee519ea000c0898ee90a2603c466e927f0e85000e00184511ad2044c77484e31dc6034c06d80d902363b9423f8e971efe403a23fcd6919ea044c774851301e2082423f835d0f1a20842688ee30a76258426d84df0ad339cca8f8ee689a3144c271853a88a3000c083810919ea3a5c1ae908102123a5c0858edd0e821f0422888911dc11146001811b020e04241ae84471dc6042c76e81130c063ba2223c1091d2e042c76e810719ea044c7748ee50a2601a407880db01b201048af80770c221ce43a1904b0fe6209c22386b91dde1ab4770865903d63f146898ed50ce23b9a223c1131dd2144c078853e86bb3a5c2238cf48237125408d8d69020e042c160411b98e2036c00184951dda122c77181131dd203c4271811b1dba04540888cf508a212ec777835d0e1a4fa225dc5170d550d7677181131dd2138c04a800301e231c48a0835d09433b9c288853a88a33a5c410881f20961d1c428874c86bb16242b484508237000c08980950686125c2e2811a80073bac3a78ee5000635a42508e97021e0b4c3f78ee685a7043c67a803b06ba044c7748515229a045476e810f19ea021403481131dd2145407880db01ae136c27184d11dc63b54222832109a61964169903d0f5a1d4c92081f31c4239cc096816885a70bcc190806905a6474c1168eb3206621742fa81f303ee39cc0968e208943021403481131dd2145407881ed097615440089037103a11fc29d8cf509c604447718edd0d7e128477644bb897633d4088877689a3136c2718e23088a3b8a25dc1ed02263ba428a80f101b611fc410884d0a76136c26f84e31dce3b8ca8e924a88ff01cc10480d70ef90d7603481131dd214540788eef09a23b7408a81111d2e33d42fd8ee70882137c29d835d1042207c23f880b097517ee77784d11dba044467a81151d2e01a40898ee901ae1e742fd889910421df6825877c8bf7134476e81151d2e) (ReplayFast.packedGroup 6 0xf40158121010e3b9421e80ff0a2601e4849914d11761d0c18f84dd22da209c7b88ee70a7e14c43498eee809300540018e9703a6375c0e78e730242075c0dd802b1dca144c638804f00920174710849f09523b8c77685c51dd61c2c2b98d110b5640d42be88211dce39d427c91cb1db9012600a804f00063a5c0e98dd7039e39cc09081d7037600ac772806918e210c438582a706b20d5c8e58ee11d663f2428090c900920ba4771861b1da901760018e9703fa00540e78e7303ae00ac772851300d20004638849f095217147718eed02da3bac385843d05aa07cc08381290622448a015c497002a000c74b802b1bae12e47f68689091614e4638805d09ee1c2a02ecfed1d3e12e2015ccf509163b8c07f80031d2e05cc710899b28ea00cc73984951dda00ac897950126ba3bac7738eef0afa13746ab9407097500ae0018e9719ea05cc71081fd02da266c000848502c9005600a8ee309160054771849d1ad2000c74b807503f639cc0ff8eeb1dca08c40158e210ae6075477380151dc633d40b98dd700ba048c77080a301ba04cc075806501f2021477680c7025606ec10e8ff102c64bb476a412b9dc239cc0a8814f0d223b04971812b20261efc32c8bff1da908c600a81e9893e3b8a0eac4df1a29031e77786130d62157a03ac0151dc6028c0158e2100ca35a407c80031d2e0004638849f19ea05cc6eb805d1dc201d411584eb037607542e28e730e163bac0918515018e3fc47738ed5088a19ac19a83071f6a0ba203ac0151dc600ac710849f19ea05cc6eb91a9010100ae00a8ee3093e33d40f480031d2e35a405181fd02d200ac099816d002a3b8c000849d1dda0b5403a8ee7037e184c31c838080eb137c03a41e9802a1d920dfc3390a6242f20cec0f911de027a051c015201e3b8a03ac03b229900566b484e3008e115c29c8015014601d40ce80931dce141421f8463001a00ac00d890f02a605046eb419d99ea138c02380031d2e04cc8a64075802a33d46b487fb00e9028e00a8cf51dba35a442e84e30e92203441088791cfe229c17782f31d663bbc76a823912920cf41738ee70cb23c0a00acd6909c6011c051801b003a014c75984a91dda17dc0ce8edd1cfe1e543a48015297506763a784e3008e000c74b8475087a39ac23286130fea405c3fe8eeb1a2215cc0c0c99b1c41028e25480031d2e3bb401180a3026635a41538eb309c606043fc92d1087a1d3a0c0c4e301f2208435d853c8267145c28a8eef202e3baa051ceed001a35a4271845701f23b7435f80a31ce604cc29e881f0e8e36440dd919104da375a099c5390a2e144c28885151dde3b947738eeb08961b1c6db859f0cce1432051c6bf09c603e42a0881f0e8e36440dd81c100a305446eb4003800633d40518e2102e2375c24b849f00a212947728ee31dd2144c00681030dfe39cc0998d69037e1342099c0a31c4205c46eb800319ea014424f8ee3094a3ba424b8ee5087a003437f8e730246021c254851303d2019400b8129000633d424f8ee3094a3ba424b8ee5087a040c2548eed0a260a9c75992d10ff2208429d40179dda000426d80b905de04cc1539203002e3acc76a845d08be08c439541339dda3b7415d86bf0bd60c248374017854e480c7598ed5009a17dc11880168253021c7768edd0d7e212c2f5411b89c61de2051d475000633d405180d282273b9403485130002081466a82d5020e23d47708ff11da9041e7728eef0c264744358925c81a7034c00e84971dca01a42528ee90a26040c2548eed006600ac018849f1dc639cc6eb8121037a079c2688d691dc2021c9648ff11dba3b5419a83052b66203c17240d3a0e63aec0b540a3800633d4022c125001a540a001c00300e608240be8dd7008a1f62040c00d02a10116092881102d5000e039820906ba3bac0be8dd70fb2049407d8c710dc61b7437080031ad200ec05183a106f20dec1b88ee128f63b8c0698ee507b60204400803b1dd607b407d81bf0afe0114773408181d2038a022c093031a3b8401d8eeb00c602040838ed506560112083c08505ca1efc1778eef013a0ccc3cc40d3824a31c40b4947501ba39cc0df857f1dce112ca80896f1f9a3acc3df82d11da9028e039820902fa375ca7c87d8810339cc7708eeb01023b8c02e815307260dcc8068eb308761114168847b1dce3b543ff857d1a36202c32c84bc810310f423d880700eb1d0c66e400380e608241ae817d1bae1f6407d806308fe53e41008e73010e3b840748055011a3bac0f6812507420de41bd83712006053421d81bb077e000c76a832b07ea0114595857d1dce112c77283db0e5901161fa808720ea0672001c2e5060a0c2415c400181a6035c00186dd02523a5c0008d69020e33d402281bb00ea05f439b8dd706e201541d94075800235a40838cf502163b7403a8eeb02523a5c0f681131dd203c40518ed501020bbc1a08ee08147018c0f685151afe412c8404081800235a40838cf500c6042c76e80751dd604a474b81ed02263ba428a80030dc21b7437180f101b231c47788e731dc2021c2129006808b00040c08d68800301d477581291d2e044c774851501e20214099853b103e207441187470f1e02045d7809f0002011401d80111d6633d41538edd068a028a040c2411bae04a474b808101ae06ec0df811a8267044c77484e30266)) (q (ReplayFast.packedGroup 6 0x196074800102663ea477092511da901760fe816d033242f202cc003001e3b8c00b8cf520f21d0c41387390ffa412c07f806300ca35a41f9805d1c42266c02c81fd003a39cc04380750a26024c0009037063e03bc2988eef065a1a4c1938ed50ef63b7426d920280bb013c001800f1dc6005c67a90790e721d84815811a809f028c6eb811d023e060200bc0651ad2003c771804f092e12a47728eed00d210f4289801700ba0b9423e861300f63b843b080c11dba1afc19294d105de48fc73981f1025103060498003000206fc80b8e2120563baa03dc43d0146375c02587f5103a4b442328eb30c860a9c3bd81051db9005e00080651ad2013c24b8ee50a26003c771843d00d212a477680a31bae136c05b89d5037639cc0438121002e03040f981ef1dd6044c71040658146003c6eb80651ce6070402184a5047101960078ee30146375c00180591c42047c2e28eeb00ca123c77283db0289019602c8e210b8a3bac0fb80a31bae047c0328085001e3b8c025800300023ba407c81570a2a3b942968e8b092e0c7c7f7807a82af144c0a2d02b0ae61da4403910e801f028c6eb8003001e35a42458ee509323ba402180f90386070474b8e73093e33d434c873900b238842f4811b8b8a3baa02cc12d1335003e22284f500b211cc24e8059000213d405b921104be003c0a2924d0b3a046a0a2c49d09323ba424f848b1dca33d407f80c710f6144c7768059000213d405b852f0a62069c777861327061ac432c86968237000427a9211088a134c638944a81bb028c6eb81fd040217ec74b40438146375c169811b19ea010c77480f901460254001848b1dca1a6439c876101ba3a5c2e28eeb20560aea06ecee901ba010a08dc49f00873ba47718d910e921d7c0018d6d19ea028c6eb80430236158c17281450e9e36443a487f9206a1d14271808500d20b4421e8d1107e6119438f86f30496190c1b4815685cb028c6eb82d3823e04844008e20823736443a4875f01f2010c08d8013028d0b4628984e303390aee1188e20850335cc1404241ab063b8211cc0a31bae39cc0e08cf500063b8c6b685cd1dd108c61f1907083d313cc0f48d690e921d2c3a3808501ea40943c782391ce6124c118423980062582118c5c31dca01a40518dd70006000477583db03da075c3a9946d063e38841009026843b00ac10e8ee50a4a028c6eb8003000203ec11887390e7e1e3c11c81bb038635a405b94c725c200842c684d31dd617a471091532b2a473211cc0030b8608540f68eea8463028c6cd8dd6843b028c6eb8003094a33d401e80fb21be129467a80fb0146375c73981e7037a000c10a41e98146375c26d84f319f635a20ebc57328ea38820eac0a31bae000c10281ff0406388474b8e73037a1d8a0ccc7670581053e83c908d0bd9048e045851109ba3e6a051c081000606ec0a78d6900aa074c0e88e971ce6021c0f381991dc607547748103042a1e34825907919ea125c0228ee509523884034843d0a26048c05141d583323b8c0a78d6903a63a5c0e88e7303ce06ec00184a519ea010407d92aa8333053c6b481d31d2e074473981e700aa06ec0cc84890c06000c63880fb042a1e343c7904b03aa3acc1f28edd11ae4ada0ead0db09f631c4187830906263b7476a83db1a2d0666301814f1ad2074c74b81d11ce6079c00181bb1dd2040c10a878d20960004638907d1d6642dca07416589b613d4250414f8376053c771816519ea066474b81d51dd2037607980032232037439f8eeb0f1e3c920eac14f09323b8a0ccc165029e3b8c0dd81cd1ce606648b18e208333173467a80f300c6021477481d51dda075c0cc8513091a3b920ebccf500061ce488c419983de000c3b0877110a640540cc84111dc107560f7803b01e6000c095911909b6137c39c87431dce1dc441395230af6492c6b9850f1dde1ac429f416583d2053e0a780f901e600ac774414f83760594710814f094a125c7748ee50a2613420a7c1bb000633d46b68ee90b9a3a5c0a7876282cb06ec001812520e63bac0228cf51ada3ba42e68e9703da218a0a7c78d20964462095d11901e6449a03dccf5000601ea083c53701dd037608180030076446439d873f0e8e1e3c04f91eb12c2136c2b440cb8206000c86c8820818f33d400190d88147040c001876309a21e446b48827002e14ea02ec43d0ffe40d43fb882125a23acc1538edd020a1afc3bd4051809255f450f40498c8a0fb2015c4a519e90056638870a8007005477480030b9a3a5a00ac0150006172c74b4015809200540018e9718e201440518cf500ba000402480031d2e0144115802b0182032c20f8c71002a028c177870b215e0c4476e90850c3d0146024801500063a5c0fe83c1018e456c39888b5001a1bc402840c780063a5c0fe8e210092005467a81731bae12e47f68d9f02a100ae024801500063a5c6388221014633d4015805d9fda4d946eb801d02e605a4710402b98e2005402480a319ea03fc20f802b1dca144c03490af0e163acc186831100b9028e8ad8ea10e6101d60f88ee080bb3b747fa8ed4809300540018e97009233d407f81cf1ce6075c0158ee50a2601a40008c710b8a3bac38581f300ba3b8c02c90b70a02472c05c861f1dba0c348258d7f1da9017600a80031d2e073c73981d31bae012467a85c51dd607cc0b98e2103fa) (q (ReplayFast.packedGroup 6 0x176434785330c3a0fe2063c07f07ad02e603f84c313e101ee03f80b9018227d405c807b018e03044ed40c7801a031c06080b9141a017403d83cd01a60376240859f1d423b5c4d389f905ba34a40a88a1903263052069c0b90182034c50f80c7141a27b41b285bb018202e402e8a2913da01ec1e68d2907161f2c42d87b312fe0b5c4ee908b056e27e451382fb0d7a09ea069c0c10172031c8d68a0c818f031c1e6917f00b9031e06080b913ba01ec1e684db0c56031a065c75701dd031e03d809b01820034061cd2922ed02e600680c301820f4456380b900f6028c2f98ac28187030405c805d00fe24f41e688a88183003403f839e8173003403f839f001a02e403d80a300ba01fc16b813515462c0c57e88ad105220cc3c380c306c60d9c0608ae28187154c41c872f048e17642e98b1725ce2c3a060c3cd0866140c20140b980fe0f6409a83d100f6028c02e800d158e056c5618d2902a2154c4568d7d105220cc2d288350ede15dc23a80b9001a0b5c03d807f079a2b740618db901822af404d90e501760012061c00d00fe0f346c4899920e200ac6d640c1958e154c2a483dd09562b4c22b817e817300341ec83d1014601fc1e68073030a08246c48db90e62001404d8abd0b3e4bd2051c0a307a20f640068a36814701fc51d83df001a28ba03dc05d00eb0f348d440658e1e0f1436d84a680bb003433640599602016402e867f00ea2b2c3738ac100ca20b4a078a35118a27aa032c065154e016402e86a115420dac03a8acb158201bc0c98587146901be42087df0295017602e892f00ca2a9c03a8acb00b22b040378a35032601ec42093b7235a2aea03dc0ad112e4a7a037cb01015a24bc0328aa700ea0164373940f252e1a1c0e28ec514d651cc30082cb1e3e4f649ea887680cb01bc02c80650d3e24ba037c05900ca24bc33f86e7281e017451a8a6b00ca24bc03a8059123e01ec146806f048e115c1ce882f0f662c040738abb1ac20f8203dc075081d019632c80ad00ea016437391ab1d8a2b0403a8acb0aaa4eb4420889700c901d645580590b320b24535807b125e2a9c16580a3146a2a9c03d892f00ea01640e2824715762b04535809b05fe1ec44c785b11ace18bc5508ac515aa0dac2a98dc08147028c2ce807500b207143738b01281e089c8c782270b3a4aec0f189a481471674164805880f7016433f80778dce44f203ac59b1b8a01665688069158a2b0403a889510564c9455d840d160241042cf8ebb1ace169456589eb04da089c02c40758dde16bc381406980fe09dc42b4065a53e017603f846e80b320ac41f904111860e9a027c055024e07440a64043806a0084139402b959e171a00bd1cd19aa4f842c84015a1ee3372007d53f1e75000e06c83392b39000600a8cf50002003c7738003091e122c774814f1dc5005624b800180023a5c1188ee500023a5c71080150ae6046a00ace21001e3b9c77294c90146375c00188031f4e0902000c02b1dd2003c7738003002e3b9400080151dc5005e00b80011dc5005e0078ee70882005c0158ee90206146c00184dd029e14ec67a882100b240d47f040018056010c6b480171dd2040c0f680030002127c063878d1042013c10a402b802e07b40078ee70146375c00184991dc6012c01584a5091e33d477280fb00ee412c33b402b80ba00aa02cc0170146075c2b9805880bb030c0518dd709323b8c025800f1dce005c28d800300ee1ce42478ee522be17a471084a3109601747768edd00460934309405d801e3b9c10094d701b9013e0dd816522e5012644881010f71005e00b8eea8087028c6eb81c30085005e0518dd7009e3b8c025800f1dce005c77284410a32000c2e18ee9020613740a7853b19ea208425490350ff23bb41f9804908c9013e0078ee7002e3b94220851900d2028c6eb80030002126424f849d1dd233d47768103007a01dc06387390f1a1ff423e86131dc207ac7e28ed503aa23d200bc00f1dce000c2458ee3091e3ba400ac497029e33d2007c0a31bae005c74b80151ad2070c021848f002a35a400b8e970146375c0e18043001e3b8c0258003043a136c0f4812b19e9005602784f909ee0052027c0171d2e003c77180a31bae000c000804f1dd2040c03280eb0a1e14bc775805d03da08540dd81bd22b602dc7398cf5003a41e40d987390af60aba032c065002e3a5c0518dd700ea3b947cc92250af6125c739875b19e901d60328017014631c403a8cf522b64c842de81dd289616349ec40758006013c774800f1dc641e439f878f0a2601a403280171d2e040c04980a31bae00040ea80ef063e01d4739858d0d8e1354019802108a6060c459918d017101d604381e7037a1c02032c0171d2e013c774810300063bac0f6805d042a08640dd915b19ea032c71f405d801e3b8c001878d209641e467a874f0f12000c0078ee30f1a412c83c8cf5206a3bac00b8e97014634440eb85e900b3034c710404f802e3a5c247821c802f17340078ee30126000c0008ee9002e33d403180ff20f21ce43b8804f00b23b94296844b2a02125402e8e2100ca03bc19d8e8b03ca3bac73992131dc2145470b8333065610447778671033e15ec26c40658002000c0498ee9002e0164772852d2a021254776805d1c4218440078ee319ea41e43a088690f82412c07f8063063e019476e86bf1b65) (ReplayFast.packedGroup 6 0x21c042808907e2256c1fe892506d61ba449d913d07ce44cca6e81b7086240fc1818d48848308fc4758087011602143c28845232645e449289a10dd244f211fc239010e022c00789a11326155c11f895512da256a11fc23f08e224ea11fc00f1342264c2ab905923520f341a18087010a02241b28359120a09d412782fd135e1ebc2c391ad1fa227147c28978847300344924101801a071a051c0a307a20f6408040a3814608e41ef807b0caa0e02051c07b0cae01741e6823f2352028a11fc07f04720f7c57e823907be01fc587805d00f619041e68b03115a20bc42d91c522fe04aa11cc07b0cae06140804231883a0f1a115c5ef155108761c381a2843325d438c897a8133026438841ff98421c2a083c1ff020d08569f081570dc9084e162840083f30144006802b028207e2103d22d0c920e3a0fdc2070c9207ec9164207840e0e3c0ad8bac840f1914323838f03f7056c52c41f993562e64aba405180a2288450d8649070107ce7088ced02e6370a0f7c64d0e8101de03b81cf1e7907ae732800d049e067a0f4c00d07dd07964fc871913ed078e2d082c883630d944a0407783f601da086d03b04a1002e086800a82af04bc0ab41a380b22b7209ec07f13c9045e4098d5a821f050c2aa92232139042602382d081f300fc7f18674818f099445a81c481330de49c7914f1499025e25a81931f7e336483081eb0f961f143e6886d1fa21f6c3c28f850b0a461c0e486c90ab2156c16682cf0132025c32f85232015012e12785d506ce0b2c82b8fdf28261f2c3e2804b0f6621b43ed84e705f61984332910b01ee070427083330a3a07c480d40818e320162032c0c700b9003e8c28d6700ca0174006810f0102003c95d88d30b6216641f780f9067e53c4147801f006204247448499094a123c215801702ea06c40a681a303b903e600792bb0946003403283ef00ba0004087800f257603e404085b10b32045c0748499091e1ab400b8cc3027906c66fb8df5199637b46f78dbf00a2282a09ec207034605346fb8da71bea37bc4b98dea822f043c00792bb11a60934006806507de003c90092ba821f16c438a4109801e128c95d40a5814a295207cc5b10b32149429589c28103003c95d85b10b32357436d86d10b1e003429284f1258e020498c84d2810316c43338714801f003c3eb8081001d03c607c84d0801f359c00740b585aa00ac05a83810282014205ac2d52ae901c638d9442801f003c07885cd0b62019438a87130db653ec0fd88d3030606441c085990b1e4b74a80813d0b62166438a87130db6163c29880b5063e0194a7d81fb11a6060c0c883a5239a12b4346800d0af608ac03b805d07de06ec0d48d79000204246c58f4f1e8e3ce403886170a26102c58784d11ce1042600080671af204247228d391c7a145404281f920c5042600080671af207dc0848d711e8a542479b8d851e461454268948f161e4b24738410983ee147c2b98993281903c62d887130db653ec8e687150b32163c96e9501001a003c09e806501e2089408b810f021201741f7814d000a37cc6ee8de31996369c6fa8def010a145419081f70ae6341a0a6cd29041e275a09ec1150b62166438987150db60ce42c785310169003e2d88599001e430c2c7400f8b62003c38a4077839e2c72007c531001e1ab43338076816b16c47458720801f14c406c8d5d0db653ec03286a72a021b6419f80e90d1a12b48d684d3271a00cc00781a90455003e0c6806503220e0400686e729a649cc02e83ef077a06441238601029a003c2ec865f1c6e21c43e4871d156e415c58f406591a616c42cc88ab1d7606c403281e3044e088411489b301de1c4c38a86a706720cf400686db29f6451ca698031003a00cc05a84d303ca04f423685f8827b09cc21883cd0de24b1c09e81e9030e27720f4c4c30e322a320f2c5cd03c716c438a8435257616c44698599049a18bc38980610db61b442c786670e15075e59789f902b62b8a075c03b0082364a032c1b10b6222ac2cc80ed01b603ac0eb92bb0a4a151429580651365075e07585b111561664113935f136506c62d885992186163c9af85990b62075c0f281b10d9a512a0ebc1e30b62234c43b81a303ad07962cc89a71d4106c62cc85b11156078c861858f09a600cc0d894d30ace16ca0f1c5b10b3253ec2c985070daa15747c585312896134a0ebd059047a0d520eacf9315b906fe0c18d76830f29b4543818714e104ae0958a70830f0d941e8815b07121f3439a9183030d06f60c68212834f0e341c5807f06ca27d20cfc9eb0e3227b20ccc4710985061605c805c830341c421a417f8512026cac2416582ca146c2918f6882cb3d9c28e8f6c82af0ed40b5414f847e289a0a6c191125e102c8228b3c82973ab42128f5a82930de4170414584ce2cf209aca0d298a276a099c193029104ae2ff8b0e82531b5c2034101879a01748bf8100822723dc456410180f6044c08040cb84520884a5180ca82030034320805d079a19541c08add020210ca089c11300ba0f34219411f8b6e1592089c00d02262b7403f800d00ba249c1108229030641c408f807f15462b1c0ad8d2902a2369435b8dae823f0884a2685648237060ca264113844e0172080c07f1b722a8c02e83cd125e034c55484311dae55949cc82270dba100445584492739034e165836b0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x21b472f800d0d6a1c7455b8b7300ca22f43658381118e291c02e91d680d74eac0d540659cde197c907838080970584006806b00960214007814f00ca277409a8d2902a2150c06180d901b602f408584d5003e37a46e882e705e23782032c083001e28640258a0d010a276c0b08a27269a281c006819f1196284c69480a7143e019404b81e5035e1f2404a40a7801e28645098555010a0034694804b141a276c0b08a27269a281c0cf85d5082a36ec41986410f9e01ec04accf729ee27d2042c00f010a28a40258a0d00d60584513934d140e28640a78a13012a029c2a78380814f089c2d08e6f10e221d441688450735025650c8a1302c2012c9a68a07141a289c22b82710b4a4f3c4884085810a04e450f934d140e089c2d0804b141a05845138a1308ba029c04a81df031a003c50c94831fa64eda053c0850096003498c91ef143e2834509845d02724d3450382270376058405389fd27c6540c0a98d5f197a00e410d40a7941a058450c814f23b2520a042c161144e287c9a68a07044e16840258a0d290a077404a818d1426003c50c814f08ba46ec9db404b810601ac9a68a0702c2289c006819f1196021405389dd235a287c025800d033e4d34503816100d6021405389dd144e287c2dd84bf034e07943e587b321ba0bea053c3591f0502162cf806b269a281c0b08a27001a067c4ed81c1235a287c04282ef0d123a840a88359261233dc18b8c1f012a27d41628365014e0e241e680dc814f1f2c3e6886d0f0a4fec0e481cb064e079c69b408582c2289c8d68a1f038200340cf806b13ba16ec0d387cb10b607ac514854902a21aec6e9406ba69a281c053806b0272021406980b32909034e0068d2900d5021603580a7048e4d34503800d033e034c42f87cf010a079482b83cd22ba34a2042c06b001a34a406988551fa228340358139269a281c0b08a270b42089c0ee9277031a28649db8a1280d7091c006819f00d6034c42f87cf034d01ae9a68a07014e0584513806b143e091c006819f0b3e3a84514808502a2069c3e5885b0a92399435d8c26810b167c113808481a701ac50f8161144e091c06940a7814e28a2069ca0d25b6284a053c00d033e27740358161144e287c2ea824701a6069c3e5885b0f6607ac320807b014e05ec0f240a7814e1a6a0bdc06b143e05845138247001a067c4ee80d3034e1f2c42d81eb00a21f3c2ea934d140e43ac4fa836514261b3c50b40d3801a01ac4ee8a1f269a281c0b08a27033e232c6948083009712fc0f287170096190403d406b848e4d34503806b0272034c3e587c50f921ecc3ed81b703ca06bc4ee81c1096205ea0e0c00d1a5106de373800d03821a1c0db41c1801a067c1f88161144e4d3450389dd0b7e0becab582ff0686070482c89da81a705845138a29048e00340cf826513ba071c0f2905700fe01ec4fa86410ca6034c1c041c7801a067c03586e7048e4d3450381c70c0201ec9ab847113e9071e00681b7a81e34a2035c247001a067c03587c9034d01ae132806a835f1b9c343913d143221040b091ad029e284c2aa93ac80d7091c9a68a07001a27748d6806b0b42089c0bd809528f905ee9a68a07044e1ec41808343086901ae50689dd0f621e049a68a0713b604d403581cb0686460a0b0c1af036e058450f800d02f506be0db89db035e07940b08a1f0cfe1b9c006819f00ca44f45098133143106de0b08587143d06be0b08a1f0b0e058450f800d0d3e05ee0bd81350333254c061417b82c246b450f416192e205ec4fa83810be200340cf836502c228a40cc83cd035e16ec6948282835f4d348bf8a06833305ec4fa838102c2276c50b800d033e0d9450994f70aa6267a0bdca29269a281c006819f00fe556c238838103ca0d9c4a08cf713b905869a68a07119e1c9c0cc81e5269a281c2f888cf13ea05841118a0d12e20e0402886f51426174c006819f06ce11740db8ffc82c327d4006819f03324d345038a29119e06bc4ee8a1302c2283422e817b07023bcc2e9885526b206de2a98a1682f71a0ca5186f91bf605ec95785b8835f0f34006819f033207941b38a29128206ba0ccd34d140e17c4514800d033e233c23889f506ca04042dd8199079a45540d7c971070106669a691a9140d040623b80a985be2054a5580a9080a080c0c14089957a28dc04d8a6c810f0544042c0b328f9020e080871b036e04040d780851352130c0418726810b06dc043810101124a7c006891d02020b541468933048e099404288fe81130404006807f036e0dfc0db8932810b0404042808905fe431c9a44087835e22543ee81b7010e04044d48199129e256c045c00d0345021e006889510de1f1c3bf808b123a24cc0808087010a4d2412381c5252e23cc472408b80fe1a8448e89bf038e091c0458089070e1b2c33241c7820246b40e241b78e3204020d7c1010e322592080c10112d61c744e6415589e64702094c2df080904060808155139a04a44e2808910ea465c9d9868d27be26d20aac241131104a611c8385038e04a44828155047e23ac043808b010a44f44d0883d1311055604280890dd21c143738925131226bc12087b509cd04a611f88eb010a0224341898904821f8c0db895505be092c89e86e90252301c49281af02aa050c60e424b91d6021c0458085134245e4423878723260e6449241b7847e) (ReplayFast.packedGroup 6 0x3146cc805709460af2062c5230a3e3d2407a82f7018a3802066c5cd0a46123c28f8f491d5a0fac8e68e9305de05546b28e012a92366417b80c58cb63b4a005c0e30a46147c0708f49002e046407486590b4a051c08a8013018a033406782ef027610bc75684ef1eb6128c24c92b71ede330ca3a81570cd63a4c1fd84091e3a0fd40058b211b32026c3b982168277148c28f8f49023216940a38093018a143c0b185cd1f5204ec1528ead1e3a3b4c0aa803f21f205ba074c017091e005c07180e905de1694291851f028e00bc7a48d991e3a0bcc17a81b71e6503a62d2851f028e0bbc0a5803500660b9c07481688297143c2a484d2828f123c0b24115891e32b2071c0170a3e148c0bd80170b4a070400b851f05de038461d8e4101c638e415982a509de44fc24c92b70c163302071c2ef0355038624780168193196c1ca9104802f004c28d851f0a2a148c06280cf05de005c72e8e611cae5404064804102f1032630886311c4a0f2408a401785de147c28a85a5002e3aeca3a8e9129f241c46ff8d651d55005e064851b0a2a0314067848b002e3d2c79f844b2a0201049b08611000201e439c901104f240c41178f0f12923b2200bc48b0a36145406280cf0a1e0584308862d0c4e18c400b8caf1ec63bfc10a80410742423a00bc50f0a2a146c0b084830c62189c316861102ae51d42458495018a033c2d280e11f5a4c8c809857b0b36005c36a813101c6266c0cf80e90742184413e90110e72051c4a4814a833f3c0477c8e991cf20b543ad8dd90cb63adc2fb81ef028d038628785150a36058431886270c5a18440ab9475018a196433886a301c21b549f080e30742052c77c8ef51db239e402090cf21121faa0a5c3a102963a3474180410792485a0a5c0d7074253d41b0814b1e0e3c546b58f168297485c3cf90110fda1ce48678f2b22d23d52070d47502ae143c28a851b02c218c40669141193e311463f908718ed032628d851f0a2a148c28785a5196a3d4c7b98f6b02c2112c24a947502ae032474a90130c665394a7c90711c0a359475840138a36147c28a85230a1e169420f80e1002632d47308f531ee63dac0b0844b28ea055c24a80c9202618cca7281e881931b6c36f93e1076e18da009c0e1034e147c29180c9018a033c17785a50b9a123c24c8f491d5a05947b0804100f21ce439d90110fee1d740a58f330386380407a817d1b32002c01784f300ae003467581bb033e3b4c124824f002628220e1c2991dfa53e41d092a3036f0a9476941558a3e16940b28523003a04940aa8e0101ea36620d3c0e10a3e148c0bdc48f1cb5038628f85a501c205ec0d381b7091e38e20dbc1b70383123c3f441b785de123c0d5c1ab1c5e19c44a4802f1c360bdc69e41ab85de0bcc1788d3d00ae386a0d3c17b01c2146c28f81ab034e123c79141af891e3d0a0d3c5cd091e069c751405780ae055207ac17d01e906ae20f85a503d20eec38941a7884a3d5c21282ef034e363c0aa802f00ae19c476582f11e25069e17782f705e63b2c4a48f1282f7038428d851f0a2a033c28785a502f6069c0d78f45035651aa0d7d50102c23d2a0d3c0c5019e069c79a8f65195e18b431380e31eba07f42128eae834f069c7a281ab9e6232a4a3a837d1eb2109475590710546266a0d3c611083e01cc318862d0c42189c24581a7008201e439c8741202221a40d581af058106ae1d081ab04fa0d1c76f41afa1e608520d5c3a104fa3c0416a864e834f3cb465180e31eaa07f42128ea682f70bbc71d8e5d1cae540430886311c4a0454808873922d205e62458e52822b09e4818822f1c66252470f40e1883e146c28f8515018a033c1778d0501c2397472b844b09164d84a808e531c4a184402080790e72404413c9031045e38cc70f86711c6103861778d0500e6146c28f8515018a033c0708f451e96112ca80848b26c212543088f3f0002010403c8739202209e4818822d1e1e19c484d40e185de146c28f85150a1e1694070816302290586a808487195e00cc227816a828f01e487a80411d990456a3a820906720bbc682911101ca051c08581db02fa355450189da81c30a94159833905de341408a8eab01c2455a08acd0502c6055c19c911102da05a408a83bb0262315c8a093e8828f0394a3a816d02d2380c613837d054504ee0bc848f1df903d607a81c303da41346cd4013828e004c09d8466828f020c0a384590e3d053e69482d5029904d6a008a7e81bb15b410e40d38c6a071205ec715049a173a04acb9d177e2b4c7e38b0e810b03a40d0843503ba077c7e49205080901960068085257a20a47e891390b4a20bc40b84e50a72019443b8085257a20a47e891390b4a0252042c085178d025696992bd0aaa20a47e88095017a4eb475d8a3f1476263402540bda57a20cc3e788291fa215549698193275a3aec57180a791ba012a04aca37275a08aa042c065010a21b45e28e6f0702205c27286f9012a2ccc35a8fd70cc62efc1658a8b059216f438940959346032c37c8757086a1c4c2db9048810b20bc95e800d159a49ec0254065801a397c8f892bd0aaa20bc41488331062205c4368fd10f9e139489c85390b4a01940d18bd9089a021432f868d0e1e2eec37d94191631021600681a30d9617641c48381118e0cc2032d1f1257a20a47e891390b4a20bc40b84e50a72)) (q (ReplayFast.packedGroup 6 0x1be41c085d31726237c3e286d12822029c5284107806a49e2071d4050095037e019843481bb505402540b7905202da063d37317262c0c9ac882926da012a05bd265009502c62e985d9179d01ae7948fae80674eac0078227045200cc389871119ae041a019c227006a003c01b84710452012cab2800d0dba10042018521036600c400e8033016e135c69480c3016201ac45c823d08e6252c55e8af716fa50545bc40b1806a0034058939d01120294a0a818715ee026c51d4037845200dc1d782210306171438a40b996062eec54381b1176100de1108229053a10c465d811b203900163c185e5000900d605c80c70172037c2ee80dd006e167c2f0800f006a4a5c342871321223e9406c85c30a11037e01b80530171037605c85df006e014e34293a0806f00d405c86e7001e00340e2803700a6037433f85df04de25dc1c1823b04c2466a06ec0b9006e02b402981c5048e03040d340538172034c01a86e7035e037c1dc40378172071401a871101aa1c4c9d580b90dce003c20c85b719ae045c077939904520dda01ac035017204749d881c4806b02e408e81c50df61be437586dd001e0034113822102da038c33f86010c0a02b403d8703112a00d40a883530556014c12e81ad006d00d63e381c5048e00d401985d101b9038e05c811d038a09ac12e86fb044205b411386d90dba1b9c007800d0a1611ac0a880370802038c7ca930105cd00de33c81b5291a00da08ec0b90db24a5c08e846d0d0a183421385cd0bf1047605c86850db20474303860d055a060206ec71901b9047623680b881ab4e4438940b98172089c2d080d50986003c006815f010a04720afc0bd01710476010871900b21a9450e8b35131a2e6a05ec2270b4248d482c818f0b6a02f206ac4cb0173057c14e800d0172130c0af811d001e25c40068021029a03547ee883310621f3c44e8adf159e4a7a0afc15f07aa003426180ad017207020afc62f0b6e02b437c87110d5219540e384310aca01fc47d88a31936057a0e3c6f90e221aa4a5183af07d640741d1411d838e00349d587270986003c08e81ad079a02b40e041ada73210c476b843306ae1b74ab29367080104760e393ab001e003408e84311dae10cc1af83570dba1b64ab280ef0802100c12d82e3036610840ae411d88e2071c9d5800f001a039c0ae8423054a0a4c08e81ad03660e8c2da9328838f06ac264800f038e05740e186dd080238c418584350b964b1a0e3c4c9001e12040e1ccd72121070638c8a5b00b20e5c5cd41b786b210d20d7c29d212106ae3ab94a30c5e4eac27441a7801a4a7c44a87190f8e03720cfd05f06a9063e21a8433075e407206ec0dd00b10606154843682f7050c7e3417987021c645d94169974a0e042ec8b79174a48c45cb40e196e22c02069c0e102d2177406981790dfa0a2c87e417980fe059444a87c7048e0fac0b7d057207505ae9be90fc82d30034040416585aa01fc94f416394ea1c6453940978dce0fda041c083012d012604180488023020c00840d1810603420b0c0830aa1055e041909282ab020c27e414b81062a6a0a3c08310a504fe04187248277020c7fc413181063fca070c5dd0dce1bf432880e100460fa41458adb24d2120c8a840e18ca2177499c93890bba1b9c37e84830c622b6c070867f2b762bc2070c65100fe1bf42ee86e7271218c456d848301c24bfc9918f4d02623d44245865125fe4f0c7a0915109ba25ea098c65125fe17742f88493091233fc9e195051e8255049408d8c81c3194403f92ff02621214241848f01c23d42098c5dd0ca24ce2070c5f100fe122c24b8cc31e8233fc269804101fe3d3438c867c80db1a0c2d0800f281e4b1c07086d30e1e361c036412f8fb63f440c9813f230d04b6127892926a1008601080f5178d0476ab28434823300ec8ff40f581ea0034565811909862c1c5de91ad038a091c5d4841914ae4d243e6883124a62e5208cc99d0e4d03d638d8b5e80431c6401040e181b2036c8004021804203d408c8b3308e22c241b280e0823300841b380e1972e003401780e082030404264411584ae3dd207ac71d16c1038eab286e70cfe1c2c2e08229048a1c52070cbab018b48bc025405784ba195c33f85df19d609bc7618280805f028c0254021801a1c64566401782821a72009c01305ea0bdc63d401398ba0bcc62f400b8a36147c28785a50026005c071800b004200bc0d782ef067234140499157086500be1778d0507d64734217848f0e261b6c0b594f9006600bc75480c51d1d00be2e480568043147c2d2851b0042123c01780e10e2503a621a90f281c30eec0c081e880af1644012402f85de3c8c02b8671129200bc19b8ec680af3c8c1778f0d1e420bc402b8ec6804306bc2478f2f0042007408e812f026204b40928e8f1bfa03841dd90711aca3aa2070cca705de1b943f08f1905e6365486d818f1ebe06ec7ab91150f4e1dd2010c48f1e5e329c1778f57004251d40ab899b02d63a3c75483a1076e0eec77d906d0f4237f478c865b0fc23b3c37282f71f4636540ec8592819b4f940a840c59aca37f2010c48f05de008401a8f5728ea266c0b58e8f1d520e841db8efb20da1e846fe8f1902a64b8c464400b81c6005c009851f0b4a051c005851f0a46123c7a48f33019a07a4291851f091e3d2417785cd1d5a3ccc0aa8073076e) (q (ReplayFast.packedGroup 6 0x1c1437481510129000e36986d101da000a054c6e70dd231040a78c12814f1b4419c871081332fb40bb8c4e812b05340ff40858e0a2d7497440819d76452437d809880db056444082bf070101ae11385a100cb021405e405981ee0bdc1a4405782520b7c34180590636098c713835b011e015a02cc08d0151015e0d281a1037d00d6006805702ca2254035803524f220ac7ee8a0302822c0202bc00d00ae016403280530102168406e944b006a06ec02e81e91bce326c61b806d189e127464984a917da0104956406d8b42512c369821f044a060c8c6806c8103168406e944b006a25c4164800d040e2b3c1e981e900a2379c037c1fb186d01962d093ea80b30194083806f0e3200d40068059089a44ac206871b27ee0b6c5a1894d27dd01be02b806501ba161c05b406582ca225441f80651d7629342d2818d0e3201ac2c18fbb0aaa2e42035c00f0e3203d2032c035001a2c0438c803500ca01ac0b288950f8e01fc0e2824702dd01ae01a810d00ca034c007898f006a059444a87c7112601fc02b805320c2415c09c8247015e01ac38d8ad914f21152035d5bb0dce13042ef847901b2036c112854d0156400c7dc858b03b5019601a800d02ca225416a807f01c1015e03282d50182015a032c0c1001a00d400787190e362c0416d910924f205ec5af4057806a0034209405380ae01ac02980a70df200341c080650056003455e8ac7111a2b4a032c11b00a6003403580650b0e02240cc406b80a60194053800f125a015c9b986f9070200340358ad30ba62b1c37d8aa30da21bac0d195af001a1a04a0780e7146e2aa4025836b022501ae007800d159a2b1c37d8aa300d6161c0738a37155208ac1b5806f105a22b4025406b801a514a02bc00d0102014e03580530da201ac02b8035014e003c37d809519c2083c68e871b16b62bac0bd8a40816f1c6c01a8e5480d701ac02b8065014e1bec37c86d1016e50440ae82470e3600d406380e315ca2b9c4478aec81c71c6c1e9836526921ca43e68b410b2a05e2063c03515d62d4ca7789fe816f01ac04ac057006a003437d86f9220e1c6438d93f705b601a42638b6c80d70194368867f281e015c01a80a7001e003437d91090e321c6c16d8143089a3f1c5af405780ca01ac8c5800f012a0194035867f2b764dcc053800d0df61b44123826519d6015c22b83e1281e047416280b706621bb416389fb06ca0f3c08a40b78ad620cc3e7838d071611341b28136812b01ac029c6d900a501ae007802100d64dcc37c838100ca029c37d86eb0da2012c00680a3028249944148e2b01162c3c58c8dc915ed022e41a87d106ca237c0ad83b10c3215da035c00f0df20e0437d8bb10ba6031a032c0a7001e1bec37c86dd01ba0e049b980b701620194035864101162eec3218bb080d7029c00786fb01ba02dc03286f9070202c49b986eb001a012c051814101c612040359265105e20a404a885b26b204ac8e240e3828202c4071926510524d64a478b0f0a4e2bda071cbb91762149c5be408b81ba012c03d926524e220bc414886d26b2523c58c8ae304264eca035cb0317722ec49608a8680cb00340d186fb01ba003405380b70df20e040078acd00ca02c49b986eb00c2012c035872f1052231405e8a3680d7003437d80dd016e2b4c053800f159a2b1c37c838100ca24bc347864301c6012c035846108b62a8c0ad80a300c205b42408921083e1b741b7836b06da04fc55487eb097e100451b86f102a23de46be8da91b4216a482e40658df6037405b800f26e61be4053800d00ca022cad740e3ab42260455e408b81ba0e04058808b26b21f1406e80e28117037409b40658da201947c486f90df6003c06e9373016e022c1c080b1022d019637d80dd001e02dc0538bd917a22f1c5c78547096a019208bcbd116322eec5ba90f1152d037601a8190816f029c007800d0df61be41c0937301ba2f640d18b19177617649ac80b681bb003406e8117025e04d42408a6c826b003c9b986f907021bec09a88b514e104d62ec86eb06ca22144368e6f095a251a097c8b51529045e08b80dd02362a5208bc00f01ba4dcc37c8381001a1bec3758117023629b208bc12f0d1e1764007811706ca221443693b31cde0b1441d8881026a008208bc00f022d04be007812f028a045e584811715ed05162ec8365110a21b4737871d031104be00695ae81bb003c9b986f90702003437d86eb0dba03745518acd03aa24bc2ec91ad157a12d43d590b1031a100c55440dd801e4dcc37c83810df61bac06e948f1612045c8d68af6822f1a3c2ec88bd096a21c443a8873108a0d9c9d68ae281bb003c9b986f90702029c37586dd06ca46b408b80dd1771045e2ec888510da4ecc7378533058a10040a240a7801e003437d86f9022e041c1c08b9715862e4c57e8ba7014e2e942ec868f280246b45bc40a7822e1b4433f940f022e041c0068ac30df62bf45d3800f172e262c9b98a510e3a564c08e8b29025e1f14053411d81ce00cc1bb411b8db2195c3044117801e003437d86f90dd6041c1c0937315862e4c57e8b9d0ba60d94443888b110a1f4c422886d0236045c5d28ac306ca2e5c240804b16f205a40518fdb2a5e3e1208dc6f9020e0e040078b970df62bf45c9800d15862e742e988df0f8a2a0c01793ee822f0034007810715861bec57e8b97173a) (ReplayFast.packedGroup 6 0xedc2888bef17be0c940fa8130800b0014004802717f5002632a8003005a567c03482ef011a001430887051966021465b8631195612ac0048293011d002630886e91936028c83f87390e761ff43a395190e7a32c421d8009122601f460840858dd20c9c35c834d01321ef4635904b052641fc0518c9a80d30a140468005005a1c1c37387050dd2024404286250c6232cc65b83270a2e1ae404c8c6b052653ac3c185e5193603ac6528c110a1a1c8c20b94f309c60674034817e813300fc8b38743104e3462042c003005a0244acf8285011a001430886e70dd219546598cab26c612ac289868d08ae53ac8b68c6b007e459c39c873b0ffa1e4ca8c8cb11226021464080bf0f5239c412a4091811a001401686e70dd22fec5fb862305420a5c5fe8bed17ca1ae420b80692891023e18e8c6b122600fc8b38cb121564262046c005000619546464005811a000c0028293016e320a046c08d000600145f5802d191219043088c5f1d6a1d041618869013902360018005005a1aec64440858ce23ec203ec0030dce1ba414282c329d624d417784db014100163208611005a000c37386e9011a567c00286b30d7e32d43188ca909560a1404282c3192e53ac05182ef00fa1ce439d87fd0e8e54646578445122624d494e8c0e810b0f340168641195212ac001959f0dce1c141498093007e43d48b7873b195e1d1c29884451226303c18e8e7f2182136c0dd91ef010a4e32002c08d0c2200b40488005064e023c149809d0006567c30888650fe21ff43a1807921ea00240498c6d0e7a18c4633408f800a0c9c308808d005a024464b80a7193a21943f886310ffa1d0c64a8e8100121cf2002c611011a00b4048828505161ba40d180032b3e1904373808f0126026416180a710ce1fc43de8743069a3a0466e82ef007a0012053c611006a193a04cc0032b3e026404ec64f0c961ba4362409990ce1ef41a7841f03d1024e6348293192d024637386e90146105c03e80690d2a1d02047c03f22ce53cc3a0824f23ed02363088035005a2fdc35f80030dce1c14374864f17a221943fe80b717da0a4c5f2807b2892122c18e8bf3122654645fa408582ba196432086e70da21ba43d482f70ce62a449308c1c80f72f942fb8bf0805b170c36640138006004c6048c0305e2301a013c2a10029009661286171835008e1918f2722cd007e05b8c968037010401f8c64802b02dc5f640038e0e1b5c38286e90daa000c0478091011a024c0118ae9273e005400d82ef16ba0d641548291054e311c6408c111962326c63c8bfb0076028c176813d00ce08cc19480f3123212cc25781948037005400180910e0a1b4c049867b0dae4e7c00d807f18fa065c38c890080371ba4001801b005a1b9c13986d7273e19e404240158006024438286d3012619ec36b939f00460234373829905620acc1528c7917f632046088c6b16ba065c17a801511fa0e8433740038182000a00cc7190095000e0018019016e0acc15a82a917da318401f801f00960264069401f816e2fb462781bb0e0e1c1401281ff014e007a012c0b7189e06ec383813903ba51d400fcc370e36546a00cc0b70006006415982b517d9006606c80730dd205440018019056605d200cc0030e0e00642e780b7040a0acc06940198946000e38386e70dd203040018299054a0ac406c807b003205440a78c191836305c5ee803f01f605dc03c80a90e72404461192d7065e0e847078cd5184a123c2e740198182000c15880d900f60a6438387050dd206ec00c8be3003e51d45ef8027024e0744a3d8bdb05f200945f884ab17ee173c07892250a222fd200fc00305620a6400c8be700ce03045f182a517ca036403d87070dce1b4c36886d70dd21b54aa18be103be15c409c9319014e079c0858bdf003e00945fb85cf0b4a027431d86370af2122c19c8bf101de0f2c5f785f709220eac1978af9160a048c2c0409d8dce1ba48978bf30c2e0e040bc82d50d8a056c585402597ce1b9c36986d1091e02745f9401f97ce1b9c36986d10422040c5fb848f0a9212648e08bf30c762fc41ac86170bee2d8a00cc0c100060ac406c807b054a0a6437386d30da200646248c4b003e029c617802501fe315c2478c55013b18ec30b81fb0701009611790f50e7240441d68c50803f1c1c60b81dd02e651d4617401981820364383817702fa00640ee947518250066060800301b205dc07d81bb056201ec15282990e0a1ba498c80a7186200fc87a873b0e7e1d1c3c780af024e0744a3d815318020be461c801f013a17dc6c8928105de334461f8c3d1866170c9938025003251da057c0fb03761b4436b8c2d03ce085c20f83cb03d1029e38386e928ea133203dc7070e0a1ba462c8bfb015e05f4620872328ea031a001c0c100f6000c05380d901332fb462787070e0a1ba404c817d040207fc063c1250199029e03d8c9b0da61b4414d8001092e325430b863b00df00d41c0400380f6326c060800301b6034c088829b000201bc1c080c7014d01be03d8c9b0006036c37382d502da01ba06dc6e700a1000e060807b0006034c06cc0350095000e00186d30da20a6ca17907681a7313c383870517da02640be80e503fd031e30b8615192a14d464e40a7814e03ba060c6d11b4502de37480a30dce06140254099813230da057c17705622fea04ac7070dce)))) (q (q (ReplayFast.packedGroup 6 0x3932003c003005a0054acf8013000a1b9c37480270036107c1f586a5008e0bbc0038c73064a0d3c3de904b19ba01e401e801e800f1b9c3748323069e1ef4825904f21ea337403c8007007a010c60c8c2308460eac0b38c12808f000cacf83510f7a412c8278cdd00f2001c01e801f0086308c1d590711825010e3748151219a074c60083ad1819007e3748c05003e306a00dc027000600b400a959f0026001402182bd0c82011c00d807923fe53cc3a18c77019e34ca00dc49d0035011e37386e905de015401a8bd12892011a02ac6e903461b9c62d824f1a3d010e01380050dce0ab40218c7900aa0bbc87980c905aa55b460d4055804e0ab4002804318f200b400180152b3e1ba487982d52ada306c0a881bb03a63014024c03b21a1010e0138003005a0054acf80130646010c1a687bd2096413c02f87968087004c19180270dd2005401686e705de010c2118049006a015432d956d184e1974612805b0c9e1e8c13e405b8c2218549ae8c2a80ab009c1d081e88093091c01a8047879a1ba40d186e717a22dd4023804922ce008c39c812d2022175cac74049807a010494c40478dce2f4437481a3079a471442f87cf2ada0e32013c6e9000600b400a8013000a0ae4023844d00021c1c3828049004e07fa024c6e70dd2016c0a981510846074c17781191815011e001959f083e02dc64b800106460d3c3de904b006309fc8078c92802b011c0168bf7000a2f9c0338013002a2fc402a803117ba1ba40a881bb17e6144c0848bdb17de074c0248be2808f00b45fb800517ce019c0098323002a2fc402a803117ba1ba40a8804717f206ec05b8bed00061b9c24a82bd019217141778be319722fba02fc3a121e5011e0dd851502c22f8c0e98bdb09c6011c0ce403180aa009e01a956c802b00b45fb8013002a1afc24e8bfa802b004c013805f002a2f6c018800517ce0c8c0168bf7020a1b9c1a687c3104e01a412c807709b6137c726903317e901de0018705002a00b45fb8013020a009c5ed805f006200145f38323069a1eec3a387c3104e01a418c94d10142229c2888fab17fa2fd430892dc80d31ba437390bb09b61502018c6e705de0bcc31f8be8802b009c00a8031005a2fdc4898bf50a22009c009800517ce0c8c08286e70d7e53441a684db0f7a24d481a844317e6185ca8c4055805a004c3608bf68063244c013805f0dce1c1437482ef08d2108c0168bf700261ba405b91e717da2f741568bfb0d7e02b4ab64027800a000ca1b401597f60ab400a401f83a60542009c003005a32245f5800518de567c06c80130e761d1c39c80630006007c60f817d189a321419780d10b8a322a00fc0030dce1ba498c81510376007c604803b1b22027c64384db23dd007e374815100064f8c0e98125189a05dc61a401380061b9c374827f190e43d466e807920fe317c604803d0146307c64180c92632054405991ee80130014016800317ee31dc6448c692b3e0d2cac84005800a00b400186e70dd2004c644801f196600ac01a8027079a024c004824f05e22f4463f83471ef20fac5b44009800600b4004959f000a1b9c009801f1966009c1e6809321ea1d043e0829319121c143748085063a0c5c7bc80b5193e309c3c5815103a6315a013c02d0026007c00182c3192e01fc013401f8542007a009c0030012001438386d70e0a1ba4034807b054201f417780131ef2090c1d083eb076e100c0188c8d18d6328462082f703ea304402780770e462f4c07e403180061b9c3748035016a01440188c35183e05dc0a881cd189900c637386e90d7e2f445ba944918c630642128151039a3122009c2ef0542004c04680310dce1ba402881f918323fb402a8153189204940bb8c30806300d437486e70056093c5e886bf00620edc05a809100a100c600180350dce1ba4015824f17a21afc3588c8f067e0a3c01880030dce1ba40fc93e3183d02360018c8d18d60bc4640407d80f60a840348003005a0024acf80050e0a01f420f83eb1ef20c5c0428c8d18d6320401f832121aa565a03ec07b054201a40018009000a1b9c38286e900fa3de41db808d006a021405a8051063a024435f808f16ea306463184251012074c62440918006307c61a880903a605dc626408f9d6a1d0c413803f0d7e53cc0678e74811b000c016959f00c632346358ca1188200fc19281f5029632dc96e8cb10a22055a03ec07b0542000c002870500d20c5c042800918d600b4acf90f50e721e9403e40858dce00d4548407d80061b446468c6b1902474c04c865900fa32da03dc069000600b4004959f000a1b4403d8f79016e320c6308c7d01321ea464e865900fb0cfca99407b806a01fc6308003190601ec03f80030d82320a03dd0f50e86209c01f86e70dd2068c5e8824f29e6033c29f40698012001401680030526009c03f8c8305260a5c03f8c9b006a08dc35f807b05de01a41848c9118160c942d1407b8dce2f4438387050dd253ac3c18c930a1a151a034c293052e01fc64d86bf006a0a1c03f8c7d0da61b4436b870508022ab46488b3f07ea310c84887130372163433d4027846e00143688986801300b400186e917d62fdc0138bfb0d7e00241498bed08621132004c005004e2fec01a86e700062fac0168bf70d7e2f444e486e90056041438282c317ca01eca24824f063a0c5c4898f7917ea) (q (ReplayFast.packedGroup 6 0x68c079803b0006027c007808d009a064c0428053019624bc47180c1006e014c08140318eae354c0188e288197068c06084b5276e210c4368e6f00de1d5c0658103833e10d207fc57b09a903f62bd81b4804306a401040fb8b3a008207cc5990041006eaca801a81ef13141fd402b835600aa07ac6fd0add00b69cf82d8805725c4016400f800603dc01a809f01ea004c0d1800f004203e4037802b0d1e2bbc04240f781ee01bc07cc1a3035603ca07bc68700a603d4308800f0032070a07ac0c103460404079c71d1a5503c6452803481db1bd42f340eb86ce0d9403940e98d5e09b2072d2710219038e99d94830bfa20cc365934481c3564c38e8040808f025438e8098806b00d4023400b806a002a004c035001102c601a80b0817300d405c406d806a01b2044c0350111037601a860e81b700d409540a5806a0292069c03503ad030e01a80c281a300d437640cf806a0a22066c0352891032601a9206818f00d44fd40c5806a5112060c035124d02fe01a8936816f00d447640b5806a2652059c035177502be01a8b02815b00d459740ab806a2b1a054c035163d029e01a8b78814300d457b409f806a2af204ec03516f9026601a8b44812b00d45c74093806a292a048c03514cd023e01a8a2c811b00d45544087806a2a8a042c0351585020601a8af280ff00d457e407d806a2a0a03dc035152d01e601a8a7a80ef00d44834075806a2c92039c03515c501ae01a8a7080d300d458c4067806a291a032c035150d017e01a8a6c809b00d451b404b806a2952019c035097e4a5c0234013806a004c8fa8b7300be2994006892f0096013459e8471235a2c5c5c68033086a0d0c1ac804915290136008804c802700d40328b3d001a004c0264065806a47d45b989c70e4e2c5c0078021008e017c532800d125e2ee42ab804b11ba1f14ac38381035600b200dd2492292003c1bc86fb0806335c0a48f7d00364242026c035001e0084006892f00be29940268ba480bf00d48fa8b7300ea00d45d2800d125e017c59e8367018a2ee2031c5a1001e00648e180ab0d15017e01a806b23e5016e113806480b300648e485291f620156334924880a30e14009404f83d21bec1bc816a808f011c412404d80a6043a023c0471761012646e809b0f963f043d9818d272e0bf2023c00d15a626c43938b0f173a505450f40458d160062021c033036d010601a8ba6807f093c1c6403d806a2d6201dc00f00410006000808080730004a08403180020e0a017c001219100b600091ce804f00047c3402580021e6a011c0011d41006e000862880330004a0740178dee201200ac0012895004e0c2802e80230034051400b82562c6458787e71545002605c8ac6800f0004385400580023382001cf890003001400082ab000a12a400184a5000e1b9c00086d3093e1b4424b89bb03f2323401a956d0d8232ca003c0070002004437480052a06049c022829f0006129424b849f001232946468c6b196631e46208c47195601340828323045e10f42898a9880131b4c01a80010da20014252849f092e26ec00380110dd21b9c0158ce3008a012c1e680090016005c3b54011800a000414f80350e0e1b4c36887050e46129424b849f137600941c0400b800a127c0028209079a01cc37386d30da2129424b89bb03f2062c02840098002001400186d10dae34940744001816e0002003c4a90009000600280010952326a000c003190600b464b80050dce1afc24b849f192a324c32e8001052a31842fb803517a10016003802d002a004c00480050d82315c0be8018800b00240088007005a0054009800500160ab400d86bd1965006e38387050dd21afc62c872318f2479c0928c4110fe3282005c0090022001c016801500260014360800318ee31a407c83a101d1002600880150026001401686e9003631dc0048c2702a2009c0dd81d318d2094c60740098046004c0168005003631dc1918011079a000c00a959f0dce1ba401e81f900f232cc39c8741055a1dc480887c118d2002407c83a10dea07a40a6841f03760d2402c8c9f181e38641d481cf188a04840f8815502ae066c2ed84b70016156489d4023805a001400d8c770022005400986110012009c0118c26804f000cacf86e70dd2054406481bb03a60bbc0248c0e80471b9c374803d00460e840f482270299006e00986c1000d0046001802d002a567c00980050dce1b4436b86e9057202dc64b8001064600c439c873b0e8e00440138c99078602540dd801b23ce074c2118c0b05de549200dc0b70e0e1c140ff8cd50035009e28a8026803702dc61b817301b1004601887410f821ce40168005002600540038003057202dc64b80010646567c03186e70da21b5c374801b189e0d2400882ef1932108c64883c3224a21fc61b4031805a001400a8003016e00c464b4027816e018c70b8147188607dca3a8c3680370d1c3a087c1189e1e2c64840078026001c00d86e9000610e42268c4f085a007e01a8b748037001c0018435002600b40028015000e006c19183cd0dd2068c87983a101f2007c2168b752b2628140b281410c79007e38386e70dd231241568c5905aa55b460b931901920bbc0438df1126a314a00dc0032b3e312c00d80790e821f044488c7280371b9c3748039007a010401d803f183631d46028c5b02a6054402780c921a6) (ReplayFast.packedGroup 6 0x34aa010c587004100ae006802d01f200340298365005e00d4015804900260264ac984b50aaa012c01b806e809717648f28e6e806f1684063809900ce1c24a7185dd02b24d2c04b8036805f011c07c80e10aaa00342d0845d0e3a00bc06380132906175441894190079012638e800d0b4202540488041089a068c13680f908521554086804500d20e4422b804908ba00d2024c7090056004c6a7806f0bb203b2022c01b000100c6029802f001a168438e80910082113403d80f9021e1324086402f801a00ac01a85a10e12026400f80f900a6031cac9855508ba1054417885b1de6038c037824f2ac6556c03c82df006100ae015802f0e1200342ef85a100a6025c03380c7013202a434f8953006f3a1403c402f805600bc34f810c805f00bc384800d0bbe1684029809712a61c7404a809101923a1403d402f801a00b2015c00d005600b60388d2a8057017407c85a1005600b438e8066805b03e409980e08057024409980408047035c10f81a11cf900860068019004600d400e803b008a002c016802100d2068c22680cd26ae0d943e780b30aae1d640154021803a006401180450016008401a402d80aa4722010c021003a017402c80f3049e00b4065871d010206c4015402d8fce00ae4b8806e804f037401e4023803a1a040194021803a01ec011871d00f10076002801d149a00840c686fb06f200b40f18035004e17540178eba803b00740028042803b001400e802b058a078c01a80270baa0034007868d0cc221c443a884500920634010803700961eac38e85570165012e0509403013900de01b80988093078c01a80270baa00ac162868d0cc221c43e4800d001e100c1b186dd0e26169402480fb000e0c340f0805d261d01262ea82c50cc221d44228049008e1c744db80b2809302644889592806f4edcac9402b83c600d401385d5080a10040c680210dba00ac7368713005f1c442d2868d2876011a015c4010dba10140d093ab01aa41ea013c0570025007602987108017002c0298712802b520c20a845701e1002e006800b098a00dc00584c50012016c1f585a5003a003406c80a3019600ac013809311b61f147e8802f0026005405380f90aaa44e484e8583095a06f403a402f801a028c06588db0f9621b404a806d006a00bc04e4027801a0364051801d00b60fac004800b098a012c00985a5019600ec06f84b50092460c013402b898a543c0158013009700542e084348057028405f80cb0076037c04180728017002402d83eb003a0364006800b0056027c02f8087007616dc06f8cd50156023482c815b06d6013404480fd2152064c00989531a6100ae004805b07d6007400680d90146008c015800d0012169400e80d90146032c01d80df00c2012c01d800d01b2028c06588db0f8a20d402d83eb0b4a0192025c03b001a028c065804b0126428404e404b8076003405180cb11b61f147e890c50096022c734810300dd019605680d30aae3ef2015c5a50196543c01d80af0aae427406f80728047007482c400b8012016c1f585a5003a003406c802320b200ec051800b009602bc05280b91f82064c037802b0159002e01d80350146032c2ab802f2a1e002c84e806f005601ca017c03b0aae0d9446d86f70f8a561c397806f0baa040a011c05b07d6169400e80d9001a021c0559059009a35f40424009803a416401d859f00b60fac2d2800d01b2028c0658009010e543c01180af0aae4274039802b235a002c03740098b3e008c01d805b07d6169406c800d0012030402680ab0dee056c399818d0326023407393988013167c05180cb11b61f14032802b005e46b403780090162237a032c0cb00d6019465f80ac80d732fc02540658196031484e4061811e058c850806480b700742e28436809303ac1c440278f8a1f347e887851eee02b47f3804a803b00743ab862f01ea047a00ec357004e1c24035801d0d02018480e854b0b6a173c0298da2803b009c1af8359009202ec8e580f7003a02f40d08053234d0126013870900de0d7c06c8049016e014c02d404983760d640068049020901ae1ab8cbb053a09a2024c0270e1201bc1af835901b20034029805b00d602dc061809b00920864393405b81ee1db402d91a680930d6406c81bb019e01ac024809b282a0282013c06f06be0d6406c800d003201dc01380bb016e02d408380c3019e026ca0a82190e4e0282083c02700320d641af80bb020d02d61ac801906be02ec0838049816a012405740b5816a1c9a024c35906860364084809d009202b2084c03b032602947e040b7801a00ec05180cb016e0134393950f11b61f14025808b8dea003402680a300fb155c0454077804e0d6400c835f017601ae006805f01b2028c06580770e4e01ac46d87cd1062023c03e80c3115a0292083c359001a0064082c0890185032e065800d062903be02985b520d603ba081c9710025032e91a8727027252142d082270196173c00c84ff0b4204e426294852642089c0ee91cd0196173caa090db235210d415980d917a6040c36c860b006a0414083817119da17dc673410799a617dc66d4105827205f40b981f30bee382a081c7130197132c09c82270b42077406c91cd098a521408193210b8608c40658cc90b4a00ec36080b300d2352c02041038272006482d94848197089c2d081dd040648d42da901c806f))) (q (ReplayFast.packedGroup 4 0x54006844d003e00ec00381a3012209b421440158016001c00a836701b20174070922f004d005600680f2801f19fc2ef803b25ce330c1378df90ea9001e01d800700aa003c0058017012200840278055001e005c0488021000e002c013801525de006c034401780aa003c0058015000e1c740338099007a006401085570046004c25a801725de02041b2804b00de1d5c07f805d01b205b4721401b81c2505406c40178042013a00ac00d005d003e007805503760112007c00b001a00b40058049001603641b2801111ba1f1401387d1106a155c37b8fdb02b6005c397832f046a126c2ba807d041608342d3813a800f00c402a80430076007400980070d0e00d402384b50baa0034007868d0cbe038443888750aaa1174577882d10324fc420a86bb04d9003e2ea8053001a1c3c02b80c50b4a21043618859105a038481480e90829001e00e801b001a003c0098007009a12d407085550056016443a805b0d1a015c420882d0029016e25a8fd7117a00d40ac806e80b30034007801d0036001c015804d01c21554418801480570034136802b01a1015e029870f018a4efa026c09500560282018c2ef001a1a0c02a800f009a00c4003405580160432026c68324420402024c0690e3a0202015c59f005500de01d89712466004a017c0710016) (q (ReplayFast.packedGroup 3 0x1c2cf800f0a92173c2d2803b018a036401480030022001c8d68001010201fc06d85608007000c0034011802203940704013804a00ca007c0530835001e00a800d0346006400580150166005c03d803b000e00340d18095089a41843e587c510da3f440078013096a0b2c7348d6f0cc5003e00d80150166001c1f880170cae003a00dc0150166005c03d803b0aae001c00681a306ce025401a8051007e1f2c3e7886d0eb200dc0374017802a00ec2ab8007001a068c1b380950016113400b803903c6004c01a84b50baa006c83087cb0f8a21b47e8872f1fae39a437593c68037005400681a3003303640a08040802f) (ReplayFast.packedGroup 1 0xd005e002c01380070b3e03640078549293a173c0008005002600440029297004a48d403180ee8003001c2cf800f0a92173c004800d062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37281 : (runProg 6 (evenMask 217) (s37281,get4 s37281 0) p37281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h64 h76 h84 h94 h95 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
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
  have good : Claims4 f s37281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R Z4833 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6034,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2599,Z7157,Z2599,Z2599⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3824,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z944 84),(R (R Z5274 u106 106) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1791,Z6486,Z1791,Z1791⟩,⟨(R u126 Z2806 126),Z7337,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4244 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5478 u107 107) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R Z6849 u95 95),Z1969,Z1969⟩,⟨(R u64 Z3089 64),Z7625,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z560,(R (R Z4578 u106 106) u120 120),Z560,Z560⟩,⟨(R u121 Z1280 121),Z5738,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6990,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 Z794 112),(R (R Z4895 u76 76) u120 120),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1611,Z6130,Z1611,Z1611⟩,⟨Z2645,Z7217,Z2645,Z2645⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u84 Z1005 84),(R Z5324 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1860 100),(R Z6594 u95 95),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2863,Z7445,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5536,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6892 u95 95),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z7688 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z628,(R Z4643 u124 124),Z628,Z628⟩,⟨Z1341,(R (R Z5781 u106 106) u124 124),Z1341,Z1341⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7040,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4985,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z6226,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z7250,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),(R Z4028 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1021 84),(R (R Z5379 u106 106) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1899,Z6726,Z1899,Z1899⟩,⟨(R u64 Z2898 64),Z7511,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z456,Z4380,Z456,Z456⟩,⟨(R Z1177 u95 95),Z5603,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6912,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3357,Z7746,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4712 u120 120),Z657,Z657⟩,⟨(R Z1388 u95 95),(R Z5830 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u112 Z2484 112),(R Z7073 u95 95),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3550⟩⟩,⟨⟨⟨Z87,Z3786,Z87,Z87⟩,⟨(R u84 Z901 84),(R Z5049 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1732,Z6362,Z1732,Z1732⟩,⟨(R (R Z2741 u54 54) u61 61),Z7286,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4108,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,(R Z5428 u120 120),Z1064,Z1064⟩,⟨Z1931,(R Z6770 u95 95),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7588 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R Z4457 u120 120),Z518,Z518⟩,⟨(R Z1232 u120 120),(R Z5630 u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6940,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3422,Z7802,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),(R Z4785 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1413,Z5966,Z1413,Z1413⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z4853 u76 76),Z758,Z758⟩,⟨(R (R Z1499 u95 95) u125 125),Z6058,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2608,Z7187,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R Z5289 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1845 100),Z6514,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2818 126),Z7360,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4256,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R Z5486 u124 124),Z1108,Z1108⟩,⟨Z1974,Z6867,Z1974,Z1974⟩,⟨(R u126 Z3207 126),Z7641,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4583 u106 106) u124 124),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5745 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2332,Z6996,Z2332,Z2332⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 Z804 112),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u64 Z1616 64),Z6162,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2652,Z7225,Z2652,Z2652⟩⟩,⟨⟨Z287,(R Z3976 u76 76),Z287,Z287⟩,⟨(R u84 Z1009 84),(R Z5338 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6634,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2868 127),Z7468,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R (R Z5549 u106 106) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6896,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R Z7699 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z635,(R Z4683 u120 120),Z635,Z635⟩,⟨Z1352,(R (R Z5793 u107 107) u120 120),Z1352,Z1352⟩,⟨Z2414,(R Z7044 u95 95),Z2414,Z2414⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,(R Z5009 u120 120),Z869,Z869⟩,⟨(R u65 Z1695 65),Z6294,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2677,Z7255,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4040 u76 76) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1028,Z5391,Z1028,Z1028⟩,⟨Z1905,Z6737,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7526,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4400,Z472,Z472⟩,⟨(R Z1203 u20 20),(R Z5609 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z6920,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3375,Z7753,Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4721 u120 120) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1392 u95 95),(R Z5854 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7080,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),Z5202,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1739 100),Z6382,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2749,Z7297,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z330 71),(R Z4114 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,Z5435,Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),Z6782,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7592,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4462 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),(R Z5641 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6961,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3430,Z7822,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4794 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1422 84),Z5982,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z7122,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z775,(R (R (R Z4865 u76 76) u106 106) u120 120),Z775,Z775⟩,⟨Z1564,Z6094,Z1564,Z1564⟩,⟨Z2613,Z7194,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R Z5305 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1850 100),(R Z6534 u95 95),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2828,Z7378,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),(R Z4276 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R Z5500 u120 120),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6884,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7650,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z605,(R (R Z4614 u107 107) u124 124),Z605,Z605⟩,⟨Z1317,(R (R (R Z5758 u106 106) u107 107) u120 120),Z1317,Z1317⟩,⟨(R Z2344 u125 125),(R Z7003 u95 95),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4939,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6178,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2658,Z7232,Z2658,Z2658⟩⟩,⟨⟨Z292,(R Z3992 u76 76),Z292,Z292⟩,⟨(R u84 Z1013 84),Z5347,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1874,Z6666,Z1874,Z1874⟩,⟨Z2884,Z7482,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),(R Z4358 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R Z5563 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6901,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,Z7713,Z3328,Z3328⟩⟩,⟨⟨Z646,(R Z4688 u124 124),Z646,Z646⟩,⟨Z1365,(R (R Z5805 u107 107) u124 124),Z1365,Z1365⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7054,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z5019 u106 106) u124 124),Z883,Z883⟩,⟨(R u65 Z1703 65),(R Z6314 u95 95),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2695 100),Z7266,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z317 7),Z4060,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,(R Z5405 u120 120),Z1044,Z1044⟩,⟨Z1919,Z6749,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z7550,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4412 u120 120),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1208 u20 20),(R Z5617 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨Z3382,Z7761,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z4735 u76 76),Z683,Z683⟩,⟨Z1397,(R (R Z5860 u120 120) u124 124),Z1397,Z1397⟩,⟨Z2507,Z7089,Z2507,Z2507⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z5220 u124 124),Z910,Z910⟩,⟨Z1757,Z6410,Z1757,Z1757⟩,⟨Z2761,Z7320,Z2761,Z2761⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨Z1077,(R Z5440 u120 120),Z1077,Z1077⟩,⟨Z1953,Z6791,Z1953,Z1953⟩,⟨(R u57 Z3022 57),(R Z7598 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4542 u120 120),Z547,Z547⟩,⟨(R u121 Z1265 121),(R Z5647 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z6975,Z2206,Z2206⟩,⟨Z3441,Z7834,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4807 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5998,Z1447,Z1447⟩,⟨Z2560,Z7131,Z2560,Z2560⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u48 48),(R (R Z4881 u76 76) u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1577 u63 63),Z6114,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2629,Z7204,Z2629,Z2629⟩⟩,⟨⟨Z265,Z3861,Z265,Z265⟩,⟨(R u84 Z1001 84),Z5314,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6558,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2849 u63 63),Z7418,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4300,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),(R (R Z5506 u120 120) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6888,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7667,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z620,(R Z4638 u120 120),Z620,Z620⟩,⟨(R Z1337 u94 94),(R Z5774 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7021,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z4963 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6202,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2662,Z7241,Z2662,Z2662⟩⟩,⟨⟨Z296,(R Z4000 u76 76),Z296,Z296⟩,⟨(R u84 Z1017 84),Z5367,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z6713,Z1893,Z1893⟩,⟨Z2888,Z7501,Z2888,Z2888⟩⟩,⟨⟨Z440,(R Z4362 u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5578 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6907,Z2030,Z2030⟩,⟨Z3351,(R Z7738 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z651,(R Z4702 u124 124),Z651,Z651⟩,⟨Z1376,(R (R Z5812 u107 107) u124 124),Z1376,Z1376⟩,⟨(R u127 Z2441 127),Z7062,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),Z5042,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1717,Z6342,Z1717,Z1717⟩,⟨Z2719,Z7275,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R Z4084 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,(R Z5412 u120 120),Z1053,Z1053⟩,⟨Z1923,(R Z6755 u95 95),Z1923,Z1923⟩,⟨(R u121 Z2955 121),Z7573,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z500,Z4425,Z500,Z500⟩,⟨(R u84 Z1219 84),(R (R Z5623 u107 107) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2100 57),Z6934,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,(R Z7777 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z696,(R (R Z4748 u76 76) u120 120),Z696,Z696⟩,⟨Z1404,(R (R Z5869 u120 120) u124 124),Z1404,Z1404⟩,⟨(R u57 Z2518 57),Z7102,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3818,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z5244 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨(R Z2769 u125 125),Z7327,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4220 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1097 u30 30),(R Z5467 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1960,Z6822,Z1960,Z1960⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7607,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z552,(R Z4547 u124 124),Z552,Z552⟩,⟨(R u121 Z1274 121),(R (R Z5715 u106 106) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,Z6982,Z2215,Z2215⟩,Z3447⟩,⟨⟨(R u7 Z725 7),(R (R Z4824 u76 76) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6018,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7146,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4834 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6046,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2602,Z7158,Z2602,Z2602⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R u84 Z945 84),(R (R Z5275 u106 106) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1794 100),Z6494,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2807 126),Z7338,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4246 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R (R Z5479 u107 107) u124 124),Z1103,Z1103⟩,⟨Z1971,(R Z6850 u95 95),Z1971,Z1971⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7634 u95 95),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z563,(R (R Z4579 u106 106) u120 120),Z563,Z563⟩,⟨Z1282,(R Z5740 u120 120),Z1282,Z1282⟩,⟨(R (R Z2318 u46 46) u61 61),Z6993,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z798,(R (R Z4896 u76 76) u124 124),Z798,Z798⟩,⟨Z1612,(R Z6134 u95 95),Z1612,Z1612⟩,⟨Z2646,(R Z7218 u95 95),Z2646,Z2646⟩⟩,⟨⟨Z271,Z3868,Z271,Z271⟩,⟨(R u84 Z1006 84),(R Z5325 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6610,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2864,Z7446,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5539 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6893,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,Z7690,Z3319,Z3319⟩⟩,⟨⟨Z629,(R Z4644 u124 124),Z629,Z629⟩,⟨Z1346,(R (R Z5783 u106 106) u120 120),Z1346,Z1346⟩,⟨(R u126 Z2394 126),Z7041,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4987,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z6254,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z7251,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z305 7),(R Z4030 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1022 84),(R (R Z5380 u106 106) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1900,Z6731,Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7513 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4384 u106 106),Z459,Z459⟩,⟨Z1182,(R Z5605 u120 120),Z1182,Z1182⟩,⟨(R u100 Z2057 100),Z6917,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3359,Z7748,Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z4714 u124 124),Z663,Z663⟩,⟨(R Z1389 u95 95),(R Z5832 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7074,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z5051 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1734 u36 36),(R Z6366 u95 95),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7293,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4110 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,(R Z5429 u124 124),Z1067,Z1067⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7589,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4458 u120 120),Z519,Z519⟩,⟨Z1235,Z5638,Z1235,Z1235⟩,⟨Z2145,(R Z6950 u95 95),Z2145,Z2145⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩,⟨⟨(R Z704 u94 94),(R Z4786 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1415 u20 20),Z5970,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u121 Z2542 121),Z7118,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z759,(R (R Z4856 u76 76) u120 120),Z759,Z759⟩,⟨Z1554,Z6062,Z1554,Z1554⟩,⟨Z2610,Z7188,Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z5290 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6522,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2821 u120 120),(R Z7364 u95 95),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4260,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,Z5494,Z1109,Z1109⟩,⟨Z1975,Z6869,Z1975,Z1975⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7642,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z572 u44 44),(R (R Z4584 u106 106) u124 124),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5747 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,Z6998,Z2334,Z2334⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z805 u76 76),(R Z4934 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1623,Z6166,Z1623,Z1623⟩,⟨Z2655,Z7227,Z2655,Z2655⟩⟩,⟨⟨Z288,(R Z3983 u76 76),Z288,Z288⟩,⟨(R u84 Z1010 84),Z5341,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1867 100),Z6646,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2869 127),Z7469,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4328,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R Z5551 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,(R Z7700 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z637,(R Z4684 u120 120),Z637,Z637⟩,⟨Z1358,(R (R Z5794 u107 107) u124 124),Z1358,Z1358⟩,⟨(R Z2423 u48 48),Z7048,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R Z5010 u124 124),Z873,Z873⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7258 u95 95),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4041 u76 76) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R Z5394 u120 120),Z1032,Z1032⟩,⟨Z1908,Z6738,Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z7532 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,Z4408,Z483,Z483⟩,⟨(R Z1204 u20 20),(R Z5613 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u100 Z2069 100),Z6921,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3376,Z7754,Z3376,Z3376⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4722 u120 120) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1393 u95 95),(R Z5855 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7083,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R Z5205 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1741 100),Z6394,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2755,Z7301,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z331 71),(R Z4115 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,Z5437,Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),Z6783,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4463 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1248 57),Z5643,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6962 u95 95),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3433,Z7826,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4796 u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1425 84),Z5986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R Z7128 u95 95),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,(R (R (R Z4866 u76 76) u106 106) u124 124),Z779,Z779⟩,⟨Z1574,Z6102,Z1574,Z1574⟩,⟨Z2619,Z7197,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R Z5307 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1851 100),Z6538,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2832,Z7382,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),Z4284,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,(R Z5501 u124 124),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z6885,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7653 u95 95),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4615 u107 107) u124 124),Z609,Z609⟩,⟨Z1322,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1322,Z1322⟩,⟨(R Z2345 u125 125),Z7014,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4946,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6186,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2659,Z7233,Z2659,Z2659⟩⟩,⟨⟨Z293,(R Z3996 u76 76),Z293,Z293⟩,⟨(R u84 Z1014 84),Z5348,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1876,Z6682,Z1876,Z1876⟩,⟨Z2885,Z7491,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),(R Z4359 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5564 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6903,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3331,Z7717,Z3331,Z3331⟩⟩,⟨⟨Z647,(R Z4698 u120 120),Z647,Z647⟩,⟨Z1369,(R (R Z5808 u107 107) u120 120),Z1369,Z1369⟩,⟨(R u112 Z2431 112),Z7056,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),(R (R Z5026 u107 107) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),Z6318,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2696 84),Z7267,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4064,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,(R Z5406 u124 124),Z1046,Z1046⟩,⟨Z1920,Z6750,Z1920,Z1920⟩,⟨(R u121 Z2951 121),Z7551,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4414 u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u84 Z1209 84),(R Z5619 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7762,Z3384,Z3384⟩⟩,⟨⟨Z689,(R Z4736 u76 76),Z689,Z689⟩,⟨Z1398,(R Z5863 u120 120),Z1398,Z1398⟩,⟨(R u57 Z2509 57),Z7090,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨Z915,(R Z5232 u120 120),Z915,Z915⟩,⟨(R Z1763 u106 106),(R Z6414 u95 95),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2764,Z7322,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,(R Z5441 u124 124),Z1079,Z1079⟩,⟨Z1954,(R Z6797 u95 95),Z1954,Z1954⟩,⟨(R u57 Z3032 57),(R Z7599 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z548,(R Z4543 u120 120),Z548,Z548⟩,⟨(R u121 Z1268 121),(R Z5648 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,⟨Z3443,Z7836,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4810 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1458,Z6002,Z1458,Z1458⟩,⟨Z2563,Z7132,Z2563,Z2563⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z784 u48 48),(R Z4889 u76 76),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R Z1578 u63 63),Z6118,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z7208,Z2632,Z2632⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R u84 Z1002 84),Z5319,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1856 100),Z6562,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2850 u63 63),Z7428,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z386,(R Z4302 u120 120),Z386,Z386⟩,⟨(R Z1127 u94 94),Z5517,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6889,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7671,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z621,(R Z4639 u120 120),Z621,Z621⟩,⟨Z1338,(R (R Z5776 u106 106) u120 120),Z1338,Z1338⟩,⟨(R u126 Z2382 126),Z7025,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4964 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨Z2663,Z7243,Z2663,Z2663⟩⟩,⟨⟨Z297,(R Z4008 u76 76),Z297,Z297⟩,⟨(R u84 Z1018 84),(R Z5370 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1894,(R Z6722 u95 95),Z1894,Z1894⟩,⟨(R u64 Z2895 64),(R Z7503 u95 95),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z450,(R Z4363 u124 124),Z450,Z450⟩,⟨(R u71 Z1167 71),(R Z5579 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6909,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3352,(R Z7739 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z652,(R Z4703 u124 124),Z652,Z652⟩,⟨Z1377,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1377,Z1377⟩,⟨(R u127 Z2443 127),Z7070,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z5044 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,⟨Z2735,Z7277,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5413 u124 124),Z1054,Z1054⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z7577,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,(R Z4431 u106 106),Z503,Z503⟩,⟨(R u84 Z1220 84),Z5626,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2102 57),Z6936,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,(R Z7781 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4749 u76 76) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨(R u57 Z2521 57),Z7107,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3821,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5245 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1787 u36 36),Z6450,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2770 u125 125),Z7332,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4223,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5470 u106 106) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z6823,Z1963,Z1963⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7612,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z554,(R Z4548 u124 124),Z554,Z554⟩,⟨(R u121 Z1276 121),(R (R Z5722 u107 107) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6983 u95 95),Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u71 Z733 71),(R Z4827 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6022,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7147,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z4835 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6050,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2605,Z7166,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5282 u107 107) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1797 100),(R Z6498 u95 95),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),(R Z7344 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4247 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨Z1972,Z6857,Z1972,Z1972⟩,⟨(R u126 Z3204 126),Z7637,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z568 u44 44),(R (R Z4580 u106 106) u120 120),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1288,(R Z5741 u124 124),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6994,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z799 112),(R (R Z4898 u76 76) u120 120),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1614,Z6142,Z1614,Z1614⟩,⟨Z2649,Z7222,Z2649,Z2649⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨(R u84 Z1007 84),Z5334,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6622,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2865 127),Z7451,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4307 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z5540 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6894,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,Z7692,Z3321,Z3321⟩⟩,⟨⟨Z631,Z4676,Z631,Z631⟩,⟨Z1347,(R (R Z5784 u106 106) u124 124),Z1347,Z1347⟩,⟨Z2401,Z7042,Z2401,Z2401⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z4988 u120 120),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z7252,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),(R Z4036 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R (R Z5387 u107 107) u120 120),Z1023,Z1023⟩,⟨Z1902,Z6732,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7520,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z461,(R Z4388 u107 107),Z461,Z461⟩,⟨Z1184,(R Z5606 u124 124),Z1184,Z1184⟩,⟨(R u112 Z2058 112),Z6918,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3372,Z7749,Z3372,Z3372⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4715 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1390 u95 95),(R Z5833 u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7076,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3793,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z5052 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1735 u36 36),Z6370,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7295,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4111 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5432,Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),Z6777,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7590,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,(R Z4459 u120 120),Z531,Z531⟩,⟨(R u57 Z1239 57),Z5639,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6953,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4788 u76 76),Z705,Z705⟩,⟨(R Z1419 u20 20),Z5974,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u121 Z2544 121),(R Z7119 u95 95),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,(R (R Z4857 u76 76) u124 124),Z769,Z769⟩,⟨Z1556,(R Z6066 u95 95),Z1556,Z1556⟩,⟨Z2611,Z7191,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R Z5300 u120 120),Z961,Z961⟩,⟨(R u100 Z1847 100),Z6526,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2825,Z7372,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4264,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1112,(R Z5496 u120 120),Z1112,Z1112⟩,⟨Z1976,Z6872,Z1976,Z1976⟩,⟨(R u127 Z3254 127),Z7645,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R (R Z4610 u107 107) u120 120),Z599,Z599⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5748 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,Z6999,Z2336,Z2336⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z4935 u124 124),Z811,Z811⟩,⟨(R u64 Z1626 64),Z6170,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2656,Z7228,Z2656,Z2656⟩⟩,⟨⟨Z289,(R Z3984 u76 76),Z289,Z289⟩,⟨(R u84 Z1011 84),Z5344,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1871,Z6650,Z1871,Z1871⟩,⟨(R Z2874 u120 120),Z7473,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R (R Z5556 u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6899,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7707,Z3326,Z3326⟩⟩,⟨⟨Z641,(R Z4686 u124 124),Z641,Z641⟩,⟨Z1359,(R Z5802 u107 107),Z1359,Z1359⟩,⟨(R (R Z2425 u48 48) u63 63),Z7051,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,(R Z5015 u106 106),Z881,Z881⟩,⟨(R u65 Z1700 65),Z6306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7262 u95 95),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4042 u76 76) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1038,(R Z5395 u124 124),Z1038,Z1038⟩,⟨Z1911,Z6743,Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7541,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4410 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1205 u20 20),(R (R Z5614 u106 106) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2071 112),Z6922,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3378,Z7757,Z3378,Z3378⟩⟩,⟨⟨Z679,(R (R Z4723 u120 120) u124 124),Z679,Z679⟩,⟨Z1394,(R Z5857 u120 120),Z1394,Z1394⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7084,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R Z5206 u124 124),Z907,Z907⟩,⟨(R u100 Z1750 100),Z6398,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2757,Z7308,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),(R Z4116 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,Z5438,Z1075,Z1075⟩,⟨Z1951,Z6785,Z1951,Z1951⟩,⟨(R u57 Z3020 57),Z7595,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4464 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 Z1250 57),(R Z5644 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6965,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3437,Z7831,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4797 u76 76) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1431 84),Z5990,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),Z7129,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u48 48),(R (R (R Z4873 u76 76) u107 107) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1575 u63 63),Z6106,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2620,Z7200,Z2620,Z2620⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u84 Z999 84),(R Z5308 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6542,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2838,Z7391,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z368 71),Z4292,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5503 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6886,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7655 u95 95),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4616 u107 107) u124 124),Z615,Z615⟩,⟨Z1328,(R (R Z5765 u106 106) u120 120),Z1328,Z1328⟩,⟨(R Z2346 u125 125),Z7016,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z4949 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6190,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2660,Z7235,Z2660,Z2660⟩⟩,⟨⟨Z294,(R Z3997 u76 76),Z294,Z294⟩,⟨(R u84 Z1015 84),(R Z5349 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1879,Z6686,Z1879,Z1879⟩,⟨(R u64 Z2886 64),(R Z7492 u95 95),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4360 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R Z5574 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6905,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3337,Z7718,Z3337,Z3337⟩⟩,⟨⟨Z649,(R Z4699 u120 120),Z649,Z649⟩,⟨Z1370,(R (R Z5809 u107 107) u124 124),Z1370,Z1370⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7057,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R (R Z5027 u107 107) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,Z6322,Z1706,Z1706⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7272,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z5409 u120 120),Z1049,Z1049⟩,⟨Z1921,Z6753,Z1921,Z1921⟩,⟨(R u121 Z2952 121),Z7568,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4415 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1210,(R Z5621 u107 107),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,(R Z7771 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z691,(R Z4738 u76 76),Z691,Z691⟩,⟨Z1400,(R Z5864 u124 124),Z1400,Z1400⟩,⟨(R u57 Z2512 57),Z7095,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3808,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5233 u124 124),Z917,Z917⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨(R Z2766 u125 125),(R Z7323 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4215 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R Z5461 u120 120),Z1082,Z1082⟩,⟨Z1957,Z6808,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7600 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z549,(R Z4544 u120 120),Z549,Z549⟩,⟨(R u121 Z1270 121),(R (R Z5650 u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),Z6980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R (R Z4811 u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z6006,Z1461,Z1461⟩,⟨Z2570,Z7134,Z2570,Z2570⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,(R (R Z4891 u76 76) u120 120),Z787,Z787⟩,⟨(R Z1579 u63 63),Z6122,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2635,Z7209,Z2635,Z2635⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨(R u84 Z1003 84),Z5321,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6566,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2851 u63 63),Z7439,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z387,(R Z4303 u120 120),Z387,Z387⟩,⟨(R Z1128 u94 94),(R Z5518 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6890,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7672,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z623,(R Z4640 u120 120),Z623,Z623⟩,⟨(R Z1339 u94 94),(R (R Z5777 u106 106) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2384 126),Z7037,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4976 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z7248 u95 95),Z2664,Z2664⟩⟩,⟨⟨Z298,(R (R Z4012 u76 76) u106 106),Z298,Z298⟩,⟨(R u84 Z1019 84),(R Z5371 u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1897,Z6723,Z1897,Z1897⟩,⟨(R u64 Z2896 64),Z7506,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z452,(R Z4364 u124 124),Z452,Z452⟩,⟨(R u71 Z1171 71),(R Z5582 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z6910,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3353,Z7742,Z3353,Z3353⟩⟩,⟨⟨Z653,(R Z4704 u124 124),Z653,Z653⟩,⟨Z1381,(R Z5825 u120 120),Z1381,Z1381⟩,⟨(R u112 (R u108 Z2481 108) 112),Z7071,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R Z5045 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6354,Z1729,Z1729⟩,⟨Z2738,Z7278,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),Z4092,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1056,(R (R Z5415 u120 120) u124 124),Z1056,Z1056⟩,⟨Z1925,Z6759,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z7578,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨Z1222,Z5628,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z6937 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7782 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4782 u76 76) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨(R u121 Z2535 121),Z7108,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3822,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z5265 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1788 u36 36),Z6454,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2771 u125 125),Z7333,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5471 u106 106) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1965,Z6828,Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z7617,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,(R Z4567 u106 106),Z557,Z557⟩,⟨(R u121 Z1277 121),(R (R Z5723 u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,Z3451⟩,⟨⟨(R u71 Z736 71),(R (R Z4829 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6026,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7152,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z754 u95 95),(R (R Z4836 u76 76) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6054,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2607,Z7176,Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5283 u107 107) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u107 107),Z6502,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),Z7347,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4248 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1106,(R Z5485 u120 120),Z1106,Z1106⟩,⟨Z1973,Z6858,Z1973,Z1973⟩,⟨(R u126 Z3205 126),Z7638,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z569 u44 44),(R (R Z4582 u106 106) u124 124),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5744 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6995,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u112 Z800 112),(R (R Z4899 u76 76) u124 124),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u64 Z1615 64),Z6150,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2651,Z7224,Z2651,Z2651⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨(R u84 Z1008 84),(R Z5337 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1863 100),Z6630,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2866 127),Z7463,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R Z5548 u106 106) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z6895,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z7698 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4682 u120 120),Z632,Z632⟩,⟨Z1349,(R (R (R Z5786 u106 106) u120 120) u124 124),Z1349,Z1349⟩,⟨Z2412,Z7043,Z2412,Z2412⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z4989 u124 124),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z7254,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4038 u76 76) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1025,(R (R Z5388 u107 107) u124 124),Z1025,Z1025⟩,⟨Z1903,Z6733,Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z7524,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,Z4392,Z462,Z462⟩,⟨Z1197,(R (R Z5608 u106 106) u107 107),Z1197,Z1197⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6919,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3373,Z7751,Z3373,Z3373⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4716 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1391,(R (R Z5835 u120 120) u124 124),Z1391,Z1391⟩,⟨(R u112 Z2489 112),Z7077,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5054 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1736 u36 36),Z6374,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2748,Z7296,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z329 71),(R Z4112 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R Z5434 u107 107),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),Z6779,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7591,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4460 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5640 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6957,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3428,Z7820,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1421,Z5978,Z1421,Z1421⟩,⟨(R u121 Z2547 121),Z7120,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,(R (R Z4862 u76 76) u106 106),Z770,Z770⟩,⟨Z1558,Z6082,Z1558,Z1558⟩,⟨Z2612,Z7192,Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R Z5301 u124 124),Z969,Z969⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6530,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2826,Z7377,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),Z4272,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R Z5497 u124 124),Z1114,Z1114⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7647,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4612 u107 107) u120 120),Z602,Z602⟩,⟨Z1316,(R (R Z5750 u120 120) u124 124),Z1316,Z1316⟩,⟨(R Z2342 u125 125),(R Z7002 u95 95),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4937,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,Z6174,Z1649,Z1649⟩,⟨Z2657,Z7231,Z2657,Z2657⟩⟩,⟨⟨Z291,(R Z3988 u76 76),Z291,Z291⟩,⟨(R u84 Z1012 84),Z5346,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1873,Z6654,Z1873,Z1873⟩,⟨(R u64 Z2883 64),Z7474,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R (R Z5557 u107 107) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,Z7712,Z3327,Z3327⟩⟩,⟨⟨Z644,(R Z4687 u124 124),Z644,Z644⟩,⟨Z1364,(R (R Z5804 u107 107) u120 120),Z1364,Z1364⟩,⟨(R u112 Z2429 112),Z7052,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R (R Z5018 u106 106) u120 120),Z882,Z882⟩,⟨(R u65 Z1701 65),Z6310,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7263 u95 95),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4044 u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1041,Z5403,Z1041,Z1041⟩,⟨Z1914,Z6746,Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7546,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4411 u120 120),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1207 u20 20),(R (R Z5615 u106 106) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6924,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3380,Z7760,Z3380,Z3380⟩⟩,⟨⟨Z680,(R (R Z4724 u120 120) u124 124),Z680,Z680⟩,⟨Z1395,(R Z5858 u124 124),Z1395,Z1395⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z7086 u95 95),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5219 u120 120),Z908,Z908⟩,⟨(R u100 Z1754 100),Z6406,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2758,Z7309,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),Z4192,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z5439,Z1076,Z1076⟩,⟨Z1952,Z6788,Z1952,Z1952⟩,⟨(R u57 Z3021 57),Z7596,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4541 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1251 57),(R Z5645 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2200,Z6971,Z2200,Z2200⟩,⟨Z3439,Z7832,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),(R Z4800 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5994 u95 95),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2556,Z7130,Z2556,Z2556⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z782 u48 48),(R (R (R Z4874 u76 76) u107 107) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1576 u63 63),Z6110,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2623,Z7203,Z2623,Z2623⟩⟩,⟨⟨Z262,Z3860,Z262,Z262⟩,⟨(R u84 Z1000 84),(R (R Z5310 u120 120) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6550,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2846 u63 63),Z7413,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4296,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),(R Z5504 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z6887,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7662,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z618,Z4627,Z618,Z618⟩,⟨(R Z1336 u94 94),(R (R Z5766 u106 106) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2347 u125 125),Z7020,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4950 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6194,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2661,(R Z7239 u95 95),Z2661,Z2661⟩⟩,⟨⟨Z295,(R Z3999 u76 76),Z295,Z295⟩,⟨(R u84 Z1016 84),(R Z5350 u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1882,Z6710,Z1882,Z1882⟩,⟨(R u64 Z2887 64),Z7496,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z436,(R Z4361 u124 124),Z436,Z436⟩,⟨(R u71 Z1161 71),(R Z5575 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6906,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3339,(R Z7734 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z650,(R Z4700 u120 120),Z650,Z650⟩,⟨Z1375,(R (R Z5811 u107 107) u120 120),Z1375,Z1375⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7058,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),(R Z5033 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7273,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4083 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,(R Z5410 u124 124),Z1051,Z1051⟩,⟨Z1922,Z6754,Z1922,Z1922⟩,⟨(R u121 Z2953 121),(R Z7569 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4416 u124 124),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u84 Z1213 84),(R (R Z5622 u107 107) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z6931,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z7776 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z693,(R Z4745 u76 76),Z693,Z693⟩,⟨Z1401,(R (R Z5866 u120 120) u124 124),Z1401,Z1401⟩,⟨(R u57 Z2516 57),Z7097,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3585⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3809,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),Z5243,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z6430,Z1779,Z1779⟩,⟨(R Z2767 u125 125),Z7326,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4216 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R Z5462 u124 124),Z1088,Z1088⟩,⟨Z1959,(R Z6820 u95 95),Z1959,Z1959⟩,⟨(R u57 Z3034 57),(R Z7602 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,(R Z4546 u124 124),Z551,Z551⟩,⟨(R u121 Z1271 121),(R (R Z5714 u106 106) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),Z6981,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3446⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,Z6010,Z1464,Z1464⟩,⟨Z2576,Z7135,Z2576,Z2576⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z788 112),(R (R Z4892 u76 76) u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨Z2644,Z7210,Z2644,Z2644⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨(R u84 Z1004 84),Z5322,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6582 u95 95),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2862 127),Z7443,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4304 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R Z5519 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6891,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4642 u124 124),Z625,Z625⟩,⟨(R Z1340 u94 94),(R (R Z5780 u106 106) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7038,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4977 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6214,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7249,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),(R Z4020 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1020 84),(R Z5376 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1898,Z6725,Z1898,Z1898⟩,⟨Z2897,Z7510,Z2897,Z2897⟩⟩,⟨⟨Z453,Z4372,Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5584 u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6911,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3355,Z7743,Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4711 u120 120),Z654,Z654⟩,⟨Z1387,(R Z5826 u124 124),Z1387,Z1387⟩,⟨(R u112 Z2482 112),Z7072,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R Z5048 u120 120),Z897,Z897⟩,⟨Z1730,Z6358,Z1730,Z1730⟩,⟨(R (R Z2740 u54 54) u61 61),Z7280,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4100,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1058,Z5425,Z1058,Z1058⟩,⟨Z1928,Z6762,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7583,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,Z4456,Z515,Z515⟩,⟨(R u84 Z1225 84),(R Z5629 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6938,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,Z7797,Z3415,Z3415⟩⟩,⟨⟨(R Z702 u94 94),(R Z4784 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1410,Z5962,Z1410,Z1410⟩,⟨(R u121 Z2538 121),(R Z7109 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3823,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z943,(R Z5266 u124 124),Z943,Z943⟩,⟨(R Z1790 u36 36),Z6474,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2803 126),(R Z7334 u95 95),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4243 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5476 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,Z6846,Z1966,Z1966⟩,⟨(R u64 Z3076 64),Z7618,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z558,(R Z4575 u106 106),Z558,Z558⟩,⟨(R u121 Z1279 121),(R Z5730 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,Z6987,Z2313,Z2313⟩,Z3452⟩,⟨⟨(R u71 Z740 71),(R Z4832 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨(R (R Z2586 u54 54) u58 58),Z7153,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37281 ok37281)
