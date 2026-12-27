import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s20767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449837458353291292) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 1103492972534120516) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119860459299010) (lf 3162391)) (node (node (lf 81000833945388945089052676) (lf 864785693300752428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 6272631660065350516762) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232641372183) (lf 3227975)) (node (node (lf 14295408773) (lf 1116992771199942710) (lf 14295408773) (lf 14295408773)) (lf 31339772813353) (lf 1802400) (lf 3408249)) (node (node (lf 1302559) (lf 1117018059967348836) (lf 1302559) (lf 1302559)) (lf 106115691323553) (lf 1728691) (lf 954868683179196480))) (node (node (node (lf 1335431) (lf 954857684640038952) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 7453250292487068925960) (lf 26940786663461) (lf 26940786663461)) (lf 121509793800333) (lf 3178785)) (node (node (lf 253963) (lf 864793387331960884) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 8560036937906308562980) (lf 106114751766673) (lf 106114751766673)) (lf 1794139) (lf 3391829)) (node (node (lf 12416376981) (lf 9150503900445091135552) (lf 12416376981) (lf 12416376981)) (lf 1414164371814629418) (lf 125909316706469) (lf 981870486713761803)) (node (node (lf 12819095707) (lf 1103483073171226636) (lf 12819095707) (lf 12819095707)) (lf 15235326147) (lf 2023607) (lf 1026937269984591883))) (node (node (node (lf 4630814725) (lf 963872580610506792) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 7453151215494289850380) (lf 31339370061833) (lf 31339370061833)) (lf 184723389923344) (lf 3506477)) (node (node (lf 3288473609) (lf 1117010363385823284) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869908) (lf 8191183122324250886182) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 999920078253801626) (lf 3162463)) (node (node (lf 50031738707987) (lf 1026926275002662976) (lf 50031738707987) (lf 50031738707987)) (lf 12685107373) (lf 1908965) (lf 136347495235595)) (node (node (lf 1319069) (lf 1103492969312894996) (lf 1319069) (lf 1319069)) (lf 14295867589) (lf 134156258083004) (lf 136347495743495))) (node (node (node (lf 1237127) (lf 136347495776296) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 7453340366678639755276) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3506491)) (node (node (lf 10134659219) (lf 864791190858891318) (lf 10134659219) (lf 10134659219)) (lf 135802102669479) (lf 1576312102153994270) (lf 3359083)) (node (node (lf 18143888236557) (lf 9150566961834990714964) (lf 18143888236557) (lf 18143888236557)) (lf 106115691372703) (lf 15906709681) (lf 125351036878859)) (node (node (lf 15235063971) (lf 134700912476192) (lf 15235063971) (lf 15235063971)) (lf 13356277897) (lf 3293449) (lf 954848888547082268)))) (node (node (node (node (lf 548869) (lf 954848889755303964) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 5460866824533992112136) (lf 1368103) (lf 1368103)) (lf 1679437) (lf 3293463)) (node (node (lf 95118293082253) (lf 954857686116761644) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 6494019610548032061466) (lf 3288719403) (lf 3288719403)) (lf 122609976533143) (lf 3195211)) (node (node (lf 10256777044238822162438) (lf 7822338323837052616762) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 66524279136297) (lf 7181492323) (lf 3219847)) (node (node (lf 6375612447) (lf 1103464381204840456) (lf 6375612447) (lf 6375612447)) (lf 869299194305118368) (lf 2007253) (lf 1026926277217255488))) (node (node (node (lf 1597603) (lf 100059182432296) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 8560117987306438590472) (lf 31339370061863) (lf 31339370061863)) (lf 1062962225558880396) (lf 3326241)) (node (node (lf 647215) (lf 963875879145439284) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 8560081973902582349860) (lf 105564995944592) (lf 105564995944592)) (lf 1558297154224275482) (lf 3539285)) (node (node (lf 10805747849) (lf 954868680964603968) (lf 10805747849) (lf 10805747849)) (lf 105016045559963) (lf 9003056068993060733092) (lf 94560953106443)) (node (node (lf 14966841503) (lf 134699570298892) (lf 14966841503) (lf 14966841503)) (lf 14161633475) (lf 66527500640313) (lf 1117009263874179083))) (node (node (node (lf 13221568645) (lf 981890277923356712) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8559955859918876213260) (lf 1400875) (lf 1400875)) (lf 6107603027) (lf 3375413)) (node (node (lf 5436219409) (lf 1117018059967332404) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 7453277332776530870314) (lf 34638441930791) (lf 34638441930791)) (lf 14832853197) (lf 3318163)) (node (node (lf 120407194837147) (lf 1116998268758048832) (lf 120407194837147) (lf 120407194837147)) (lf 12684992669) (lf 199018786078762) (lf 918828887084204043)) (node (node (lf 12953329809) (lf 1103472078725873686) (lf 12953329809) (lf 12953329809)) (lf 14295801989) (lf 1827007) (lf 85765396955164))) (node (node (node (lf 9740061023700435124228) (lf 94564845518892) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510458404) (lf 6125039689778361270292) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1531270608053633044) (lf 3277119)) (node (node (lf 10403111059) (lf 918834386655871030) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 1827031) (lf 3506539)) (node (node (lf 1279039888305635340) (lf 1117009263874326612) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 12819325111) (lf 811091) (lf 136347495333899)) (node (node (lf 12013887651) (lf 1103489671851704356) (lf 12013887651) (lf 12013887651)) (lf 127556637982856) (lf 3244301) (lf 7527091322972686172188)))) (node (node (node (node (lf 286739) (lf 9150566931048665137180) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 6493992579054663139336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535388872717) (lf 3244315)) (node (node (lf 774704907479523460) (lf 9150566939844758159404) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243499) (lf 7453232291282698944544) (lf 4228243499) (lf 4228243499)) (lf 1108007568553951382) (lf 3490125)) (node (node (lf 14429642899) (lf 9150611983537613340730) (lf 14429642899) (lf 14429642899)) (lf 66524816023593) (lf 1876069) (lf 85770966990876)) (node (node (lf 4228112407) (lf 134699301928968) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 8121147447) (lf 105560230330379))) (node (node (node (lf 1409359877) (lf 117653515960360) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 6051198665889813790732) (lf 57728185999399) (lf 57728185999399)) (lf 5436465227) (lf 3260711)) (node (node (lf 1302663) (lf 105560230330420) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 7453277330577507614758) (lf 3959873587) (lf 3959873587)) (lf 122610379350219) (lf 3277145)) (node (node (lf 87970997764232) (lf 8412679173491640680512) (lf 87970997764232) (lf 87970997764232)) (lf 105015911211163) (lf 56631493189671) (lf 105562176487464)) (node (node (lf 1297071879269629968) (lf 1103466581033435156) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 11953868503918561476612) (lf 1121531563521933496) (lf 119853613269003))) (node (node (node (lf 11074183301) (lf 1116998268757737512) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 6125057699778824273932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430150867) (lf 3506485)) (node (node (lf 10805715081) (lf 7084387493895012302902) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 855785090176237624) (lf 34638307581975) (lf 34638307581975)) (lf 1810589) (lf 3391845)) (node (node (lf 120409073868947) (lf 9150548943038434689100) (lf 120409073868947) (lf 120409073868947)) (lf 34638576148527) (lf 1941733) (lf 1116987273641295883)) (node (node (lf 2617548835) (lf 1103489671180615706) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 3195139) (lf 7084324429206577840156))) (node (node (node (lf 106507) (lf 7896026213243641315372) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 6789149499130388987926) (lf 97318390292621) (lf 97318390292621)) (lf 1098999269653364884) (lf 3547567)) (node (node (lf 14161240211) (lf 963870382929657910) (lf 14161240211) (lf 14161240211)) (lf 7010591510958326464662) (lf 122610245099679) (lf 3359091)) (node (node (lf 88521223397517) (lf 1026938369630568534) (lf 88521223397517) (lf 88521223397517)) (lf 1581121) (lf 2023669) (lf 981884780365135883)) (node (node (lf 55528357437477) (lf 1103503965503078436) (lf 55528357437477) (lf 55528357437477)) (lf 1663051) (lf 3211535) (lf 7084387479601361141788)))) (node (node (node (node (lf 1204357) (lf 1116978477548748828) (lf 1204357) (lf 1204357)) (node (lf 11208507526) (lf 6494001586253917896712) (lf 11208507526) (lf 11208507526)) (lf 121509793849541) (lf 3440925)) (node (node (lf 918828892453707908) (lf 1116987273641803820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 87966836457504) (lf 35737416605737) (lf 35737416605737)) (lf 66526426882133) (lf 3244369)) (node (node (lf 118209782145171) (lf 7896125303430559924288) (lf 118209782145171) (lf 118209782145171)) (lf 16711688377) (lf 1603338648727339044) (lf 819740897712504843)) (node (node (lf 10805829783) (lf 1103466580496564236) (lf 10805829783) (lf 10805829783)) (lf 6644359235) (lf 2040055) (lf 112157300195339))) (node (node (node (lf 2483134469) (lf 136347495333928) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 6789068428839538032652) (lf 57727649128485) (lf 57727649128485)) (lf 6375989323) (lf 3309867)) (node (node (lf 2214731789) (lf 116555346772020) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7305739406784581795878) (lf 12550824099) (lf 12550824099)) (lf 122610245066907) (lf 3440987)) (node (node (lf 101165808386184) (lf 8412697187890150195264) (lf 101165808386184) (lf 101165808386184)) (lf 855787295844155546) (lf 57731273498665) (lf 117656804573224)) (node (node (lf 1319071) (lf 1103483073708097556) (lf 1319071) (lf 1319071)) (lf 14295802051) (lf 2007229) (lf 125351439925259))) (node (node (node (lf 188423) (lf 1117012562409111592) (lf 188423) (lf 188423)) (node (lf 12483657899) (lf 7453232280287582666764) (lf 12483657899) (lf 12483657899)) (lf 14430134467) (lf 3277113)) (node (node (lf 1204243) (lf 7527136373262611120182) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 1826911) (lf 3539301)) (node (node (lf 981886983818403986) (lf 112157300408396) (lf 981886983818403986) (lf 981886983818403986)) (lf 11732417495893667069982) (lf 15906676909) (lf 105557411659787)) (node (node (lf 2886000675) (lf 1103472079396962336) (lf 2886000675) (lf 2886000675)) (lf 12027736550504854511622) (lf 3178761) (lf 774704904660156444))) (node (node (node (lf 1155085) (lf 7822284272944942678060) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 828744800714293270) (lf 103915460010125) (lf 103915460010125)) (lf 48934106587207) (lf 3260741)) (node (node (lf 10182981046450943836164) (lf 9150566945342316298294) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9076653869361651826838) (lf 1818844) (lf 3506547)) (node (node (lf 121506840682637) (lf 1117010363385987158) (lf 121506840682637) (lf 121506840682637)) (lf 4362592289) (lf 2023635) (lf 864793387331960843)) (node (node (lf 125905692565667) (lf 1103492971728814136) (lf 125905692565667) (lf 125905692565667)) (lf 58829979639883) (lf 3326223) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 90117) (lf 918820093004709916) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 134703328395332) (lf 125355399856260) (lf 125355399856260)) (lf 13691871426) (lf 3211543)) (node (node (lf 81000834017446539126980612) (lf 864785693569187884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 7453223280784909303834) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122609976631495) (lf 3260743)) (node (node (lf 954848892909928580) (lf 7822284280641524072506) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524279136309) (lf 1859683) (lf 3449251)) (node (node (lf 2214846491) (lf 1117018059967381604) (lf 2214846491) (lf 2214846491)) (lf 106115557171377) (lf 1108019663920054450) (lf 954868679756480523))) (node (node (node (lf 1597575) (lf 963864884028997672) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 6789194527430081380360) (lf 31338833174565) (lf 31338833174565)) (lf 130305886822541) (lf 3211553)) (node (node (lf 385035) (lf 1116994970222805044) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 7453250307880231714852) (lf 12953460909) (lf 12953460909)) (lf 52232909840411) (lf 3424597)) (node (node (lf 10805764233) (lf 7896161332227578953792) (lf 10805764233) (lf 10805764233)) (lf 1414164371814629402) (lf 128108474179749) (lf 1026906483658555403)) (node (node (lf 14966579355) (lf 1103486371706159116) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 16577650871) (lf 116555078336523))) (node (node (node (lf 9463472261) (lf 918839882200645672) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 666609716033650700) (lf 57728186064937) (lf 57728186064937)) (lf 184723389906960) (lf 3522861)) (node (node (lf 5435957257) (lf 119853881704500) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 8560118003799113007142) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 990912328639266970) (lf 3211615)) (node (node (lf 85231410240267290920763402) (lf 1026926275271098432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685107357) (lf 16712016101) (lf 94561490010123)) (node (node (lf 106113677893777) (lf 134700107169812) (lf 106113677893777) (lf 106113677893777)) (lf 15369609413) (lf 2023647) (lf 136348502524006))) (node (node (node (lf 1368199) (lf 864785690750517292) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 855760900383555596) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3522875)) (node (node (lf 10403094675) (lf 864791191127326774) (lf 10403094675) (lf 10403094675)) (lf 135802102669463) (lf 14967070935) (lf 3391851)) (node (node (lf 15944730714125) (lf 1026937270387376212) (lf 15944730714125) (lf 15944730714125)) (lf 12953575607) (lf 15839592624) (lf 9060565044)) (node (node (lf 11476983971) (lf 1103473179177041956) (lf 11476983971) (lf 11476983971)) (lf 15637995657) (lf 3326217) (lf 85769020932124)))) (node (node (node (node (lf 155659) (lf 954848890023739420) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 6789077433839769534472) (lf 56628003282983) (lf 56628003282983)) (lf 44535388921925) (lf 3326231)) (node (node (lf 112711552868493) (lf 9150539918246993887276) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 7453250302382673575962) (lf 3288719399) (lf 3288719399)) (lf 135804116066455) (lf 3375437)) (node (node (lf 10256777044239291965446) (lf 9150503897146556252218) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 35737953542185) (lf 15369789635) (lf 3416479)) (node (node (lf 2080595991) (lf 1103469878763061256) (lf 2080595991) (lf 2080595991)) (lf 869299194305052832) (lf 2023543) (lf 1026926274868150283))) (node (node (node (lf 873787397950718084) (lf 105557411659816) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 5534689831825006821388) (lf 26940786663433) (lf 26940786663433)) (lf 1062970472097464460) (lf 3195173)) (node (node (lf 81605370723245044590002182) (lf 981890277923356724) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 8560118002699601379364) (lf 1466419) (lf 1466419)) (lf 1558297154224209946) (lf 3178841)) (node (node (lf 12416458901) (lf 954868681233039424) (lf 12416458901) (lf 12416458901)) (lf 103916399583387) (lf 9003074083391570215076) (lf 9060122664)) (node (node (lf 1318945) (lf 1103503963892465676) (lf 1318945) (lf 1318945)) (lf 15235375299) (lf 13872496543862660726840) (lf 117654589980683))) (node (node (node (lf 10000375941) (lf 1026926274868150312) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 6125012663782550487052) (lf 32438747504683) (lf 32438747504683)) (lf 6107619411) (lf 3391797)) (node (node (lf 9731940489) (lf 7114375220) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930775) (lf 8560199070791429079082) (lf 34638441930775) (lf 34638441930775)) (lf 14832853149) (lf 3342687)) (node (node (lf 120409073885339) (lf 1116998268758081600) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 199018785882154) (lf 1026915279751708683)) (node (node (lf 1319057) (lf 1103483073842315286) (lf 1319057) (lf 1319057)) (lf 15369543813) (lf 16510599358) (lf 864776894657396764))) (node (node (node (lf 1188959098322862084) (lf 94565113954348) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351104630041640972) (lf 6789149498030877360148) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1531272257522401300) (lf 3309887)) (node (node (lf 12013723795) (lf 9150503894947532996662) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 14967038111) (lf 3539307)) (node (node (lf 1279038238836817932) (lf 1117009263874359380) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12819325087) (lf 811059) (lf 864791193073483830)) (node (node (lf 15235113123) (lf 1103490771363348516) (lf 15235113123) (lf 15235113123)) (lf 127556637982856) (lf 3260685) (lf 7822239228152575868956)))) (node (node (node (node (lf 548883) (lf 1026906484061798428) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 6789140484234552836104) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1495239061920104516) (lf 3277083)) (node (node (lf 918820095555379332) (lf 1026915279886385196) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228243495) (lf 747685504442744864) (lf 4228243495) (lf 4228243495)) (lf 1108003719927611542) (lf 3539277)) (node (node (lf 12282224791) (lf 1116994970223165498) (lf 12282224791) (lf 12282224791)) (lf 11511056563710617616424) (lf 57731139264581) (lf 85764591550475)) (node (node (lf 6375596055) (lf 1103503963624030216) (lf 6375596055) (lf 6375596055)) (lf 4765294659) (lf 7986798679) (lf 1116998269764829248))) (node (node (node (lf 2483101701) (lf 119852807651368) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 6124985642184786214924) (lf 57727112241161) (lf 57727112241161)) (lf 5436465223) (lf 3309863)) (node (node (lf 10604380294) (lf 1116998268757737524) (lf 10604380294) (lf 10604380294)) (node (lf 12550856883) (lf 8560081975002093977638) (lf 12550856883) (lf 12550856883)) (lf 122610379350171) (lf 3342681)) (node (node (lf 101165808402580) (lf 963875880219361344) (lf 101165808402580) (lf 101165808402580)) (lf 102816351084699) (lf 13208400238713586335782) (lf 105557411561483)) (node (node (lf 106113677910173) (lf 1103472078591655956) (lf 106113677910173) (lf 106113677910173)) (lf 11953940561512599404548) (lf 136905574121656) (lf 119853881704459))) (node (node (node (lf 13221666949) (lf 1117004865827602472) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 6272631652368769122316) (lf 102815948431523) (lf 102815948431523)) (lf 14698586323) (lf 3522869)) (node (node (lf 11879456905) (lf 7527109351664846848054) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161703) (lf 1044936275599753272) (lf 65425170161703) (lf 65425170161703)) (lf 14832804045) (lf 3424613)) (node (node (lf 837756402579759250) (lf 9150566957436944203852) (lf 837756402579759250) (lf 837756402579759250)) (lf 96111964126363120197550110) (lf 1941709) (lf 100059182432267)) (node (node (lf 2885984291) (lf 1103490770692259866) (lf 2885984291) (lf 2885984291)) (lf 56630687883331) (lf 3285391) (lf 7527046286976412385308))) (node (node (node (lf 221195) (lf 8412535047308448284716) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 7010591492808599076886) (lf 95119232770189) (lf 95119232770189)) (lf 1098995421161226388) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 9150548930943806783542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925158) (lf 14967070879) (lf 3391859)) (node (node (lf 86322065875085) (lf 9150611998930776129622) (lf 86322065875085) (lf 86322065875085)) (lf 35738356228145) (lf 2007251) (lf 100064618692662)) (node (node (lf 55528894308389) (lf 1103483074916057126) (lf 55528894308389) (lf 55528894308389)) (lf 50033081294923) (lf 3244303) (lf 7527109337371195686940)))) (node (node (node (node (lf 1335429) (lf 1116978477548781596) (lf 1335429) (lf 1335429)) (node (lf 100066766635142) (lf 6789149491433807593480) (lf 100066766635142) (lf 100066766635142)) (lf 112713566560397) (lf 3473693)) (node (node (lf 139275) (lf 864791188308672564) (lf 139275) (lf 139275)) (node (lf 91880723694654925561987088) (lf 6494001601647080685604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 189121973370964) (lf 3260753)) (node (node (lf 7896026205551422750854) (lf 8412634137495366893632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136352328261814) (lf 13134550210374361710628) (lf 837755296490422283)) (node (node (lf 12819112095) (lf 1103469879031496716) (lf 12819112095) (lf 12819112095)) (lf 13356277955) (lf 16712130775) (lf 1117004865827602439))) (node (node (node (lf 4630618117) (lf 864791188308672552) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 7010429357724455305228) (lf 31338833158153) (lf 31338833158153)) (lf 6375989319) (lf 3375405)) (node (node (lf 3288473613) (lf 1117009263874179124) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7453313359374526644262) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3473755)) (node (node (lf 1269787) (lf 981890278728876096) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 66527500754985) (lf 125351036780555)) (node (node (lf 12953329823) (lf 1103486372243030036) (lf 12953329823) (lf 12953329823)) (lf 15369543875) (lf 1941725) (lf 1117018060974129252))) (node (node (node (lf 319495) (lf 125351171489832) (lf 319495) (lf 319495)) (node (lf 102266125508770) (lf 7453250294686092181516) (lf 102266125508770) (lf 102266125508770)) (lf 14430134419) (lf 3359035)) (node (node (lf 1543675923) (lf 7822284278442500816950) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 1576312102422495310) (lf 3359079)) (node (node (lf 981886983952621714) (lf 1117004865827815500) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732412989545260630046) (lf 15906480301) (lf 112155286732811)) (node (node (lf 11208532131) (lf 1103483074513403936) (lf 11208532131) (lf 11208532131)) (lf 14430036163) (lf 3211529) (lf 774704904928591900))) (node (node (node (lf 42334217674757) (lf 7896071249239915102252) (lf 42334217674757) (lf 42334217674757)) (node (lf 130303739076749) (lf 7305766419586253045782) (lf 130303739076749) (lf 130303739076749)) (lf 52232775721031) (lf 3342661)) (node (node (lf 10182981059645083369476) (lf 1026920777712959542) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 9076653868811560468630) (lf 14899970208) (lf 3539315)) (node (node (lf 8117414157133615939732) (lf 9150612001129799385178) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362477601) (lf 2023603) (lf 981886979388424203)) (node (node (lf 125905692565637) (lf 134702523088952) (lf 125905692565637) (lf 125905692565637)) (lf 99739700883462732043010058) (lf 3178773) (lf 7896071240443822080028))))) (node (node (node (node (node (lf 155653) (lf 9150503880653881835548) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 134703731048522) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14631403723) (lf 3227927)) (node (node (lf 81000834017453136398098442) (lf 9150449846254446313516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 6789149501329412243482) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 118211661586583) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 8043645209526441345082) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35737953558569) (lf 6913040483) (lf 3539321)) (node (node (lf 2214846487) (lf 136347495776358) (lf 2214846487) (lf 2214846487)) (lf 106115288670369) (lf 2040053) (lf 963875882433953856))) (node (node (node (lf 1335443) (lf 1026915279751708712) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 7453277314084833198088) (lf 22542605918217) (lf 22542605918217)) (lf 1062970472097464516) (lf 3244321)) (node (node (lf 385055) (lf 918839882200645684) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 6789194542823244169252) (lf 11879686289) (lf 11879686289)) (lf 50033349713947) (lf 3473749)) (node (node (lf 12416458903) (lf 8043735284817523802176) (lf 12416458903) (lf 12416458903)) (lf 1414162721943142426) (lf 9003074085041039229124) (lf 1116978478555529244)) (node (node (lf 12819095703) (lf 1103489670241091596) (lf 12819095703) (lf 12819095703)) (lf 14161600707) (lf 2039929) (lf 116555346771979))) (node (node (node (lf 10000343173) (lf 954868679756480552) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 666609716570521612) (lf 57727649128457) (lf 57727649128457)) (lf 1728595) (lf 3244337)) (node (node (lf 3288604689) (lf 1117012562409111604) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112755220) (lf 7305766428382346068006) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1810651) (lf 3244383)) (node (node (lf 85232590831888008332066826) (lf 9150611986836148224064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953559213) (lf 2040041) (lf 819749693805658123)) (node (node (lf 10805813393) (lf 134700107235348) (lf 10805813393) (lf 10805813393)) (lf 13758931077) (lf 2023615) (lf 136347495776263))) (node (node (node (lf 1630343) (lf 918828887084269612) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8560199054298754662412) (lf 26941055082509) (lf 26941055082509)) (lf 1531272257522516036) (lf 3162431)) (node (node (lf 12013707411) (lf 9150449851752004452406) (lf 12013707411) (lf 12013707411)) (lf 105015642841255) (lf 1827035) (lf 3441003)) (node (node (lf 18143888187405) (lf 9150611997831264501844) (lf 18143888187405) (lf 18143888187405)) (lf 12953575583) (lf 974931) (lf 7113965579)) (node (node (lf 12013854883) (lf 1103475378200330276) (lf 12013854883) (lf 12013854883)) (lf 15637979273) (lf 3178765) (lf 1116978477548339228)))) (node (node (node (node (lf 286731) (lf 9150539909450900865052) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 6272586614173472079880) (lf 56628540153895) (lf 56628540153895)) (lf 44535388921869) (lf 3162395)) (node (node (lf 112711552835717) (lf 963864885103083564) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 7453277323980437848090) (lf 4228259887) (lf 4228259887)) (lf 1108007568553951430) (lf 3440973)) (node (node (lf 84023517546408279781031942) (lf 9150548933142830039098) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023605) (lf 15369789603) (lf 3383707)) (node (node (lf 4228112411) (lf 1103483072902791176) (lf 4228112411) (lf 4228112411)) (lf 869299194036617376) (lf 8121147495) (lf 105562176798784))) (node (node (node (lf 1089541) (lf 112155286732840) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 5682263784414951669772) (lf 57727649128487) (lf 57727649128487)) (lf 8707854107422429315212) (lf 3162407)) (node (node (lf 1187975) (lf 1026926274868150324) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 6789167522324991524902) (lf 3691421747) (lf 3691421747)) (lf 1558295504352788506) (lf 3211609)) (node (node (lf 12416360585) (lf 9150539929242110165056) (lf 12416360585) (lf 12416360585)) (lf 105015911276715) (lf 9003074085041038983332) (lf 3489988619)) (node (node (lf 10625612834976808796176) (lf 1103509461450686476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1613893) (lf 136905708437736) (lf 1117010364392734806))) (node (node (node (lf 11074117765) (lf 105559961894952) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 6272586616372495335436) (lf 32438613270563) (lf 32438613270563)) (lf 6107586627) (lf 3424565)) (node (node (lf 10805715085) (lf 136347495743540) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 8560118009296671146032) (lf 31339772698647) (lf 31339772698647)) (lf 1810645) (lf 3514795)) (node (node (lf 102815008776339) (lf 954875278302806092) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244535) (lf 1630361895557480490) (lf 94565113888779)) (node (node (lf 1581217) (lf 1103469879971020826) (lf 1581217) (lf 1581217)) (lf 125908377247941) (lf 991297) (lf 1116978477548240924))) (node (node (node (lf 1188972292932182022) (lf 1116987273641361452) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1351106279510409228) (lf 7453232284685629177876) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 121510330671253) (lf 3350935)) (node (node (lf 14161207443) (lf 954863183674900534) (lf 14161207443) (lf 14161207443)) (lf 135802505322663) (lf 1826975) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 981902373356781654) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 12819292319) (lf 679987) (lf 864791188308672523)) (node (node (lf 1351717) (lf 1103492970386636836) (lf 1351717) (lf 1351717)) (lf 15570878600) (lf 3326221) (lf 819740901202378780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611967044938924060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7453223270889304653832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1495239061920104460) (lf 3326235)) (node (node (lf 918828891648401540) (lf 9150611975841031946284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 7453250305681208459296) (lf 1450033) (lf 1450033)) (lf 1108007568553853078) (lf 3178833)) (node (node (lf 14429905047) (lf 1116994970223198266) (lf 14429905047) (lf 14429905047)) (lf 12953526455) (lf 57731139018789) (lf 774704900767711243)) (node (node (lf 6375858207) (lf 1103463281961631756) (lf 6375858207) (lf 6375858207)) (lf 5033730115) (lf 7986798647) (lf 1116998268757737483))) (node (node (node (lf 4630585349) (lf 125351036878888) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 6272559594774731063308) (lf 31339370061861) (lf 31339370061861)) (lf 6376005711) (lf 3195179)) (node (node (lf 1187857) (lf 112157300195380) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7010591501604692099110) (lf 12282388643) (lf 12282388643)) (lf 121510733373595) (lf 3359067)) (node (node (lf 101165137297544) (lf 963875880487796800) (lf 101165137297544) (lf 101165137297544)) (lf 855787295844221098) (lf 1908841) (lf 116557292929064)) (node (node (lf 10805829789) (lf 1103473178103300116) (lf 10805829789) (lf 10805829789)) (lf 11953940565911115702276) (lf 2007277) (lf 1117012563415990362))) (node (node (node (lf 13221798021) (lf 1117009263874179112) (lf 13221798021) (lf 13221798021)) (node (lf 102266125508770) (lf 7453223273088327909388) (lf 102266125508770) (lf 102266125508770)) (lf 14295916739) (lf 3359031)) (node (node (lf 11879587985) (lf 837769593363054646) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 909831583702794302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832803997) (lf 3457381)) (node (node (lf 981871590655615122) (lf 1026932872072429644) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732417495893935570990) (lf 1941677) (lf 102258474123275)) (node (node (lf 3422855203) (lf 134700509823002) (lf 3422855203) (lf 3422855203)) (lf 12027664488512300269574) (lf 3318163) (lf 7822194192156302082076))) (node (node (node (lf 352267) (lf 9150404810258172526636) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 7305739397988488773654) (lf 97318390243469) (lf 97318390243469)) (lf 1098999269653250196) (lf 3195205)) (node (node (lf 1220629) (lf 981884781170737206) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 14967038111) (lf 3424627)) (node (node (lf 88521223348365) (lf 117654858547286) (lf 88521223348365) (lf 88521223348365)) (lf 35738356162593) (lf 2007219) (lf 1116992772206690358)) (node (node (lf 55528894341157) (lf 1103509463195516966) (lf 55528894341157) (lf 55528894341157)) (lf 50032947060803) (lf 3260687) (lf 9150422815860589019164)))) (node (node (node (node (lf 1597573) (lf 864785690750451752) (lf 1597573) (lf 1597573)) (node (lf 12215181446) (lf 7453232278088559411208) (lf 12215181446) (lf 12215181446)) (lf 121509793849485) (lf 3490077)) (node (node (lf 139271) (lf 100062672109620) (lf 139271) (lf 139271)) (node (lf 11215841098488869093392) (lf 6789149506826970382372) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 189124053770326) (lf 3342673)) (node (node (lf 10805764245) (lf 918839883945574464) (lf 10805764245) (lf 10805764245)) (lf 1531963) (lf 1603336999258325028) (lf 864776894657298443)) (node (node (lf 14966595743) (lf 1103472078054785036) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 16712130743) (lf 1117004865827602443))) (node (node (node (lf 2483200005) (lf 1116992771199516712) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 7231790286609372577804) (lf 57728185999397) (lf 57728185999397)) (lf 1513254010252525584) (lf 3440941)) (node (node (lf 5435957261) (lf 117654589980724) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 828753596270444582) (lf 31339638464533) (lf 31339638464533)) (lf 999920078253867210) (lf 3490139)) (node (node (lf 50031738724379) (lf 981890278997311552) (lf 50031738724379) (lf 50031738724379)) (lf 855786745484361882) (lf 66527500738601) (lf 9060532264)) (node (node (lf 10805813393) (lf 1103489670777962516) (lf 10805813393) (lf 10805813393)) (lf 117111747289283) (lf 1941693) (lf 1117018059967332363))) (node (node (node (lf 581639) (lf 1117018059967332392) (lf 581639) (lf 581639)) (node (lf 12483649698) (lf 7453277316283856453644) (lf 12483649698) (lf 12483649698)) (lf 14698569923) (lf 3440955)) (node (node (lf 1812111379) (lf 7896071254737473241142) (lf 1812111379) (lf 1812111379)) (lf 105015777091735) (lf 12913148743045081579550) (lf 3408231)) (node (node (lf 1286173) (lf 1117004865827848268) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 1941681) (lf 116553870114827)) (node (node (lf 11476967587) (lf 1103489671583268896) (lf 11476967587) (lf 11476967587)) (lf 117661100425350) (lf 3227913) (lf 9150359765465805717532))) (node (node (node (lf 42334217805837) (lf 8043645201829859950636) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 6125039693076896153626) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 52232775720983) (lf 3162439)) (node (node (lf 14295408787) (lf 9150611981338590085174) (lf 14295408787) (lf 14295408787)) (lf 1515577) (lf 14899970208) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 1117012562409209946) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208975238511067168) (lf 1859795) (lf 1116994971229945914)) (node (node (lf 94569074278532) (lf 134702523154488) (lf 94569074278532) (lf 94569074278532)) (lf 99740291179273090748661770) (lf 3195157) (lf 8412580074508629049372))))) (node (node (node (node (node (lf 286725) (lf 8412670146501176623132) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 16442392656) (lf 125355869642884) (lf 125355869642884)) (lf 14631395522) (lf 3277079)) (node (node (lf 112709673787525) (lf 9150503889449974857772) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 7453232287984164061210) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 135804653068487) (lf 3162443)) (node (node (lf 10256777031044682629126) (lf 864793390150582330) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524816023607) (lf 7181475939) (lf 3187075)) (node (node (lf 4228128799) (lf 1103463281693196296) (lf 4228128799) (lf 4228128799)) (lf 869299194305118384) (lf 2007269) (lf 981890277923356683))) (node (node (node (lf 1597587) (lf 1116987273641295912) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 8560081958509419560968) (lf 57727112241189) (lf 57727112241189)) (lf 990904631520952460) (lf 3277089)) (node (node (lf 647199) (lf 954868679756480564) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 7453277329477995986980) (lf 12953460881) (lf 12953460881)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 12416376969) (lf 8412670166292385923136) (lf 12416376969) (lf 12416376969)) (lf 105016045559987) (lf 9003074085041039229092) (lf 1116978477548142603)) (node (node (lf 14966579351) (lf 1103492968776024076) (lf 14966579351) (lf 14966579351)) (lf 15235342531) (lf 8120901689) (lf 1117009264881107028))) (node (node (node (lf 11074084997) (lf 963875879145439272) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 8191020978444014092300) (lf 57728185999369) (lf 57728185999369)) (lf 5839167571) (lf 3309873)) (node (node (lf 5436088337) (lf 125351439925300) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 7453340380972290916390) (lf 1499191) (lf 1499191)) (lf 14832853205) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 105560230641728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12953559197) (lf 199018786078794) (lf 864785690750451723)) (node (node (lf 12953329821) (lf 1103466581167652886) (lf 12953329821) (lf 12953329821)) (lf 15369674949) (lf 16577716415) (lf 136347495776267))) (node (node (node (lf 1122313) (lf 1026915279751774252) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 6125012668180596998164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1531272257522515988) (lf 3244351)) (node (node (lf 14161191059) (lf 8412634131997808754742) (lf 14161191059) (lf 14161191059)) (lf 105015642841239) (lf 14967070879) (lf 3457387)) (node (node (lf 1279039888305635348) (lf 116555346919508) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 105015911309471) (lf 974899) (lf 136348502523956)) (node (node (lf 15235080355) (lf 1103486373316771876) (lf 15235080355) (lf 15235080355)) (lf 13289160840) (lf 3195149) (lf 7084369465202851627036)))) (node (node (node (node (lf 548875) (lf 9150548916650155622428) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 6125057697579801018376) (lf 56628540203047) (lf 56628540203047)) (lf 42336231399437) (lf 3195163)) (node (node (lf 112711552966797) (lf 9150548925446248644652) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 6789149504627947126816) (lf 3154468903) (lf 3154468903)) (lf 999917328870719638) (lf 3457357)) (node (node (lf 12282159251) (lf 9150566947541339553850) (lf 12282159251) (lf 12282159251)) (lf 66524279119913) (lf 125359560868002) (lf 9060024331)) (node (node (lf 6375596059) (lf 1103490769484300296) (lf 6375596059) (lf 6375596059)) (lf 869298094524989600) (lf 8121147479) (lf 105562176831552))) (node (node (node (lf 872488965) (lf 116553870114856) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 5903624713299868942348) (lf 31338833174537) (lf 31338833174537)) (lf 1062970472097415308) (lf 3227943)) (node (node (lf 1302673) (lf 105559961894964) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 6789194543922755797030) (lf 3959857203) (lf 3959857203)) (lf 12765570287405265141786) (lf 3227993)) (node (node (lf 12416458889) (lf 8043744292016778559552) (lf 12416458889) (lf 12416458889)) (lf 105015911276699) (lf 57731273252903) (lf 100059182333963)) (node (node (lf 1297054836638056464) (lf 1103464382010146836) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 55531042086981) (lf 136905708437688) (lf 1117010363385823243))) (node (node (node (lf 13221601413) (lf 105560230330408) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 6125039685380314759180) (lf 58827831877675) (lf 58827831877675)) (lf 6107586579) (lf 3473717)) (node (node (lf 11879456909) (lf 136347495776308) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 7305766438277950718008) (lf 34638307680295) (lf 34638307680295)) (lf 1810637) (lf 3375461)) (node (node (lf 120409073901723) (lf 9150539935839179931724) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211759) (lf 1630361895557480490) (lf 1116987274648551468)) (node (node (lf 12953329809) (lf 1103472078994309146) (lf 12953329809) (lf 12953329809)) (lf 8412670172895966150788) (lf 3162371) (lf 6715389547731715719196))) (node (node (node (lf 1187977) (lf 7084369473998944649260) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 909808493958610964) (lf 97318390292645) (lf 97318390292645)) (lf 1098999269653364932) (lf 3408193)) (node (node (lf 12013756563) (lf 9150539923744552026166) (lf 12013756563) (lf 12013756563)) (lf 135801968320663) (lf 14967070935) (lf 3482023)) (node (node (lf 88521223397525) (lf 9150566962934502342742) (lf 88521223397525) (lf 88521223397525)) (lf 864796144299327646) (lf 1666396739890462770) (lf 954863182198259723)) (node (node (lf 29140078370853) (lf 134701180911652) (lf 29140078370853) (lf 29140078370853)) (lf 15570862216) (lf 3162383) (lf 9150404801462079504412)))) (node (node (node (node (lf 1106053) (lf 85769021341724) (lf 1106053) (lf 1106053)) (node (lf 100066766635142) (lf 8560027915313891016712) (lf 100066766635142) (lf 100066766635142)) (lf 1495237412451287052) (lf 3375389)) (node (node (lf 918828892453732493) (lf 1116987273641771052) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941189365801) (lf 7453277327278972731424) (lf 26941189365801) (lf 26941189365801)) (lf 9076798001593970114710) (lf 3211601)) (node (node (lf 118208171532435) (lf 7822338327135587500096) (lf 118208171532435) (lf 118208171532435)) (lf 16711622839) (lf 1603338648727339076) (lf 85765396856843)) (node (node (lf 10805829787) (lf 1103464381473275916) (lf 10805829787) (lf 10805829787)) (lf 5033746499) (lf 7986667575) (lf 1026932871938015243))) (node (node (node (lf 1409392645) (lf 7113965608) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 6493920523659648335884) (lf 26940786647049) (lf 26940786647049)) (lf 5302214727) (lf 3244331)) (node (node (lf 1140957193) (lf 1117004865827602484) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7231952430489609371686) (lf 12282388627) (lf 12282388627)) (lf 122610245066955) (lf 3391835)) (node (node (lf 101165808402568) (lf 9150548936441364922432) (lf 101165808402568) (lf 101165808402568)) (lf 855787295844221082) (lf 66527500755045) (lf 116553870016523)) (node (node (lf 12953329823) (lf 1103475377126588436) (lf 12953329823) (lf 12953329823)) (lf 13758931139) (lf 2007261) (lf 1117012562409111563))) (node (node (node (lf 73735) (lf 1117010363385823272) (lf 73735) (lf 73735)) (node (lf 11544125602) (lf 6789149493632830849036) (lf 11544125602) (lf 11544125602)) (lf 14698602707) (lf 3522871)) (node (node (lf 792721505079361672) (lf 9150422830154240180278) (lf 792721505079361672) (lf 792721505079361672)) (lf 101717107957927) (lf 14832738461) (lf 3506533)) (node (node (lf 981886983952629915) (lf 9150611993433217990732) (lf 981886983952629915) (lf 981886983952629915)) (lf 11732417495893935505438) (lf 15906676941) (lf 105562176487476)) (node (node (lf 6644080675) (lf 134700509888538) (lf 6644080675) (lf 6644080675)) (lf 12027736546106338197510) (lf 3547567) (lf 7895981168451274506268))) (node (node (node (lf 614411) (lf 7527136367765052981292) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 828744800177422358) (lf 130304007577741) (lf 130304007577741)) (lf 1761367) (lf 3227973)) (node (node (lf 46732801187861) (lf 981884781439172662) (lf 46732801187861) (lf 46732801187861)) (lf 9076626847213796245654) (lf 14967087265) (lf 3473779)) (node (node (lf 103914654638221) (lf 1117010363385954390) (lf 103914654638221) (lf 103914654638221)) (lf 4362592305) (lf 2023651) (lf 864793392096739386)) (node (node (lf 88253503491431971867082756) (lf 1103489673193881656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 58829979623499) (lf 3293455) (lf 7527136358968959959068)))) (node (node (node (node (lf 1204359) (lf 918828887084204072) (lf 1204359) (lf 1204359)) (node (lf 100066766635142) (lf 8560036922513145774088) (lf 100066766635142) (lf 100066766635142)) (lf 130305886871693) (lf 3522845)) (node (node (lf 253969) (lf 1116992771199516724) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 7453232293481722200100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 189124053770324) (lf 3375445)) (node (node (lf 10134659209) (lf 918839884214009920) (lf 10134659209) (lf 10134659209)) (lf 34638576050203) (lf 1603338648727093284) (lf 954848888546885643)) (node (node (lf 10671579287) (lf 1103473177566429196) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 2023639) (lf 981901273039798283))) (node (node (node (lf 4630683653) (lf 864793387331960872) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 7305577262904345001996) (lf 57727112224777) (lf 57727112224777)) (lf 1513254010252525584) (lf 3457325)) (node (node (lf 2214731785) (lf 117654858416180) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112869924) (lf 828753596807315494) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 999920078253867162) (lf 3539291)) (node (node (lf 50031738740763) (lf 9150566950839874437184) (lf 50031738740763) (lf 50031738740763)) (lf 12953559227) (lf 16712016101) (lf 136348502523944)) (node (node (lf 12953329821) (lf 1103490770289606676) (lf 12953329821) (lf 12953329821)) (lf 125908377182403) (lf 1810621) (lf 7114375179))) (node (node (node (lf 1122439) (lf 136347495743528) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 828739302619283468) (lf 1417261) (lf 1417261)) (lf 8043744303020015894674) (lf 3473723)) (node (node (lf 1812127763) (lf 8412580088802280210486) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 1576312102422429726) (lf 3539303)) (node (node (lf 18143888236565) (lf 9150548947436481200212) (lf 18143888236565) (lf 18143888236565)) (lf 12953575611) (lf 1908913) (lf 119852807651339)) (node (node (lf 12013838499) (lf 1103492970118201376) (lf 12013838499) (lf 12013838499)) (lf 15637995717) (lf 3260681) (lf 864776894657495068))) (node (node (node (lf 80999653353768227677749252) (lf 8412580083304722071596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 6272613645666841002010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48934106488855) (lf 3211591)) (node (node (lf 14295474325) (lf 1116992771199909942) (lf 14295474325) (lf 14295474325)) (lf 35737953558581) (lf 1818784) (lf 3375481)) (node (node (lf 8117414157133615890572) (lf 1117012562409242714) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691389105) (lf 1859763) (lf 1116994970222805003)) (node (node (lf 125355869642914) (lf 1103503966845255736) (lf 125355869642914) (lf 125355869642914)) (lf 120410282221763) (lf 3227925) (lf 864776897476165660))))))
set_option maxRecDepth 524288 in
private def p20767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188a5accb59035d2e8e1578320974310440404b9f888e0a02318c1070c6208525cec1e104012e6e2c285c0973312040864b9788c603e25bfc39b07b92df618e814296f7134c2e042818dc2192213ec2810b7a09f25bbc17701212db63128b458bba01aa59bc5dd00d91c361bd8b6e8743177c035417982ee05e42e0439f87420e7c2c1427b809a09ec211809484f309ec13c470b831e1a1a384c069166e2d0a2f8c5dd00d10be609182f185e215ec17c45e580e21792227c05b0be11136226844e8e0f06145a2425180ea0942381c0c308791bf621a84408c670a3431946fb85262dfa37ac07116d91bc60c28b768ddf10cc5bd46ed80e22df2034c05700d101ae02b806a828701cc0a1421180b60842041c071010505160398144828f01cc0a343d780ba0f5a03fc07100fd0ff603b83fc87ab01741ea43d980ba0f6210ac05b0429084e02d8212821b0164086410780b2041a084c0590211042e02c810a87f701dc1fd408180e20202042c07101091b4e38186f48d9b1c0c36946af8dfa1aba2ffc6fd0bfd1a1e383870a8ce31c1c34346638ce2198a329c6710ca5190e33886428c3f19c430f46bd8d9a1af2353c6cd0d4d1a4636686908c3b1b3430e46e78dde1b9a347c6ef0d1d1b5637786d48dc31c3437846db8e1a1b82365c70d0db519b633686ca8d6719b4359469d8cda1a7233dc66d0cf51b1e37686c68d631bb435846598dda1962313c6ed0c4d19d638486748c571c24315456f8df615ba37cc6f90add1bde37b856e8de31bc42b74b6f817e015c5b74b2f80b62cba5a1c0df00b22d0a5cac1831729149e2c385268437018c10d421980c6086210ec063043916b62c285ac88e31624238411b80c2046a292c5870a4914b62c3852c8a53161c294452b8b0e14aa23ac58908e911ce2c4847288df162423745b18b0a16c22d7c5850b5d087e031821e84f309e42e04b6f96de01a25cac07301ba057c0a14b9384d62e46327863f8dde18fa5c7c34504fd2e3614680c506ea0a6a364c55b08490f7603283dc8cd71b243354b8b859a0412306c7070c1917d60cc80b2815717d40554b89824e0bea2f2c5e5010506b61ba81ac970f19f42ec406d80ae01b22f8c5f101552cbe1478b2e8d131c243444b49854a02ca340c057170d17ce0558b49020d17be05585ef0be61c1c37e85d90d022e1e035800907a92e1603180b2970707341c54b7f831a01cc5bf4b8185a204125bfc0df05a22d5a5bec02f01052dee02b83d696f31a5421f45f98bf202aa5bbc057020d2dd62ee86988e1717bc05546f38e161bcc2b74b3980ae089401980688c8b17743224669965601b2323c057006a01aa319c375053d041602b81050d9218cc1088011000e2ce2082c0570bc2182408245f18c8e084a2e8c6ed0cd1005600a80ab0be2174231cc6c90c7119de37e867696e7077414145e58bca02aa5b8c04d04e607740fe4b3f863e02ac59f8142892b02ac22084950bdd2dbe5ac81ac96db015c05b807f00d62dae2ee85e884a30c7c1284b6980ea09425b3c69d0cda17b25b2c0cf04ea0aa25b1c7ff0b9a206a5a9c0cf04ea2d4a5b0c1cd0a011ade38586b68c6f181431b45f78bee02aa350c70b0d412d7e15782c096bb0abc1914b5b855e0afa5a3c0cd168d17f62fe87090bb52d460658b508c5f1bf43174b598c4a177637e85dc96af01640558b490219196e386865a8bcf1c242f34b558a3207de2b781f70d9d2d4e02680908c6b1c2431a46478c8e18ba2f2c5ef0e0e17925a8c04301212d3e2f980aa969b1bf434045d380b2174a082c069000a04125a5c0590209174e2e980aa8c0b1bf43024b498c0a191e37e85f28ba7174c2fa45d58baa191a5a3c175165118063838600968b016401980bf166b01a4595c0ab16561762309c6ed0c25181e0df838e8ba7174c30381048c5b2cd43164b43831604125a0c7070c59183e384860e8cfb1c1c33e4b3f8c1e17c638485f0967b18840d74b3b815e0aa2318c6070dda18c259cc10500d22cde3008b358e0e1762599c62316631c242fe41f78e1a1bc201ec2bd007a07da371c5d50c65081e38586e283ff07fc00d8206965f07641084b2d81d2056a595c7070bdd2ca60258090842f018c0ed8216964f018c0ed8218964b007401481fc8caf16241e084d308dd175e2eb865696332c6432d41e583ca079c2c14b23822a0bda590c13d02cd2c7e16087010c971c2c3254b1d83c200aa32ac70d0ca92c6e2c4845109aa03fc2384b198e1a192237ac6f50add1a8e38186a28d6b1ad43868616962f12a419186bd0d9a198258ac70d0d692c4e06a82a8962316142a285ac961f02cc586c1cb0a010ce619b83390572095a585cb050b052c2630c864d8e061932583c2a701652c1601280270a1d2c0e0f582568b9f0d1c2e0444f8892113c1d880150ce61c1c2e74b018b0e14942dd846e95ff111c2324afd83ba095a57dc35f066d2be61d1840095ef0e8c2034af586820cea332c7070cc92bce1a285c095e31a0c577c6ed0c0d07860ef81e10b052bb6267842a95d715dc2be84908d831c1c3604ae9899e10ba2d9c5850b652b9e2c285990b5d12563838694891f12542bc848e95cb156c2b984d706921702571c3f70a952b8638086d18e161b4256fc4cf0b812b761fb84ac95b703c40aa4ad985620d34190421f83c6087a56bc44b094d) (ReplayFast.packedGroup 6 0x2fec5f04d0d85660bca3b2c7650aa21d845f086e90d2201dc03885530eb6105c2aa874300ea1bac3218d0d0a2a09aa686c5550e8615443b0876517c21b9436685070a3207c43964c5f8a72317a685c46301f534260128019040517be2f78003001e2e1a5bbc0cd16ed341e2c082f696df00c45b74bab975604e25c6c261171932760ec8c9c9a0b167c22b84ef0919340e02881029a030ebc61f4cff899a11c267ec0d509fd33ee4b483af12b52e960658ba4840309bc29181dd040133e622984be99ef068c60d4cf5872a102c1fd4cf383c6095a020c0410a2a0eca66cc4d106923362678c1e5043133be14680c9092933b6027809098a305c40494465889211925b4c4bb02a929660fe852a8c732da431c8c508e6b0b1c613472b80e201dc52c47118e6a1c4407b872a99d7018409a4ce98326339e240810699cb13242154bd180ca005c0108bd113d5338e0b280b9010133862d182fa99bf2d640344cdd84ca020a66dc4dd0cda182a28fcc730a3d18b6112862c99b315542e045ad8b3216b266bc185036132c62d08cb099ab1a0c5a68aef169e002c0834a27944e287a669c293170133462ad808f085d331e0118cc6999f0e5c1fd4c4f8316313a666c5cd0e7d332e0f98b5a999307d428f4cc78aa6100a662c5c905f5330e20483ce998315442924cbf806a01ac1d986750bb532f61a282a3071d0f5e1c983d699771d5c0f9878899733044611429d8c8a0a720fbc2ad03e61414611859503ed32de33a83b086330c6457345b18b3a16c2513c221144d32d61af833f071532ce26585c09963018c030836905660bea657c06300be286c557823715392a961158225154932b60318cad048208ec54d4cad80c6017c50c8235141d32ae00b80210405318e2dc8c628d03177c341868099530acc653c341066d17c621e85f10d3132961ce840099470dcc121829e9943128c0a3410d8316037c0864c9f8756160a056c0ad073a014c0154c9d851e08520bfc1cf09f9056e1a4817d02fe038c0ad4c7b8756100a62dcc6f18b6047463d4c9b836a323a64cc6e70a8d325e37386ba95db2f4c5764c258db61922382c33f1849144e32486530dc21c1428985aa92ab141c2848954992b1ad40b44c93867e1702648c4510b46160a1f5c3dd07d531a628385168acb15942b38c68991f134427e4c8d8b420d8c2e54c8b8b7a16ec0be817b00960252644c6910dad30562838c150a8d321e3678c858db6151a641c3bb079600aa640c1f1053209b263fc309041a2b0a63ec5070a32304660886d898f71144274859f09211be637c8c798d4e119263bc5510b8131d628c8c738daa193a638c2ad058131be2668bfc98db141c28c4c6b87ee129a634c4670582319e32986a898cb13642e54c6397a20a12630c6d50a2d317e0f88c2298bb073462dc4e909f53166017806b16d61bb262bc1e304313156027809498a707a40f5858298a301d414485f6989f037c2f94c1d8806101c2648c1c989b09146208ac298970a4c0ca8b4e94c3102c2088a60989306841988152988f03546184c4581aa2ffa621c1dd04a931066208a27045e2aca620c2430452090450f4c3f8a0e14725c3cb8707a930f60668a42987700bc20680809873128c1fd4b45968a17a261bc0c3086217ca5cbc03f172d17f623185fd00d530d6077832f09de056a619c0db01be28b22fec5fd01f130c60cd80b2985f00c403545f380b217ca616c055005530ae15083450ab630a60458282984f0684198836e84ef09dc0678094984b0d7415983349847141428c4b558a0a2d52610c4cd0b81307e266846e983b115c25f4c1b81c6054a60cc57d0a49305e229846e982b145c36686e4982716b42bb85269823194c15f4c0f8d761a3c20b4c0d898e114c2384c0b8d421b4428b856908c930262a08524892f168c24b4c07878e3016228847298070f1c23a4c0181aa13e45ffc19d01652ff6228847097f71b6c31d4bf996322d7a5fbc5a3022a0bd25fac1c707112fce0a584be96030f1c5804bf18a1a142c01547bf88a612f22a5c07700ea152a257c4af0d761b9c3df4bef868217023d8c4fd0f57066c3d1c1cb016512be25787a309f1071627d81b5838a06d405944af80e601dc26c84e509d21ec43d5844b095d2fb65ec84fc97d703dc0b54be98c8609aa3d1c07300ee131426687b117b61e8a5f3c2a307152f9634786ba97c70abc1924be180ee01d45ef47bf80ee01d43df4bdf8a0e15323dfc54b0f7d2f762aa8af297b711242564bd9819a02ca5ebc01903f92f56027809286b70c7c1ad4bd3880a101c1ce8ae897a3161c101417f89a205fa1ebc03507ae2e1e5c3806a979f131426781550032024a5d2c04301252b6e0cf80e902a510b62ad842c897312e456d407f80fe2e940d74b6f86ea061c5b74bcd83220b445a54bcb817a00ec208808281e3054c0ab80f109792f262ec8068978f11f40864bc5804e0f725e1c50f0b052cbe1128b2e978313542e043a789d213e21d2c3a7074a160a59fc07505222cfa59ccb450c211bd601786f48c5b074459c862d04212efe21a8686977b167c27485ca977700bc208806b17732dac0404bb7800a01aa59ec601167917d603085f4976b02dc5d9c02f00d52ec6019806a975f06a4059465788a2195a5d6c39307a92eae070811a9753069403080b2974f06bc0408ba58bce)) (q (ReplayFast.packedGroup 6 0x166420183a90756160c2a382ab0dca19341614d1191d6321615682ff1a1e0afa4aac327110d0ca619484be90e70fc465686cd0ac221ac07b8d2111ce21cc03e8327112703dc68f898111fa14242ca82ad18e2131464248739126344443948e792aa343c4734d258a8a0bf42d9487f8b322c42439c873174221fa473c8e71742246a690c0f70b9a13146688507123a0ebc349807d110221bc29b8afb18e631a248ec91d11b221dc29b8afb03ea31d2668c0f711be21fc48d8941055a164457d807d0a12321632486510dc21874690486b8d9a0fc4642868c8d9b0cfc668468d916a21ac46388cb075e01f428284170d1a1b3428b85350a6e16b44674c8587e2348c69285071a4e0ebc694807d0d17105c642868a9a530c9c4364d27864e22da692c8c9064f16142cc8acb080613141d483ab17360c9c2c14d238b9a22944568863115e01f41d78537082e32246344099809a0262154c0d30551327e0fa82ad06063044680433b89960d0c19d46a38752327a349c0f7082e1a3434986a30c3e11a4690cbeb088a04ec25f4d1f91fa0bfc4a24a598052007452c4d1d80fa105a68dc5730b81346614a85629a2f0cfc159835d066d29661d5839d14b134562a0852697db01340494561868205242b08c8f06d62fb2689c2ff1a1e31c2688c5091a1f32643274d0b8dae1b6432986a71a160b0a5b7c30d16dd2fb6262840300462d245f682829a1715b4234446b8d4e11aa66fc30110a115861a084c519be2ac42b9856099eb0c34187884e90870c3c4214ce3862220b266fc4c517dd33760f98c2299a30d7c55885cb096a32be2bd874c995b0da4651c5a10b9532861d78afe98530e8c2014149829232445d18ca106820dac6144ca18682323a648c4c909f1323e64785ca98532d2461480b297cf0d145f346b58d6a2f6a5fdc59f0b0505260a48bfb068232442b88ade99232e8c2e58407065a0dac1d483ab073a160c05985b7011610ba63fc5cd1161318e00e82029747008c2034b1996322e8a626c46918971a9c36b4c35992e12b25fdc25d0052101a5f9c19f01d20552295c1ed0a552f8e380864b0d420b042b68466978f00ac15d845b0b052eee185830d10c12eae32686b88d6b1ad45f547b18ae217020a4c1490f612b965d58136829305242648ae482932eec047834902922f1c12e4bcf97c62c645ad4bc7804207745a48286977713240a58ae595ca12fa563c6d30dca15323d8cac71776132425f85790992172c12e80210f612eee26484bf0ae62fba5d0c2ff18e12bee1818c70958f2b1c57d84c904ba13f40108b8b832e02ca5b7c30311c52cfe0f1825c95f702bc12e802502a52b2e2cc85ca9593038c0814ac789920d041988ab18b8215c42e545f1818617c20adc4d102b52a9e0338c4c80ff02e403f4aa5831a2cfa551c03f1a152a7e0618440952b16d4631468181861a02548c22f17152a2e1468ca2951314ec63f4a8780b6312a541c0bf035d2a060d48c3486b70a441ad4a7f80723372536ccad195d29961178aa494bb063c6504a5b8b12324252ac193178d294e05e8ba0949b13445e74a258aa6158a510c0bd1775094614882508dfb031c37e4633818a18ca100c055040128762188cf48f73068c5b447b3806e338a3b2c4d719a11bb605b86ec8e9b0cfc57d4749834612e2102c2050e9201c403b85550aa21d943a681ff14a91d362a885550f65096e202840300520ea45f9825a8e931d24102807100ea1d942aa855103fe1ecc52947498eca15543a484090d21158619884be840b1d942b082050e9a16ec06684fc8e9b15543a48551081202540268043012e057404d8003014201cc03b8075149a2a2c5518a2102e21d3466f8a94840b1d942b087490812100c014801d0aaa1a443b28749081202642a882050f71285600e8402941b16f42dd833b829612fc2c0833a8f7316ec03980750aa21ecc540817109f91ece512874d83e607bc3a5472b80e601d45f1470d8b7613e2348c2570052100a2b0c7650e9216ec039807700e201d426c85610e9a15443dc81f504d618ec3208b150d2212ac20b87b3075a0ebc60b87a48ac31d942aa8551141a1cac0ff807700ea01c452d85510e9215542048aa30e1a158413b8acb0086288411f8a248e1b01d403b8aa300e2296c2a887490aaa1024564870d0196288411b8a248e1b01c403a807714b601cc54580030142025c04a815d02e2010c54a8a21046e1c32395ca0d0eca15442aa807700e233cc536825704b2006c0ee8a150ac2033c532872b14aa089c5124a158aa201dc0388a150e56297452a4a158aa21d24204807300ee032c04c8a1502e60cc450e4a6d8eca15546798a0d0aa229b42ae81ff00e201dc52a872b0aa2297652e8221144929b63a48a4d8812025400d8256942b2a1c5418a15144928760ae807700e201d40b88a1d142a1cec3948bfb144b1cec0fa8728942b289450a822b154d289611082251449287654f8ac714da2ac45488a1d046e2dba506c7650aa21d242aa84090136000c051807300e201d420184050052007425d820504ae2934540809504ee03340658a8914fe283411b80690bc217541bd829e8e9b15543a64c8f8af60cd25f4c1f504d51e5e0e38c8e8a87150c2d647498aa21d242a987968e93154c3a4479997c207d45f486ea8e93155403880750e9207d43cc8bfb84d6) (q (ReplayFast.packedGroup 6 0x22a4187884690d721ac4538311105d32be0f78b5a993f0ad46574a23993e288a657c2b700551a461868690993f08dc1108a1a959b28a4566822b15853106620892c9647168c5914a23955e299451145ef80ba17ba620c855061622ea121cc41048e090c1188a18993332645578233144510b626b842c99371cc429d878c82b706d4059808902b5326611682451435139e27384fe902f0c1c40b889f11660c1441c4c9789a2170241dc44b09590c1e41d8306802f005c011805f00ca0f3c1f3445d88ba100a28fc51f057d052e0a584c2992304a41f34c89912e07d44664c8783ea07cc4134c858a0e151a63cc3f712a131de38085aa98cf0ab44aa492f8892111c4974c4b86962ef2410c1f3104130fe1af8bbc94b3141c0fa82ad14b130de0e38c1189a21402506c597141a1f4a605c4d1181307042804be58892112c4af4add992e2b7257dcafb057d2f7e583838e97a7151c64b84aa8a2716442894ba3927e0c2c42c4b9f8aa610ba5cdcb67087918e614486388a270ab418186e10df2144c37f82bf0a2a16aa5b1cc6708d12226444864885030a041614b039896340257dcc73187d104e5f2841294b31b843678c6c941b0ab41404967855a165c369496385560cda2cdc59b16212566283854892ab07d463e45338b2a0834299494d992e151a48fc065016524762348c4b18d1239e1d283dc8fb30ebc3ec4893966219fa444cb1509511a4e15681ef0d25221616d83349107154460448818aa214b2433c4a710ce12b243bc11519c120a62248adc860f20a41838309105520a64148311113521ce156859105a921c641d8817902e0bfc66f483b861a0c3c181883a90d70c34187884490cf04ec433486985720cda433c4d910390ae615c82bb0055219603b8c36906316442c788dc903b32bc4054817907a0c2c472433986be0ce2409c3351606160a405c35f0b9520262c38c76900f0e7420141c383860e2a1aec35d062a3432401c1ef057d1fae0f081fc8fd30acc1b483368fc30acc1b4833482931b340a447dd8aaa2fba3edcbbb12951b3626684f88d230c4441841c58b9a24aa0a4c1c50d9a154c26781490d2213f23eccc6918f21b5a3ebc3af0fa91f46223896e8def07d40f9881c8293154c0a446cd838a1012349c301057d1a465d1840717a600740668c9b01211a361d78c0a864f0c34425425b899e13e20e2c3f1064e16d42dd85550aa2154c0e28cad0fb61a441af825b117212344b5425b84b612344b488ef1116259437b892c891b173443c89271252236c0fa8537055a0c0c65c425b9176173445341c5864e154c2a885550b7616d41f887db0d220d7c12d81c5091a2d8c439895d130621dc44c448d8d1a1f8a0e2c3270aaa154c12d85bb0d220d7c2da87db195a154424686cd038a1a4c40a88050fde20040fa8d0118e61f62349c5cd0d261ff212dc5bb04b628320e2ccc70aaa1f440e287dc8fa315542e681c50fa11b362dd869106be16d42a987db198e07143f285cd0fbd07162dd81c4891b0c9c2dd869106be16d42a987db195a30a42a8855507e21f5c07b848d0d9a1f8428381f510ee344443847e181ee239c03e88928d9b03dc2e68cd10a0e21dc48e448d81ee123444a8875110a141c689448d8b9a1b3422b859f09191f5e2a985510aaa16f43eb8d23116e232403e83af0a0e1a2a348c5530aaa16f43488c8e8faf1f5c43647db8b322b2c2018c7b075212fc19785828faf219c43283af10d214dc6918c6906be1b3c64786db04922f7a3eac0f71a1630fa235c46b0dad1f3e0a7836b097e15e42e546cd81ee2214440886f10f62bec2c88509055a2e7a193cc91064d1586156828117410eae15685950dc10cee15682be865304ec19e43278ac20fc465686cd06760eac19483270faa202c40487eb0ff2201c3f086f783ea142464243278ac21b341d58329195a1bdc1938889129a259c4768963125607d403e85050fb2193c36a863f0a3209b429a8d18864f1b3465683f1064e249c43c88db03ea0ab44aa864f057e0c044224327995a0fc42e687cf0fae07d44aa864f0fb20c9c47747d9855a0bfc15f47d7864e222a3e9c2ad05fe07d415f47cf864e259237bc5610d9a0eac19488a70b9a0c9c45d43ab94b2100a194c56106761b34656832907561bdc40187db102e1fb440987ff075e07d428282ad05fe304428e46f786761b341f886f70ffa1f443fb85070f9d1bde1f88cad0d9a0cec4358c290fd2141c3e989550dee1f3e0fa8c871a011bde3ec87cf0b2a0ab437b8d05088e1f5a3f4c33b064e20523e9c5070fa61fa40fa8c8490d717343fe87d10d271fdc64f87e687570cec36687df0b9a0c9c3f2433b8996096c19d43298d9a15841f8886b07560ca448f88831286251c1d781f500fa141420bc41719121472194c3f10d9a21cc07b8c9906520ebc4ac807d098a1a4a4acc32711310ca665688e912b225741568ba10b2a141456584c50ca615bc5cd844506513266193898290e721cc2e6891f1106131443bc3af00fa1a4a439c5cd12850eae2b0886b01ee1b346568c2907e2348443983ab10e20ebc4aa864f0d4a11a42b684471a0a0b0c0fa887a90e3141c46c8877055a07d468782c2875732b461483f107560ebc4aa864f0d4a11a42b684471a0a0b0416182ff03ea21c24aac50719310eae2838cad07e225540fa8d110b0a) (ReplayFast.packedGroup 6 0x10c42f1869d153d0236151825f075a00d46ca8b4504ea27bc03585dd0bc61a640468d9713d9023613a806b0bb218344f7827113ca2a542c4869d0dfa27c46cc84050eca023408187b91366273c5ca85c9063e279a6ccc4a10976273c0c1858900d633e42ef89b30c4e012c081815d1a8d2d1612f82a31b2a00d41d68a950b6e16e42c48555085e2d144d4899d04de287c03585e30d3a1bf44d58d97134e100425084bb133205f40c18cf91a0626526cbc40b0d852d1654a825f006a365c5a289ee9b2f00d42c4806b0dea176c0ae81650bce340c5e589c29b2b00d44ec89e116ca266c5a2cb451795364e2e6884c9b2304ac2804d8f84320bea4fec5850636205c4fe4aab818611045ba806a952b157c54a44f589ea124254ac01f0b6926362c2831b102e26324efc40d02ca277a514cc57164e0a1250fc029003a2a52509c01307a9091e1238aab158608945144247848e08cc1138a12848f2a7411f8a1a847b08f45508247141d08f611d823d143d2bd657a81a1066936360dc84fe959b06e427d4243848632645664a27834612cc0ab44b181de054a122ca271b1a09142588a271b1a0914508482b90561bdc4254d8d944e08e411f8227143112c61168a0e883310642588ca486730cfc19c4c1980fa03dc0b64467888e1264233494d9832307a253c3f7129a129a122c233048a08fc54d4d1f995e2e4468f4a4f82c6293a6c5ca310a2a28f26c4c161035d0f0e2df85bd07861504217852d16a628926c3c285019e024a36fc5870dbd3616069805f016520b61d78c688c8b0ebc416429f8c8a0a7a5f2c5710aea16146238385170a2f926bfc4090805257e6bf8d81039a07044af4c358b9a22a24afcc350b9a257a36fc27503fd15ae2b582be8baf175c36f4d83817e01aa6c0c5b70a0135fe2db83a69afb022c1434d7b8cfa19ca6bcc41b079d35de0c88cd09aeb030c323495f8b0a23042c2858912be03dc4074d738ae215cc0308065092516d62db85b51803158c6008500953300fc54c4c358b12248c5e9c8a901ee1fea571cbd307ee2b8c2b48c3497a70fdc5e94d71855e35be12783249adb06740cb881c9ad70ccc3a48812978316241a48bc09a2707cc18082ad18f90ea61d484b7080d31561298af49567167c27a85ca9553068c68942d5841a0ac416a44238b0e05e4211855918a9289e5548a27142d2aa6559822b044a2aa2559caa1046e2aca6b4c05701820a24055436186c20d8c1c6c38d039202ca6b3c4510b4604542494d658b12131c2e04d63898a13440aa412182422ff2635c44b18d5358607180e7097d292e0b2815f1495357e05b80689abb34dc2e54a6989a611d24e6ca69139a05944cc4a6982c6057c4cd4a679466299c0b08a68904f217441c81f5104d356e0f781f111911fae02387ea9a9f00cc6a74d59848a01b2170c21d04320b840f24d5781be041a6aac34702f9354e25d8ca49aa3314c12a4d4f846e01a26a6c47f0935352e5b681b09a9313342804acf85620c8a562cac515720b445674ac5859a0b2c562467b8cf617b26a3c0c7035d35161d183dc971f15545c74d438b7a158a6a0c4c509ca12fa638c0f718e12c265848b209a7b045409b429d81820a7403446c3886210fa307c4dd028a183c3614361836e0d841c646818a0e1b5437386810a31338602a8ce09a67065c0a94d3180ae2cd267cc03101ba057c05f8b3996720512020c40b008133560c9847d19a1319621d8bac98b710cc23f8bac984710dc1cb83d4982f03740c18144973303a43dc45fd806217f25c3c18b020d2b2e0c98b9895330e4c545c463076129fe2638cf892c70d2c63248fb8b321e4a47bc4d50b9d23c61e3888291db14dc61148e9855e1b822d8c5450b61081e368820718461a064ac81ed049209fa265c4330d010d6e0c6835a885b023c216414b8996052a46ac0bb14fd07e62ac81f8913b131c60b45af899a316a2cec59d062e16ba214c05919a9109e21485bb084d17de14685f70baa2a2a3f6c18519a11e8e3408aef0de2004c0028b868ee7011c58e46a9854202ca34fc4c51a65119607b8b5e85831e8c69e8bbd11e2119448085991596136427285010b5e23dc2df84cd09a2133c17e844b11da1fb4474889d01ee0b0423483af0a8623ea160c69f0d522c5432984a916be0b0409d896311a9119669e8bbd11e21e8c28084ff0b7616fc26284cd09a2133c26c84ed11ee23b469887ed11d2112c3b986a10d6e119423384a9094e1eae0af840b15311dce2c787010ee61eac4714d3f89da13f269ec7a30b9213fa3d5cb0717be158c17e85350b551e8e3b987a31a7a1dcc3d585ca8f4713b43d14d3d8b3224040e688e29a77172c69cc389188a0e1a69bc365016534d60e7838a9a67139427e48e38b9a238a698c8ed093223c2697c10f05ed34b6224846883f314340fc85269a5714346884d2984ba0a12693c8b70616214a421c8431149348e5d188c4964707f40ed8b229a4322ac18788489a3f093c1344d19849e32bc2a4cc250a9134561a18c969a2706a419b4d118aa23452687c24f0641294e01d8a5297af00945eb4c7992de31e44bc4ce1873a00aa66fc10700161a1a668c0db020d331e1518286849b0ea42004015849a0052627c21916452f9617d831a94cb120462747d197ca1f444b04a239446284c5328a9c8fb71f6c46746918d22)))) (q (q (ReplayFast.packedGroup 6 0x65c5158c3305962b2a32cc0c9088112d62018405005212d412e87dd04ad191610b8a308c6f239c51f4635968628b2315c2c7089f28d46138a2c8427084c2278b4100062f22301c433148516d60918a2a890f12ec57b448380da2822217cb8114550d4662b8a34857b0af40c481870627291c17ac5c914750af60928a2e850b2fe45ae425181fe306a0f2c5531915008e011836d0439075e241848703c904361288637021907561a08af48257112c253408f8a0a129a046c08d14de103c521408d8822102c5204023956603ea010c0210046023c4c5808d025604944c389911312257c23f847d131e264c03281d6811b15c42ba82a30042023c4c6808d05ee0184011898b03322d22046c0230042023c4c58a95054a15542dc8589145202342fa8134811f0a8c04789fd0546161404788170636008c4ed8123139607544dc805f12be11f44ff81d7833a2d22047c08f025e3602047c1d70246023a0ebc1d50ae215d409982f500be066c5a441d58b6e05ce094850081f7086401483dc811f01842db84fb034e2d2201ec18508fe042a011c1ab1b0100866c082a30b0a023c18d803d04e2008454a85710aea0a9412f812b024a06e40e080fb0046162416d81730e22311a0b9c23f044a157c4fa40fb8aea16e44e289b7135e03ec4d88d33066a0b6c5f289b500ca35cc11289bf08fe1ce207dc1d3058e2d0c30186090c6a1b8c12889bb05b62cbc4da408f9b020a942fa8589152a00f46c0808d00ce04d2046c1750ec900f6010803303da2a542db85b9054a0a8c2aa8285011e030c03585d90c0205cc01e808d134208ec60485850f921f2c18687cc811b16dc28081c1011900f61518173011e030c010803300d6178c34e85d90c0215542dc81ed050a2a54152815d007a03ec4ca808d139a266c37e89ab0f72269c2188a9e811b161418d82c7024a02344cb8b43133103ee2db8d90807b05740b9808f01860084019806b0bc61a742ed862b1662155454a85b70b12097c4d0823b03aa0eb46cb842f134e00f44ca8a15020500f62c3803d057a004441a864501f507560ae85850b1226945a28995007a0af44af801103ae075407d8839088e163c24c86f882e7023c0618021006601ac2ef86590bb6179c2c282a304be316437a8bcb081210340ae835102e6205c11d82c7105e16d415e83130b9a20e2417ca950b12040c00e8053080628021a8c2a3054a097c37a808f01860084019806b0bb6179c5e58c590aaa16e40f68285152a16dc1a88d910b6b097c04780c318b210342048021006601ac2ed85e7179626f440389c086a30574204816502c60d444ef880713b90d462c38589024a02344e889d7138e257c00b85b508fe0f7c4e9408d9892065c046417393ee201c4fc408f952a162412f808f06a2040c00e8053135202dc62c840902e50d460ae86f51351023e4e185550b7200840f68285152a0a94151825f0b0a16244d486f502ba05940b189e113aa31240cb808d13f60af44af823b107220bc24c8a06811b15c42ba858506360494011cb8505f500861a880c30046023c1378a1f011a26cc4e48021134a191c2f1869d087e10d421989ab17a23112010c9b30046023c2c380550406076c4cf83510042030c04682a50abe26b42fa8b49188e08cc4cb818119a6268a4e4c5870b1210244e48055079d272620489a50816100c4d349b386a2008c047826f143e019c12f89b30abe0fba4d9c0c30b0e162402a89e886a3008c047826f143e161c2c4825f06a201541e784091352267605b8c5886a3008c4d4825f016e316401189a90812008c047826f143e05ce2018a05081e280a047c9ef0046267401780b700d6178c34e808f13d6050e2198440811f0194011899d005e023462289f1086a2aaa011c02313b205cc13a827113ca01d404682a5011e05740b88175139e26cc01880dd00ca015c622806b17b217d462389f10bb206044e489e7086a1804306868702860d445a5408f804601944ec817304ea09c44f28075011a015c54a85890eca26cc018808f0036311410c8bd913e2278c0358181086a0a3c595408f854a024c011806513b205cc13a808d152a023c21a8c4513e1008e4ec817304ea02340338a95054a27ac2af802307d11d960258102804710cc13a85870b12013c3b289ed011e0f3c5ea802302ba05c40ba8c45139e26cc4f880dd0062128c0c78b38811f1624204808f087e040c34c89b30bba30ba3b2c04f0b0e16243b249d984ea27ba0b9c275018627ba046c2a3011a02fc05b89d916ca266a046c08d0b0e1624151825f02e627bc5018b6504de01544d48a1f13d3330c62c4173811a2a542c4825f02e627a45ca89dd134a1bd40ae81651a0626f25cac26f143e16dc2c385890aaa097c02a83cf081210ac5ca8c5913352e562c380550406076c010858904de287c1e78409152a097c6bc8d0318b22654018806b0bc61a7421f8b95014e266420384a119f135e62db85b904be05740be86f5133e2e5434c85dd00da08cc2af89ac972b1bf44d581a3169127a62c489d913d2267437a815d02ca26cc5a2c053020505ce04685870b1209d44f4804f02e61d961ce8d7882e7023413a89e9009e09c44f289d900ae2a542c489ed08621d940358005006226cc081817302ba273c552818313ce2e5430a814509462d125cac69d0dfa2d162e489f08ecb) (ReplayFast.packedGroup 6 0x28e089806a811b10f42048af90942351423b84dc8083044c02040238226290404686c28023008c5198a43002210d452381a91476069c51581a31866043451f84311482044c5e6860b0d3a01062218409185100465218181033628bc0088a3b034a06840d48a2b1866291c522847d020e082c30540119486044c02080a3004628cc02d81810526004451581a7092a291a008c0231466016c5218113014606041498b4f0c5e0b4410a80110ba5028e5218113004628cc03980a3145a067c0d081a3145628ec52383510c61082e34e86fc8337290c0898023146606040cc81970336088451541138186031c1654041821a28fc0898a0907c60f845248a3d047e043451f8a43004628cc02d81810082351423b820b01561a1c3638695087a102457c84a109e21374523420b821a28fc1d1802314660a4c51d81a103523072020ca43004628cc02d8181148202341ca843d0d321a5433b868700820a3c1458a31146a28dc0ee826f04ad044e1c0802314660a4c107820b147604bc0894381821a28fc0118a33148a0e0451e83df149208cc1fe800307a50e060118a3300b6060401a864707a6176410686010d0e01cc0058a2d1696067c515423f80ee01cc5208a2d1a8a0684559410d9486008c519805b0302043451581a5033e069c0cc8a3b145a291c517829300e6031c24a4221947628b4619829305a20e02086ca45148610cc0118a3308fe0884517810d032e066c5048a2d1476030c37d42219486031c1108023146600f411f838487fb008c519823307fa291c03685d90bba18045438a3b034a06845158a2d08fa30cc5c343d3804628cc02d8181166a01cc516819f03420f4a2d4cc5304b90ff60118a330302069c0d48a2b19a628ea1e9c42f14750e161688a3a86a716ec2b142d7818a0304165ca2f0212282211fc181034a06840d48a2b1866339c5234113834a068431a8a2a8047044c011422780660742097caef0bbe01b2011c12f044e008c5154227837228ba011ca09004602fc10c81db03c628c451a803300d217642f086010baa089c51d8353171a261a113c18103420b2c6198106825f04bc0848133148a28ac51f847f1b1a087416b82db0046315c0d18a2d147628d419e831f09d62102011c023022628aa011c23f021228bc10e82c7148a008c51f8227148508fe5048b27146208fc11b89868227044c10e438180e6174a1a9ca0906a608fc0e8435386a60b1c10e4353941202fc0c08b27146200cc3848069145a17640d18601148e042c1a8c47d14890be610f807514690b360618d30859711dc01483dd062628fa164c1a50235089e063803d0443050c34e860a83cf03542fa41d988620e541fe41b78a520d42084c109149229140db8a3f07a6290a0e8cb27146106de086812f83ce0862086ca33021a28dc0db8a3501a2017c0978a3903a202ca086ca33044204341c2838105f1043611082c7148a017c6228a4701a22c4c12f81b7188e36142fa8a351476065c51581d9145a11f40864221948a017c0848c45148e048c515847d04422c4c12f81b7188e361451a8a3b032e0764168810d145908865228a49070a16cc1c08a3914760b2411885a9107904261f18a3f0e22157c51b81090b6907461448181033a066c0cb8199148e28ec5168a2b06e60c7c1658c3306a6199c302882e836f034402f8c31147602cc2fa8293030206740cb8a2b148e0b44619882f0c1219ac37181d1146204bc51c81b7059a28da0dbc26f036e2c4a0e8c1d1042208841138987946e257e2af8a48905f2954522482586ea06c2411c31f028d18c60c8805905a218c45a78b570c5e004410a46318016003431847c9830a061c3d1ca2b05d628ea189c48106b1075e0698a0901aa28bc52180b5062628cc0eb84e18e0e08620ebc0b501a6282452180d5145e0c4c51984e1147e075c10c44e181aa28bc0698a09030a015c52180b50f4612045d88a470bba14a417a41d7816a034c5048a4301aa28bc1898a33005206144ca83dd08ee075c5d88a470bb21b042704707932a10c42198435148228fc52381d71a890c4e03a8185051e08943838cd3086a0c4a39cc601043e0b1c175810b14551bd603780d6892b10d424a46858d321a543028cde801f291c007847b1489003e523867d07ca02d41ea8685001e002451c806b05be0b742ee8a33150e28ea342c1cb05fa019c09c4637830e0a34343452980ea0a445a743e58226018405981150a5201bc1f24529987a10cc2188a3f1a8a29021f2c115132a04e417182d9148610cc31b439f873e30b2016c063132a353c0348a31005a076c01a802b073e28f21acc5c9148d08e601986f883cf076c51881e700462e120f3c1e703c628d40f680d3146e09f413083e307c229242948d8b04722092166c37306b1042639c8a3307ca291451e86f5051608a41668a4318b61a0c3428aef0dc6042400882108e730a54068805f07a2315c10c821d164e28d415a8a3104fa2914097812304c228e4515823508fe208c2478baf17ed1c462da847f14891be606180688deb04bc51c43d381a2017c219805d0e72003c37c871107a602cc0c0819b147633bc51b812f0dea28e430585a90d661272388c4330e220f6239cc4330df20f54388c47f0b691be62198683169a2bbc34c86f50cb228da37ac0d100be04bc6228c47147202cc2fa8a471476)) (q (ReplayFast.packedGroup 6 0x282402b822b042a08941178a37149228c451c80d506fe290c517818500161a1c5a785d9169a191c0088a3d001200142e9820d0dde0f7c51f400b801e28ac10780d5145e061403a80730c56002a008c20f016a089c0358a08801b003c515820f016a089c5048057147606440068a37014628cc1688cd3046618b452480111461028e07d8a3b044e282410b8a310066083c0078a2b1486064405a8057043e28d429485dd0145003607d82271412003411b822b021228c40ed8a32801b083c05a82271412003c5158a3b032200346698a32801b03ec1138a09001a00cc322400d801e28ac51d8191044e282402b820f016a2cd407d8a3b001e28ac03a8003001a28d40a38a3103ba04240e885d91682075c10b8a3283af0b441084109844e2824115810883a3083c05a822700d228220a3c0fb001e28ac51d8227141208dc0a38a3305a21cba0a3c2f901f728ec0a38a3301f6290a0dec23703a1066e0ed839e81f7089c504800f14560b1c07d4147858e003c5158a3b0322083c05a82271412015c669862d046608ac5188a49146e004600586870ba617645db400b841e003c51580b5044e282403a800b146a2d2c1008aef147a177c323400f8022083c1138a090336083c008800f028e28fc2448cfc828f051c33e80111486003c23b8433059e0f620a3c20f044e282400881470337075c51941478bb2083c0088a43001e11dc05a8227141202ac1198225045e29245188a390c8e28f41008a3507be0a3c51f8433057a17ba055c20f016a08b2008c00f015628fc2448a47044e282451b80111466051c34c8a43086a1962055c00f08ee02ac2ec867d1846290410785e30d3a290c21983d50722066a055c227141228dc1698011801e045410e400f841e02d41138a09003e004408d80ab146e003c51982eb05be0bbc1748a3b14720a341b98241005a17642f086650baa0a6c0e8825f06e60a341638261146a078c12a831d06a9003e0558a3705b228fc00f801102360f94163820f016a089c5048057041208ac14580d7037a049403681470bb22d040078211001a17242d08b4f147634340c6821281570b6451f801f0022046c10780b5044e28240558a3b05d60b745198a39045e01b42ec85c9001d02ae16c8a3f003e004408d83e5058e0b8c51980ab059f14bc4af40ab841e02d41138a09052618b451880d5145e061c02b83d7015628f45248201059e28d2171c20f044e075c50442d9803e004408d820f044e26541a88a3701aa04e417182d911cd0d46113820f052a0b5e0e580d685a728cc11582d700d9088601a86f8841f083c1108a3e841f290c10782d314660a2c1138a0904560b5c00884330166018451583510e1e0bd21a8c19114760c7e0c9835885eb015c334420f841e28da110c06504410b4e0088b84859f14a43178c9c841f257c1138a09059e083c51942cf859e0044297891f147d0b3e1138a090442018c51982330e7908b6241822780de017c110c0110165084e0a98a2c841f00440eb8b84841708ec0e841d7843a2c9c518803301aa28bc5218057016a1f241058a39047601a42ee821918ae1c1c51a852903ae1e8a105c2c705be0b6c51580fb1475066e05a8d7f087d051e11582d7166d044e17a8a2b032210ba02dc1871049008e02f8cea803f009c0118a3f00b628b400f843b086e291c52080418976101a00fc221003e28ac0a38a470082044c51d814706b1044e00f8a2b041628cc0cd80d905a2044c2e94147803e28ac0c98023147e12040cd80d9044217cc089c05b145a009c012807500ee28d4520825d02a2101a02dc20b1466007c515818b00e6008c51f819b01b20884521843314ca174c02d8a468213086c519405b85a20bd2011ca43003e28ac1098a47004601060c882f48047009c1ee801f0046282408984771456066c06c810700b621945778a410bbe051c323806d146628f4119820e8047009c1ee8477003e28ac06c810907c228bc51e8185020e182c34e80410045084e089802707ba11dc00f8a2b00b2066c0c9843500b628240848a2f0d0a1bf202dc02707ba11dc00f8a2b03360364083805b0be5083e1ef8a48828f007c0128435148e086c15b8487075203ca055c2330425016e57780030741007e01380e901da007c00880b3041e28cc1a880b5028e28ec02d8a2d00e6066c2e48a47031e02ac363822707022902113c18f0946137a10ac011045a08cc51b8d851411051e113861301d228b40c6834b01d603640138025028e290410a8407146a12844114147804e0e1411080e9145a066c0c6820f1466016c07580ed06a2089c2e88613069603640128995042a28d42e1831f154a0d6c2c1814706ae0b4c1678503094a1b4c30c837902d90e160748a2d004e03ac07682270c260d2c06c8025148e0e045208a5d063e085451a4381880e100c26484be86a30d44523843b087228fc5208c1d07b90d461a88603147d0d4624483dc844f08840748a2d031a083c519805b00e6066c0558227148e290c2198431147e2904165c4891a8908fe2e18582844f10d45214221803e004405a80b2842b09746538256841f043c012821a8337066c105c025043106de6538cf30679066e00f8025002228cc145828f146e28d45a4825683032dd432c410d8312125207dc19100b2044c11380a30bb21774300810b08ee03ec51f8433036d) (q (ReplayFast.packedGroup 6 0x199424c86cd0f0119a664d86648ccf199427080630e622a2410685410abe32ac5364647861e1cc2270c2fd0f1a017c32384e10f26150439887890eae0c6c65d8cb1045a0abc3bb46658f2623ec588464780be151427046458b060ccc6a8429b867e0a6a31ac5510a7e304a318c36d156518be20686ec896f1314266845e849b12dc126433586820cd2316c431081a10f45b380828c5715542b1461388962492304c15d0f71180e3e6830b100117fe69389208beb0d141c745f38a12129a2f7cc910a0110862108bd4825f04bc08345d780e61c2a2e9c47d04e90cbe0d0832f0961146e28281f30a3513be2c48b7a809301241e7447595e209d2235c5590a8213bc0fc8c8288570ebc23581bc869310ac6768424853f112c09e829e84630d2411888150a820d2439282338b7e16f4600423186920e9c40788190462203422387e506821fd41578345100208cc329856f0f9908c611883a70b7e16e460f850108ea15e42c0812911ce0f9a118c3490fca0d1440087cd06160eb439283410fea16fc2de83c70a0213e440a82d503e614d411845d18b4213942e545b5823a140228dc5390a3515be1858cca8ad704f45af86490ca2196c30e8b5d06f22c82297c13d0929149e45587df027a228228fc1a302ad145e08a81330a2e00940728c4e894b02f425244ef89de149228cc027003a040a28bc115026634f4022810289e30e6c6b344ef97e207ec29644e180ca0fb21d3c5bf074d129620684a489af114460f44a58862179224ac34d159d0a4e1868ce285230a4c1488aac890f31ec25e44838af615d42c085a8859303ac164415982b2130a239c0fd020200aa1adc18306b5113e0c18cf88287031c0a141c3868e070a1e9c0751ad103060608d58845708ac1e94443886e333a0ecc40b03b110fe2198bac885f0a8c5c74413805e357a1fec47b18c90e860af8c16832f15541d0417f899e05fa0b7c16f032d0f960cf8b2c87b3133423a43d780be1dca1e9c295154d0e861a28cc6873f0c0c439438d89e61f3a1c2ccdb19a10e060668bd486ff0334628437380a22c721adc0b91b1109d60c58d56801f09d40074359899e14021abc1a101650d5626f86c10c410d462bc8d0685c7141429b849905c50c7e27784c71a0a30a43df43138aaa2f0217cc219164e143429342f5854e0bbe2a885410ac50b8e1718afe811301bc04480d685db0fbc5bf83ec844b0d1c11242eb82020f2423942e98ab62fba16ec5050a6500b616e870d10fe233c16e876309f2096c27f84cd116a22e4016856301aa02cc0dd8c7e805b0b7446587630a6a15044638505037a1b5c353802d117e2ef40898c3085cb162461042dd85ca21fc46784d9099a134426784c509ee22e43f188b51186112427488bf0932232c17482dd0e021a8435b8aff08ce2b5c3d584a885d314ec41b42e58ec614040ce887f119e02cc0e78c7e85c7318435242df81162bb216ec76309d222fc2c785ab0b9a0bf445882db89da2c1c2e4838c858f146463982c685b31f6c67a8837062222c216acc450ac50b4e269846e859f2f5c68142c7855e0b0a15fccf105ed0af62a88526853f0fdc56e854685370d7c69c880a828f04545928147193e2c8a147c433087d0a2e01d83b10cf60202130c1f50da2192c2b5851884032c1c00641e584020792123c185035d08f62bf82b7056a320c66042338a0a164c2b74231855e147a116c537197105660a98159034612f2113c411081e2b52112c31517e9087e1b785ca842f351c5998b96842b10e461c417d82fa012c0bd4213875e2472108c2d50bae14ca107c3450aaa3592105c0e302a9065e071819702a9082602580928403091c118823c83cb091c11e822f0446285a0cdc1f303360b120f1c55503c9076e6b185c0820b04142d541d78aa62b7a0e8c5550546158a0dec3af0a2d066e639851a828f014402381348227072c27f410986c62ef2082c58f0b1a164447a896d09d232342e6893a81f70fdc2098c6a8157018c0cd40a384ce2e4415f40a1878e11cc2be8882812b15dc2bc8b00806717fc07c402d8932328200fc57f0aee0bca008c435032a1a1a007c0cf009a02545a984d70b9e2d92006c3470715002e0638bbe800b089c0088005041e089c50480d5146e0a2c51981bd000a083c06a8a37051a28ec1448a35051628cc052800f1456002c51f80ab0bb20c4c39c400b800a0a3451d8289146a0a2c51980a5041e02d41138a09003e265410f82e505da239c23b802d0e721762002c00f041e02d41138a09000a002c0198c3d086a138452381131465002e0058a37044e2824115800d146500ce11380118016035c107400d801628dc11381bd1411002e007820f044e03540984005844e2824006800b1466001410e82db041628e2002c0fb001a002c5198011001e28ac10780b5044e282402b8b35000a00cc2e98a31058e085a008c07500e628d45168331167d002e005820f016a028c51b801106e20a7c00580aa8023002c006800f1456028418f801081f7003c5158193148e172400640118016004410740a1801e28ac10780b5044e282403a8073014228d451687350209028e005800d001e28ac10780b5044e282406a8a2f030a2a440828a39058e0dfc051807500e6113a051c00f1456083c06a8a2f030a004605a822705ea2822005c00d001e28ac10780b5044e) (ReplayFast.packedGroup 6 0xaa61588d6e84df1264223851283ab07341ac414d855205340578382829f053c0ea84c10b022aa20eac14f0985053605984ed1b19045e25a826f03a903ce15d845b022e053407941b38b3e02cc5d484f4801b0d940d9855d00190a9e0e482a70de90aa629a82db0aa20d4c24382a905d9123e5338a4b149e29f21a9c53509d22ef41a9851b09fd0e36264838c85b7121c2e682da855314d41548562890f14d41198485839a13fc1f7c5c90dc50fae298888285b70b6c29b853d109906a65b7802c834b06a40d2848e87d3014401543cb8b762d821ddc87903ea249a1b6c2b10e6107ee26281fa86a31dd413f42f9819a0a0a17bc15918190bce2ad84ee836b139419785ca82ff068c36b410f88e62ff2055c5870aae2b7a04acbbd09d205fc3334047821e02ac04a81b50a6a0f1c3b985bb0ab2300c5928777008e0faa15ec4cd047b1bf435b41fb8afa139424341278b1e163445e40ed8b1e16342e68932815706d42a880950b42161c29a810f024e148411e83bb0b0602ac1b68563070613845eb869f08bd02ae2c385a10a4214d411e858303f603b405582f305d907ee59382fa824f06d42a880950b42161c29a8cc10afe239c093836d0ac636141f441279982143410c877d0ed6049c2854119868a092a087c1b50b4214d415e85510a1a08644408531021e17242b1836d19fa02ca087c57f021e0bea04ac5a1036a14d42a88631047a02cc17780d305f207ec1e5811905ee0bec2e480948233161c29a81190d4a2fec24283ec83f714d41f7412589a2173a04ac11309fe049428d82fa808f2c9c02383c70b0e14d429281fb012a16ec3f58c03023e0d42292c5350a4907ee29a855903f614963b385248a1715fc285887707d51df6286801f8432007a3bbc12d07d51d9e29a8767021e1a923bacbed05051dae2bf876a8ee714d44a647678afe1d9a3b5c50d1b1d1d9e2bb82f785f20bda3b1c941124e24c44a1891b1272111c2f946fd8b420db4377453b898a17021c1c5350a7506d60da8383036a14dc29e8d928a771554263c4b50ac50e0e1c1853b0df90e0e2e6884a864f0c9c41a42db928214ec42541b586c614d464682db0dc60e0c6a1415988a6131c0ac80e3098502260da80b3096a0222179cb8905e51d5e1798ba905ed0d4e67e835309f11d3e29a873f8aa6096c16a83588e0f1c1c5af41db898a076a39ec2b71a5d1bf62e6894084970d8c37e40158496005239cc44916c62d7a0dbc2b3034e068c0db82fa8e6b2fcc17d470586be0cfc2d08c8d1ad61c12398c24f158d1c96156822c89e7162447b4361991a0c54279847906c11c46266870f8d6e1c362768acc8e170c8c0eb4709992a12b2383c13d11111bf62d083150da51bee36786db12b11be6225813d09b22c5a379c1e104051bbe27685ca89ab135460446e389da11e469a80b28dbb00340e181b301651b5e3a481550576204a0a8c4e502a1025e0678096862f0c5c0164017802e2e2a14dc01705350dce00b837288e7005c239446b802e11aa119c0170465051e00b814686af005c1ab42db802e0b6a369c0171a750b5600b82d4847b005c11e46c3802e2ffa100c01704011ade00b8b0e8d53005c67046a5802e2fc2342c017178d0d8600b83608cd7005c6ae4669802e1aa2333c0171a6d17be00b8c9e82b7005c0ad456f802e2f7a15cc017057114ce00b88688a63005c641451b802e30c2271c0171889138600b8c46896b005c5a44497802e2f620dac0170369122e00b8bae88f3005c58340b3802e02ca015c0170055117636e853287bb0da45de43bd802e13a45de836b022602ca1ccc4e51a821174260422586c60892078c0f109810e4e3468c768687005c2a984ed05be02ca191c4cf0aa6140457680cd16ee0d2400e8406862f0c5c29a85ac862f0fdc1d78c1485e30d2c19142d1868632ca0edc4e509f1054640585710af20d7c19f8c8f103a05440a784c5097a076c2a984b484a3154c57441f7877a0b4a07fc33102ad02c624583dc80cb0e4c1d8402380fa09b200bc023039a005a031c53903ed01860e68d4880bf10cc1ea40238046018418b82f1199a02c40118061062e0bc4032805f07ce0eb403184e10ece1eec28d8cb10db21df4329856e80c7008c030831700c5005e6a4801681631504032805f07d9005e1ac801680c713843e1401780ca017c1f68541002d0186011806500be0c6c2a283ec80470bc42e6802315ce0bc43b3830b0e7d008e17885cd09c62b9c178806500c6018402f87a7004604dc07a81ab0ece16bc3d680ff0eea0ab42cb8ba10c9202c41a582d114ea282c5388a7908f2127c37086ab0a620e6433e86ef14ed02c607a82f115ce1dd45d0864f0daa138c3d384cd0b1202c4032805f092e0dbc2f787dd07da0eb41e3874f0a6a33243dd40ff81fe1c943b380f50162018c0308351196209443be8d4116be2c243da44e395ce019403084e1004603d43338449088e1ed43d684e3091d199e032805f07ce0fb43e183ad0a6a150423487bb0d4a14146304665831206ba168c49700ca018c56282d10c8f11fc55f449780c2125c539847f15a113862e682f0892f01940318061158a29ea114c22914210bc63c686650b1a1384032806300c2199c3b582f106a219a43ab8cb10b921ddc3c78497055e14243c2866b0cca1b343c084470de61c0432385aa8cd7))))) (q (q (q (ReplayFast.packedGroup 6 0x14e440c423b903603dc4b5423592d203dc40c422f87263522114c2fd0b61088e111822f0452283a111c235044608ec50c438f8b7a0e3a215cb0303350e4e16a86cc85ef125c14142bf98a609fa0d4c2f70a220afc0d481ff03aa023a17bc225035314f417b85a50b9a302c0d4848485ef0afc28884d503fe023a15fc2f705fa0afc605832d865a145c1aec1cb01650bde17e860f0d220af417b886b088e1694023823d090a1f6416c42e3862220ca014c3730052318a0dac1b501f90a7e26783c105271b3460f83d90a020ea45a38426836b07540da41fb8ce22de20dac51101fa023c1ae81fe811f1734047862d003e22b436b81b5008e18b41dd801f011e1ff415e8927073215920dac30f1095012e0258d28811f18b40da8293011d06d636b82bd0b9a023c36b862d0353169c023886b0dfa02cc0e586550a620ebc28282e317a610aa0cdc3af08d1023e0cd808f0dae011c31685cd0fee245c37e88a50aca02cc24c891909d2044a078c1f104d5023e38880f10dae18b40da85cd195a136402383dd08b609bc0d481fb053e24a4495808f12490a7e07b8393042624d20fdc7f907261fea0dac0f10dae011c31685cd114e0f7445481a9072503c6078819b857a1b5a078c5cd036a1b5c023862d03360abc0788c7d03e61f2c0fd8c690db2194c232884483f70ebc42240f192561ffc07883af01ee1ce449e419b920e1fc44818507075e03dc0cd883e836b173401685070dae18b43ef88a10b4207ec45385af036a22a414f88aa83f700b4023882d0d9e2c540788526836b162422981fb03691b5e31680fc8c1f06ec65e4389871213ae2df8b6085bb14e416e4467899e119a260c30109d5115617f84ea83ef11540fb432b86561302086c0c7021917fe3828d16890b0a4c2ff400f8dbe003a1aec34509090a6e19f82b30536183c1ae463198be1b3c36582dc84970cfc125412b8a1204aa316c1cd16c213fc1f7c5bf07dd15f61af833f17050afe2c484510b4604546b382eb057e0f6c2f7455983e61c9216bc06f05ad086610c873c86a715641a940ed81da16aa2bbc0bd0c5914c6426830f115d0a4e14988428097012c3184527914a149c41488aa803f15dc00f86fd096a0bba170c44711d1007e170801f0a610b862bb81150b42161c6888d2b0afa15fc57586d705c2331236bc57f189d0bde43584990d21007e2bb83630aee0c546888d2b003d056617b8c0d113a0e740ac46d3833a125a35bc3630b421b4a352c5590b0e0492350c20d14a1159607b856517c616aa2bbc0fd0aa215042b18d1105ea15dc33386ef08f1195627484fe8c6f03dc5b18c70839f34fc23c41bb8376073a318c25d04fd184e39a8ca68c1f315c44245cf929e01f4445438583260e122afc06f05d9035e2af80d682632e941bf813081af035c059459592ae25ec1fb89828b231bec636455d83c22f0a22ec5070a12216a103c5390a0e081c22e45578aae23cc2c988fe8aaf16542cb89768a7b133c38743eb898a2d8200ec4030052009c00e86a507d514c62a885410436158a22bc45717f514ae58a8ad68a1b14344c141bd8a0a06f2292c6fd016514862c7858d12e106f61d78c4d0379144e2df8b0c8a1b2444127889484ff361c13f45038892084a13ec5a904f90e961d2849289fb13345794241859a34c405b8a5e839f073c059422f848208ec1178a9a800b00c4017800489eb02fc0d844ef90a60fdc42c4467868613f21ccc399124d08f6267823c8733126449840f18dfa131422d84e501e2100c1cc802702a5116e1b485d0835316342c7893281fb03f40d488e285b7140c29541a985b606a21cfc1ed04d506a6388839f01fa05342d281a9102e173444d88db08b620c43f385ab01ee1c0435084668353169440b85870b9a226c46d845b106223742a88d150b56111c47088d103521bfa233c8db08ce237222dc8db093223721cfc5a5102e1c4407e814d073e173446f889b11b60b6c285883111ba21bc24c826118ed0e7e2e688d911be236c16d8831072623720d4c50911d103f62e680fd005a302c0d487ff128e213c1068711125631c407b864908b6195424c839f189624d2270c56908d10e4e24c8392877b35f405942d388a20b4a07ec0fd077713a4089832d01650d4e2c38c9685b70cb42cf84e9077a087a07ec5cd01f906d60da858284372cec6c282ec81fb169440b80fd029a169410d831b0aa215042b18b3b16263614572421b8b4a0c6c050854105b607e410d83530932211c544893286a72114544892885b71504569426f925e0d4a07ec5a5102e1c44605826f115a1ff449380fd01ee194435382da84df0534388859109ea13bc13788a7093216ac57084e084df141c1568c7d04de0eea27ac591029a13d445488a709320e4c452850b8686096a27ac507055a31f40f9884504de211a07ec8ad0ffa31c449340a1814223c408080fd0d4913be454887b18ce24c2275c1f30675138663686f7105607c443144c3922e0fdc49243678b9a24d20dbc367036d0d0e2728342851f031c14741b58af606d207fc1a101fd0cb62758d8c85cf0cb424142c985ce0b22260c3311ad508462ca8210890f063c30740c5818a18da005c1890015108e066842288b7053401682c10b220ab458f85aa86cb15541724159880605620dac581036a35021a9c61312450b6e4988467124d) (ReplayFast.packedGroup 6 0x79c50d8aaf00ae00bc15485d700222a1455a80e9030201a2074c0e9143600bc5578abd016a08ac5da85db0bce0a4c0ad42a9805e2af405a85d90d2a01a421e822b052710441ef8ab68503286c0178057155e01c455e8435016a10342bb843d0be2097c131869504462ab42eb801118862a141988ab480df01c455e8ac1086a0a04037800a85032af405a85d90d2a10f42088ab707c22ecc50d406f80ae01bc50d425994d609461138aba846b059459e87ec844f05740b08a8501c62da2112c7b91509083e4ce88d504be072e1318a9d03772bf455641ad8b922ad20cdc1ad156905b65da8a1a82b7020c040826302ba312455641578d2a2a7a055c0fd129624041a689148143112407b8560812b028460588cd012a1c4411a4095919a225c12c80951292055c4b488cd112e302c40c80ab058a193c32886d50c7e18740b6895b099a233444b815b052505b603e802306f605b20adc3ad079a1d3c664898082af02544a488cd112e302c40c80ab02ae0b14327863f02b606ac1bd802306b2256a0adcc0b103202ac16286510d4e187460c816d12b601e412883ad1a5a096c272897c82af233412c88968143055c1a080a1069615540ad84cf06862ac20adc15b11fe261446681570aaa0d04172896901420d2c055895b0336172c2bd8571066e336429d813b103225f44148bab18e1066e050895b130a02544a484e509da25f420284b501660fdc0e5837706f22a5a0adc98502ae0d04050834b08b632a465187e112fa04ec26c834304922b8c4ad415781420d2c04a894912260d3447f85d119461bf44be8985068612d40ad895b080a20640ab83f7027a0ddc54640a18142059e2e4835c814302840b38968814302844c0885f0aaa162411784cd0a6a2fbc48988cd015607cc1578c7d1309059e050898110be302c40c80ab02ce14d446681f301ee0b1432786d518da26120b3c85f0aaa158c14a8021046614ec4be8449119a02544a480ab03e603dc16286510c961a9c337819b06fa256c0d58466814315041198c0b103202844b4846b00320bbc15285870aaa02ac29d897d08922024267895b003a024c1138525119a18dc47f40ab90be02542938948812b02ac489835f012a06ec5f340ab812a02ac0acc54103a102ae4668981130a02ac0ac83f1070e025415189690a0e059c47f82b1041e0eb467d842d144a08d429a82c6841f025415183450faa2bec40c82fd0c0d05664c08985041e2334326816702b223fa107c6e5190902ae4c080ab119a0254107897d0aaa0a8c0b388ff056213cc40c813d044a2d74192834b04920b62112c16711fe197432681598982217a0a8c58909f902ae04a834505e5025661b816711fe23341568095130232240a880ab03aa256a0a8c29f012a26044c285071912059c47f88cd055a225c61b881912b601f40a8897d07ee105c1d682f112ee155c1ec844b01ea0a020a8cc3702a20562055c40912d208d467d82c31a16194428e86a709c102564c283eb12fa059c47f88cd186e206444b8095122604f415482250cb9025644b8551012a25dc61b881907d625f42c388cd02ce23fc3e084af067e324c05584cd12b608d403e83f710be1a4c0f7864f0c92194431f868f162a1874136826b082a31ac0b682fb8512043204ac3eb12fa02544ad82fb187e244a17dc897186e206403e88cd02ce23fc09e8c5d099a25a45f582250c310bc61d684d719f50896326869310bd059e112881905f6256c1258913119a0abc17886490ca2196c30e83c302ce04f41b0897c8787233415e823485e3046444b824b1226233415781471006217a0b3c2f102cd0e1e0f9885e85f70bec42f824b1226261408c8897119a051c68c85070786260217dc119112e0d8c4668985062a092c4898147070e217c14a844684b307bc42f416b967e120c646825d04b20bec0d381dd17ce125c0cb416782ce05ac0d5807d17ce225a293c147060a23fa28bc5dd1769140e3f780f711dd13ae42988b703de221a1aec4ff1b1a0d72200c4bb0801135641384a71ab6321c43644a790ba356c44a445f96322d7a229c299088f07bc68f4005800a01aa183c147060d10ee0a38816867b0ae419e41e18b06078407786a8865b02fc03642d997ce0d1416c42238446288a113c22714c2298a193c1f110790c46057836e861b10c420587028617180433e84810876284c6744229806a01ac6ba80bf1525086615b8b0a83f32ae421d8ac0837b06e41ae41a9837a08a20a3c1a905fa15040a3846b004e00640fc85a104310be64358c4085c70b8c6914219843200aa16cc2f906a106a60d482fd061606f42d88228859f359c1ed8472828f06a417e82d906160b3c0de8147003d0b3e60581a906160b640de801f17ae2c942c382fd0b421bf415e80b3059e072c34f845f0fd604e2171cd21061a0b8a16ccc0b05fa0b642d7832c85b31bf416c80b30a82157a16cc2d906170bf422342d983521674114c85d11920c2c4a241bd864e0c4418788ac835308a40d482fd0dfa076c22382d9118a302c15e823d117602cc2428449039601bc28b813905da233407a853503790b6660581a90452076c17e844717461bf43018453057a08f4620838305b2121407b850288d3141c2534453835208a417e84470c06076c5d18c87057a08f4620848501ee112421582d8888f13ac35b43938f9a)) (q (ReplayFast.packedGroup 6 0x34450d899d001700242bf857b0b0227cc12f826300b5000e0048abd08ee000c55b8059143635d42ec85df0bc619f430086710c4e1a7421f8ab9091229c40058275156a2a146bb819101de29ac0538a8f02de128425d8a1d1575029e541830d02ba1ee455d405980062adc23b80b501a6032c0688059155e295c5478ab909122afc5388185046a29ac02280a70bd217ac30286af0c4e09d424d8247150a11840ae8ac8814f00242bd8abd13e6294c5e5815d02c2097c1318a85155a0cac67b405980062adc0658a5700762af42088477087e19fc34485e701fd000e23b8abd000602a4053843308622ae455d83df091229c41f080090afe15ec2c080b5015e27cc50d8059151e125c2718a57155e090c017812f053a037c12f8263150a016e3228aac80b3286c02c85d90bbe180431386f104ea2a0c06c86091509016650d8bb5065a295c067824280071724001400b88ee002413a8a811509000e23b80090afe15ec2c08abd13e62ad40018a5700162a3c06884e314362abc1468011031a06445428a7109122ae45da85d90cfa017c6118391157610040f0840902b5004650d805700e202d4343816c80172ad40058a1b01a6000c16b400b830e000c52b807108ee002405a8057005e352c6c185d90bbe1804343862705220d3c1ad8a8302162a140ae8a7106662b6a001cabd016a032c06780cd14362abc5478375030e352c001806e80132af402c8ab90866004452b80091436033454780cf155e002c02d8d83000606b4037c057018a055a02dc01114ae033454780cf155e002c05a85df0c4e172402d8ab480b3016455b80091436004452b80cd151e033c557800b07be2b0c12180c10bc2175407440598012286c0088a57019a2a3c55e80cf155e002c03782290bbe178c313869d061a2aec02c80a709ea04361ba81ac802306ec005810d151e138c5578009143600444ce41cb88622aea0ddc409037504360048a1b005e002c55e8d830bb6177c2f185e70c4e1a741ad8a8503962adc0f38409081a04320f3cabd016a02bc3d98081087a29ac21882508397002450d802f1b06178c34e85db0bce2af400580af0822294c18687b304b1060e1138a6a8013002c55e80b5015e032c0688a57151e002455b8411030605740b2816114d62a14113820b1576128421881fb1439060e0658a57157a002455b841101a22a3c05a8a530bd617b4313869d087a029c6a3400980120f8455c40098196295c0688a8f157e002c55e81cb156e0024204840d15760e74652840109422a140b0818304420e840a28a6b01be079a110c6150d3a050a004cabd0866034454780cb14ae2afc005828f0d321a5c5a686890bce1ecc53580ff00120f5410ac47f03cf047c53840ff8196295c0688a8f0f6629ac05a80af010203fc0ae8161094207761058a848397034454780cb14ae2af4208828f0d322d3433b8c5b153229c408f8a6a82b72abc54e815b16d623520ddcabd0016103455d824d13e631ec11f4193950a04366a98aba81ff02d405787b30102110c12c40e98c6606b2037c0cb14362ae405a803500d6178c34e8abd086601ba02ecd451575004612f82650395002e55e8ac1086a004455c800b14ae017454780d101aa286c557802f010a2aec20682810aee0a5c2f8408581a2286c01780d5155e2af421a80b5010a10f42f886970446179c376825f04c606ea042c1d915790176038805d157a043455e843501fe286c0698aaf051a0a2455a8aad03261a6434b8b4d0d12179c0428abb072e1034611821507f6120454284a114e20cc41f24085957a02d40ec88d5153a077457e825d04be0cc4074808483b310242088403073a2ada0c9c06f157903fe0c48abd086a02d428b86990d8a10f4204840d08222aec55b80ff194905b62ec8bb4811b1774068816c8017004455c8ac100162b0455d8077019a2a3c0678aaf00ba2af404682fb1559023606780cb157a02345b8815b9436088c11c8a9c8017002c046c5e30d3a0232005cabd086a02d40058440811b2af421a806f816a1102005c0cd151e032c50d8abd016a002c0678aaf13e60a3455a806f08061714351406f819e2abc1448aad0196286c0ad8abc80232af45608435002201bc55d83a3011a295c06580cf14362abc1448059155a1a6420185dd02b7022c20d8afd156e088c110408d958200440378abb157a10d404685ed0d3a0162046cac1002201bc55d83a3011a286c06980d1155e2a3c1448aad0806102457b88d50f66132454e8a6b1ac207741f4408d80de2aec0528abd086a02d45da85d90bc61b0434e808c81ff128426f40e982c22a12037cabd086a01bc34c86970bba19dc34485e701d22abc06780d302da295a074cabd051a0a2455a8aad01d2295c07f8ab707be056c0c0c3e1143503fe50e8a530942128c0ae80ff1509056e115841281d3032c50d80e901822b0a074cabd0a6a0f7c55b8035081608841ca81d9076608dc2c8406f957a02d421e840d14ae033c32c8aae80232af456084350022295c06580cf019a2abc32c8a1b151e2af405a800a80b32af405a843d08120162005c0570d321a542ee800b000601aa02ccaf913e631ec22b8d4480232af45608435016a01c40088a7100b2064c34385f90d2a19b421e8409081a2aec57c84a109ba01a623e8abe802301c455e8ac1086a02d40378a8f01a2) (q (ReplayFast.packedGroup 6 0x36452b8209001e2af206fc011157a000410480c30189003e00083e107be286c56180c3018a1a642ee806d001e326206cc0e114e2038c54283e114362ed406ac5d90c0209d423b8bc481a727cc13c40cf802201646ba8b750e05032e05f8b6d035d00460088a5702ea3042062c409083602a60e5843c805f02dc5da802f0bbe2b043138664802302a454281c1151e004450d80b702ba00045da85df0c4e06bc0c38357156902a60e08a8f0022286c054835a818312846524011802213440d58500815b0614123847f01021882054c5170c4901a60348ac0814b0704547408d976a02dc5dc408581c21d92041c40d14ad020633e860107aa004c083406f818e0004104840908362aec03b8431087a1a642ee8bb1153a2d4c557848b00de2ad2017c0c7005e2ed42ed85df0bce189c0408c3b06b610240c9407f8252286a034c48b1569003e0f2827b001d019e0d1805d800202ca02dc475087d016600084090822015e1048a5680ab0c3402e4051976a177c2f186270d3a014423d847f158229c408e8a8f06b60a3c542840d08022aea028c4cb0d62126a022c4270d922d4201ccd7508160e5465b85da802304a45474009817a00e2003c43509c62b02001c41105150006000800314ad00060008ac100122a3c0c48abd086a02d4008843d0d36189c0d7804514d600245478007015e05740b081dc80232af42088011156d011655e8001158200245478435016a00dc0b28045156e004401ccb9b010100460038abd08121034005cca5157500260008ac1001202bc24b80d514ae2abc0088a6b00721844028825f04c6002c5568a85031e07a412a816301ba2df2028c0390bd202bc24b8a5701a2286c0178007157a02d45e5862f01062adc55d8409194900e60578497011a295a008c0af092e295c0688a1b005e03540038001158200242bd8581157a27cc072816f150a063c008803903be0dcc1c880510486080c0fe85110a46097c55b8411179619ec1d94051801202bc24b8a5700e2034450d802f01aa2abc55e8001158210d4120828d05122ad41738aac807302bc24b8a5701a2286c01780d5155e2af405a8223153a104c13285db0bce18bc04181d91575004606a8aaf015e125c52b80d114362af4028805304462a7455b841304ca2dac5e54007800200242c08abd094200440038a85097e16ec2df84c90072295c0b08163151e29ac06880d5155e0154028805304462a741438ab704ca104440f4055801212840088007150a00e452b816314d603940008a7f02ba040a01cc001001212840038a7f150a00440ae80cd151e057c53580e50ec9001e008815d157a00045608435001202bc077832f02a62ad41998195155a001c52b80cb019e033450d8aaf151e0f4c1ba862709e9001e004801102ba0cbc55a80ef015e054c1998aad00022b040ca8abd086a02d40038aaf01a6286c02b85170a51001e004801102ba03bc057815306662ab403a832f156a0a440008ac1032a02d414a82630072286c0688a8f000e209201ccabd00022b0421a80090afe15ec2c080b513e6019c02b802f059a12942f28223157610440f08ab6802300e454780d501a2000c52b8001158200440528281010a2aea008c0b5157a000456084350006295c01c8a8f01a2035455780590012137423b805514e20b2455a828d00210166363869b088101560008069158101162088b9b14a500e60008ac1031202d40d7800780022b040c48abd086a0d52001c001019a13fa000c009016a000c02c8a8f015a000455b8039143608a42ef8627035e000455b80590072286c11485df0c4e00240018a8f015a02d40038a57019e2abc08681b0800f000455b80590072286c11485d90ce2001c5478009157a02bc0b080a9150a2aec07781550942287201cc007000201645478009015e032c52b803902c205945428a6b01de0554022889d0205001e0008ab70012000c02c8a8f015a2af405a815d000e05740008ab70012000c02c8a8f015a02d450d8b59045100e60008ab70012000c02c8a8f015a2af405a800781a6032c5578a5714a617ac31385c90335000602d8a1b0196295c0698aaf0012000c02c8a8f015a2af405a80af007205740b080a9150a2aec00584b1086215dc18e83330002001c31c8aac8073016c50d80cb14ae00240018059151e02b455e8d470c521a7402a803907360e7455c8abb081a0a3a02acabd00b22a3c0048003015a351c31185e700b6286c0658a5701a62abc05a807f01020154206839d157502b60c38185156a0b2453840398196295c004857b0b0227cc01c8037153a29ac07283d680b70164033805b026d02a60b28182814f113c542405b80ce016409c8009000602bc075811b056a0b2455a8059151e2af402980ad0bde2aec03b843100b605741dc8b4480b7061c55e8d4700de18945578517019e295a02cc059156e138c55780af092e295c0688a1b157a016c204840d100e2aea02ac00904be09941318a9d155a077c02a82b904a9016e5da85db0bce00bc004857b0b0202d44f9899d11aa020412f826300162a740ae8aad150a077c02a8b9d04aa058c15c83bf0a3229aa02cc4e3155e02bc24b8a5701a2286c004857b0b022af405a89f3082201645428a21133a058c12f826514d62a74072805106e62e741c88511197d0166057849714ae2af420884e3155e) (ReplayFast.packedGroup 6 0xc52b841b083e00241f1800714d62a7455f8ab708c629a4561852d0b6614540a68964801300d40018a57001210740694009800e29ac0018a57006a106c55b8abd14d2107c204802f150a037400089f3006e02440048179151d00de0038a6b157e118c01f8043009a286c54e8d750bb619d459883b5154607d44104035942a201c55b800714d600bc54280dd0006295c55f8001012605745cb85fb0c1a002454784050942051404f818b0bfa29c4019c123143500be0178067158100be55e800314ae2afc0038a6b005e00cc0b88a8f0312031c0d786250c0a3354538819f00b900ce0018a5707e22af400984d9174a107427c402f8006295c1f88abd0026010c55f8435000e29ac000815d174a102420d8ab7007e118c017843d0d322d3430286770d5e0ff466a83b1076a127c55c8a71072206d405885ef0ead00be55e8abf0006295c0ae83f100262e9420d8ab7000e29ac01f840916a210d409d809d0136031c0648a8f155e048c1388b5314e22ab454e847d03a60e1422687088027286c06180128007000c00b8a8e803b2b04004c03d034e0172001c00714d6000400181630011005e0038a6b02ca000a009cabf1576001c5358a1b006201ac2ec85df0cfa1ac40098ab708c60ff424d8ab908ee3512009cabd143610d40038a6b006201ac2f1869d087a102465284a114362afc55e800714d600c403585d90c02335453880130d8210d401a8ab908f6136a009c00714d606640cf80a7151d002600b8a84800b048c5474003957a02f40038a6b006e2afc0028ab708c6294c00185e9002600ca002cabd000e29ac01b8005157610342188008800b001455e800714d600dc00e8ac1086a2aac0c0401d800a2af400e8a8f005e060200ec005073606040038a6b006e2ed4046840915f2100425080451509001655e80bd000e29ac01b8079157210cc0048409081a2aec1ce8053151e015420c8401049a329454284710942007450d8045000900761ce801d0091015655e8ab908662b04555844114361a54185812314e1014e219800714d600dc004840d1576102405e81430d36189c0d7835b03122a142008ac080a335dc6748068808b001c535816301ba176430681450002063428d8ab4807b06ac003813280770ff44498b96804f11ec55f400b80160f8455e8a1b0186001c535803100d617642ef86010c4e009c01ac001123d009e55f800714d6009c56084ff19aa06645384027800e29ac0d3819d034629c45478a8502be091a008cd7516ea0c32005c00714d62adc55e8001157e002c53880db00222a3c27f8185042e05940af8a57150a068c5268500802306e4003800b026a070455b8abf000e29ac23183e3158616cc0a6880d0e9e0e0c5d285cf14ad002e0058123156e2af450d8d750bc61a7402a400b982213fc5478ab7157e001c53584630272002c1f18ac30b660534406400b834e001c535800102ca057c52b8a850086024c5268b990089001e008800b156e009c53880e1157a016401a811f1436001c01e4035899a16d2013cabd0076286c01a80e3150a009c55c800b156e03546ba403b806a009c55c8bc50252195201ac035150a062c0288a8f00162adc0088001157a0164063805314ae00ec0b08ba680a70d641044051800201443618ac080a300d45428abf08fa174c3058aef0d66177c24d846100fe00445da803d8eca295a01ac0350002005a01ac06709fd009e0058abf0022009c23084cd08de039c01a8a7108fe3534355867d0c020c2c61182751582089455d4035804e002c44e8461156e0044000811d17e62a3c542811f143600d405f806b0bb6177c33a862700ca0d6c2048056804f00440138a57007a0214538403d807a0004008802714ae2ca42ad84cf157e002c55b83d108fe2af421283e700b62a1409480e30f7213fa01ec0010022082452b8027957a2afc0058ab7002210cc02c80bd019e10f450d8699023e2d3462d8a708017009c26784c500a22ae401e800a80a3009c236801101b22d1201ec0110002009c2108a57098a2afc21b839700a2286c08f8a71025211fc54783d5030a02e40568683085205845778627150a00f466b820b069e068455a4051886e004400080270842295c5da85e30d3a01bc55e4027957a01b455c8abf0022000421980270d321a542ee80511576014c52b8bb51436047c0948a71151e11fc0c2808080a7106c104402780da2ae40138083157e10cc029801102e6286c06180df00de10f452b8abb08122ed41e785df07da189c3588523011e127423d847f158229c4200811d150a0d6c547408388660044000839d1576014434c806f143604a41db8a8f17aa020c147406f8186037c041843c80a32afc0088b4d0bba308c23d847f042a2b045388a1b023a2ed4547806f14ad009e008800100a2009c1ce81f715762f5452b840d000e02dc50d405188c22ae40088001016e286c02886990bba2ed452b83c1041101460618abf0866037c21e8a570812014205bc46115722afc219821509360f0435586af0cfa1a6432c8c23155e2aec6c28ca50252139a036c181157a01b452b80d9000e10242068c291575001e5da85e30d3a177c31385db0bce02dc008843d086a10c45608abb0f72083c5428aaf06b6001c547406d80222af40b98a1b0186037c34c85dd176201b454e8b5307be090a06cc0110002)))) (q (q (ReplayFast.packedGroup 6 0xaa014cb1b0cae0c7c2cf83b908a20bac249811117e600a4015c02b05723152014c59f08a2124c0d282eb1636195c01283a70b1216a413f85bb17fa048408e836f0cd20e3a012cd670052012c01285a308a216241ed855c80532c6c32b8d67007a0e6c22885890b46009402583a70052296a01ec6571636045401285a3074e11442c48c0508de04042dd827f007a314c23940298aaa00a2029cc05079200aa025c451078e307a014c50f0aba006c15f4025804a0ad41678c06804b2c6c01282b7056a0acc2d183a708a216241698c0508de00a42dd804a804b0f2415a82b709e200aa00cc02500322c143424051802a07fa026c04d00c2013e02682bd01f9013602684990c5a0714027862d01fa013424c814d00a217340ed86fd18162494261808f016607b40898c6d09b214ac36740518c5a08f407e404f8c5a0054027404d8c5a00540a680fd06ce0134027c5cd0731013661a81db0b9a248c137823d181624643fd80f704250126016814d18d9011628284c103e614e463a40438c5a0c1a020c14710e100fe0bf851e807b11641d2403b8aa62bb201cc0f7089204f438389630509009e2288c6f004e0474248403786d20acc40984b90fd1000610e8000806b07d4283824f0a922d6a00bc01710e900ce26782e88063165c050402f828e2184018802c802b076c00a4027899a13ea00ac35d0a82005200fc2b30c25005600a855109da131a00ac543006a007c27484d9004e06f42a88587006613b404a80370166172405a801510b222444a988c512fe114c0f78299121e345440880230c7a193416280f71a92258200ac095004e00e42c981bd0aa2161c225801510a622dc4ae888709d61424229829912163454402802f058a03dc6a4894e805f193c324863f162a1b8413484a9055609241944015804e025401c844b0aa2161c2f9802d0f8e1f14430889903de0a6401d8ad709520fcc1fa803d0c9e18fc011826904da206c206840f00f63454017813f0282005201ec02d03de06f42a88587058a32bc48a8d151a9208ea01dc1ef0aa2161c35c86bb0c9a18fc6578023122a345440d403998f225444b78857118225e444785f30a1215b42a38c25100500de4a5893f126e04ac4904033806a10ea00fc70f07de03f40198027003e1c3c268809909d206f42c384ed0b422f5c59284b707ae035a019c4e90aa2158c10d85510066158a01ac2ef006713b423c403186022402017c9151216243407d890e804f150439f401d8a06227a005c1470015004e27b835c802300742648011002605241ff8041173e17241e2833c80431f9440d88150fde344c3e6401d871a0044009814907fe01042e4833d010e02ca00bc32711f90046009801109760522008c0110026095c0f581e902920ea42e485c3066e16e42c140138aa6339426480110aa6005c1688012802f154c672857302960044264855300270d2406684c90a0100462a984c9068200440a785c100420ef4008855309920d042e08013002e09cc6724017804215d41a0855305060cd4045848a8023004c1a085530992005c2e083410aea008455480b30116004200bc0130682154c15d8aa9016612d40458287099220246844013829213241a085531a3612f2008c3410aa60a0c1438b9f04a61aa2007c1ed0b21002e5738816801308745504007854615541a28363191a16845f3819d02d60bda002c5091a31000e430885309de1a2a000c005151e003c204800b156e000455e80031576103452b83810736013c0048a1b000e29ac01880c300d6176c598815d06fe2a1406e80f908c2108c1e7400f8012286c0038a6b00622af4061806b0bc61a7400180a880172afc0038a6b0012286c01880031576118c01c8abc801300041f08abf157a00040018abb000e29ac55b803f072a102c23183b10cf21ac41f18ac3029a127a000cab900120014547800100062aec21b8abd0066001454780031576001c5358031018600440358ab70bc61a7421e8409081a0e0452b4009800a0292000cab914e2191c538800315762ae4611800714d6036c000868315de0142002c01d157a031c0018abb0872001c5358005156e00fc1ca840b087a1a6433b8a8b157d00160028ab9002e295c00e8abd0312001c535800107c2286c004800f0025001600b8a57003a2af4063818900062aec000839700162adc55f847b00be1a0c5a686270d3200146a3400b80062aec1cb801d157a031c21c840b087a1a640058b4d00bd004e0ae8bd48017009c00e40098062032a002c15d018a2f52001c013006a000c1f08ab68007000c0ae8013005e2a140048ac1031e001c53580dd157e2e5c2fd860119aa29c455e82170009000e01a800314ae004c0218009158200bc5428abf000e29ac0008093083629a455b8463006e126c23b800a806f001c53580dd0d5a1aac5988601172e33540af8036806b000c52b8013008600245608abf000e29ac0008ab908f600d4049840908362af455b843f1af62a6201ac00915822afc55c847b03f2001c535802f150a03740018a5702ba00ec55b841b0182121a009c00915820fc40098abc8013001c535800314ae2afc01a840908362af455b8009143635d42ed867515322ae41658134801300d40018a5708362adc55e8409157e001c535800915722a6433986770cfa1a6462d828f006f00145384009806a) (ReplayFast.packedGroup 6 0x229c17c8261091a1c04021404d921215943f94043809a011c0a383bb0085013602a8047028e001c084804d0b56159c2c7858d024e22344ba801512aa148202ac5a1053632b4023814709d2010e02780ec8007000c2fb404192ba221c127890a8017002c184830500820bf40218ae71165010e17e860f0632002c020830910da010c00583090082232402a85350c62025202ac00b0082010c184814705fa16cc21d88c9012a074429c820d03fe1354004404380160c24182804105fa0164459853f0b65002e020814705fa010c44f8319001501061878d250602051c02a887500820bf43074055828e0c0402081ef00aa0d7c1a588d7055e24041278d0f0cbe18fc1358079054e199a02cc2f50cce0152029c059002a014c2a2897b0e22231442c81f312fe14f402e405380b2005402d887f0aaa154c462897f12f622440fa8053077601746a480b301a20bb202ec95312c21f5c605881080a7014c04a405b80b2005443f897b045e016a029c8c510b2014c0f980250d9e1b64365865305ba2d6c47c890f0b4206dc656405b92fe0eec3e88095077625bc2c988c510b207cc29c80630b222d5447c8249055e243c11987e080b318b402c805b0b9a005449c405b8b9a22ac48282af11561694171893b045a07cc424405980b2005407e805b0b9a24e202dc05b0b9a22aa02dc0470b4a0b8c2e6887d04c20f74380804f0209016607e83410b420da43f08c571816007a02bc02d03e6260a029c05310b1015617e8d25087607341c44053828e23e418088c48057051c45b8853060223aa009c01317b900a61d78c0f1051009e2aa82de804b14e466e4011916e1f9403e886c8007000c2e6862d0eb200543c580110e3a01cc03b879100a62f843a386e906261af43c18bdb004900463c880110e8e1d64029802a8023009c3ac8075005201cc02a8bcf0ef200443c380570f06134c2c487dc80ab1d6400a878b03e61cca015c0150f1500a6001814706061db2013c00302ba00543c581b5008e023c0f680750b221e42001c003004e1ccc00180270eb2016c3b680550e8e01c403a869303de2e4a001c05500061d0c0018055005200543a5859d0e8a1ca425784550a72193c36a8cdc800701c403a802b00b206ac001861b0c7e005439d8be90e59000e001807300e2352439b8beb0e590166001807300e205a403880750c3618fc1cf86190c9a00ac02d872f00521cb43e986350e7500ae02c81ef03e200aa02cc29900b6000c039807100ea099c320861d00be06ac02e8beb00b235243b7405f8006190430e807300e205a202ec29900e201d4133863b162a01cc03b81ab03b61d7c5ed8d490eb9016e2ce8028800700a4001805b0b3a1c6202dc00300aa1c54013871d0e2e1c4c02cc2ff055a01c403a829903de028a02bc07300ee01c435a40558052076c2c2800300e601dc038820500ae13345f784f909b2015435f84ab0e421d7c3bd872b0cc2187402c4055840a015c0148585099a2fbc001802700e6187c331805500b61cac24a859d0ea5016e03980710e3601660b481ab1a91015e039807700ea015c30c861b0c2e19343738b1500b22f6c25685690a9e1e9202cc02903b6000c01387210f0e1d7c3cf80f7174216743b8405783b6000c039807100b2015c390875f17d61e7a02cc003004e01cc038871d0eb22fac3c140578052000c03980770b3a015c38b871f0e321c4c5ed86b90c9a115400a872280af01cc03b807102d206ac02b84ab09b213fa02bc0290b3a1ae432680570eba1cdc3b78455002a1e8202bc6bf0cc60814014858500e601c403a8beb0ea62b643aa834115be1d6c18b802a80ab1d64395877880971fa42598cac805700543b0402980aa00543de802900e601dc5ed84ab0f52136436640038096000c31d86db002a00aa001c04b00061d44013879500e200543de8c810e81000e0ed804b0f6e000c35d86e70f8e012c0ae823117c20d4c3de40298d761b9c0144003809601cc03b8bdb0f52000c41d87ae80970814268803d8a8a140416a835c804f0c6402587270f8e009c3d4876900e601c45f5861b0dce152a013c04b0e4e009c3a887c700b21ef42c3820500e601dc0388075099a324c3b4877f1ae2197c31f868f0dce00f413582db0a99009e02c87bd0b0e08140398077068a14ec3db805b0d7a015c25684ab0f52112c26c84cd0f5e1ec4013405b8f8e1ba42a54059840a1f1c5f086e900b21d4402b81510f5101665f086eb0c861d04038807501e1015e025872700e601c430e8beb0ed1012e02587c680ab076c3db404b8ed2012c02b87bd17c21bac331872b00a9015e352804b0ea21f1c3a0876900e201d40f780570c7609aa02bc0730cb635c402ac35f0efd014e03880750f31012e36e81c709a2073a01ec3ad00ee01c403a8be90f7a34741e6879c80571ef4014cbe10f8d00960ed878680470a64011401996e60a1a001c4d70b3e114458d86570006006417583a70b12314c2aa827e80070ee4087801900060ee422882eb1636195c1d385bb08da09fc029825d02220e9c22882eb1636195c29980f3026212d41434019878e114417585890b3e1bca001c3c708a20bac2c4859f0de62c6c32b831f0b3e0ee41e383ad08a20bac0128589011e00a41ef83e10b5a00640d98311054209f410e8079048a000c22e88608033167c1b5801902aa)) (q (ReplayFast.packedGroup 6 0x5c01f8015000a001c28380530b962ef465180010086012c266800e802f21fc0ed8053000e1c4400083bb00a2059c0274013800e141c1dd804d007e010c266800f00230af4025400f8896011c4b38a0d0cba01241898027005e14bc00f400d86ba13b41dd800d00a6001c0078043008e00fc24285070166302c01780f70ad600c400f804b0016144c008400f801e13641ae400f889211a2006c25b00520d6401d834302ee0c8a004c00702b200141a282a30aaa00245128535001a30ac007801a801b002400e866717ce1b0c000866a80130a8c00685f505fa00641a5834502b200142aa85630a6a1a0432780550a0e0c5401180af011232d40108009005a00941088012801300242328c71002d008e3338018801b155415181bf03920032007c249001d00665f381c917ce0a8c2aa86dd001b0d1402e801880130184006811900460564002804500a900160048004809f0024027404180120102015c00900550086004802080ab002404a405180121f42026c009129d012e00488ea809300244434047801222da021c00912a100fe0048920806f00243cd402f80122012016c00911450096004889e80470024477401f8012242a00bc00911ad004e0048838801b002442a4007802a00244308057005e00140168007122a2d6c32786d5004a0252003c009000e252c0168c0b06be017404a8be7008a010c480400b8b420da465181b705660d046538015004e1d24025804d02a9001e0168bbb000e002c1b482b30b42302c0ed800d066a315c00f400d805a2eec003800b181600442df870e801700240168bbb000e302c40d8901001625ac11d8c710ca21a9c0ed80531a5a00240ed8c0b002a00141d7895d002e00fa005c009005a24045dd800703b616bc266805312f2112c00a8027000a2264506805f0129001e004802d122a0abc1b88c0b1036076c02980070b5e13344bc856b01ea0af467f870d015615e437c821e800f00240ed8053005a302c40d800712d5002636b82bd0011001629e8957000a06a40ed80531816205438889650002002c2248911001a23f41b4804f130500366058815119200144a281db00a606a4388800b1222014444a853d12ca255c638864f0c7e21742538022801723244b28007800200e2002c00713060034488885d001602544648895000a2172006c007112a0dc4009824b12ae017400688fd012a32d440a8097043a01f442e84a703fe1a82003c2a30afa001c47e88c9122200dc4c183bb12e6025428484cd12ca000402c80490c9207b4023833a809310bc1248197055e012422289670cba0c841a58be70da6172a023c00b10b900364a28347038e011c006806300aa2442031c479196901564a28347008e00340e38983112a093c2b782fd0b7623241a38055027635540bd817d03c603d413b81c30696117a02ac8c909aa2f3a028c34103b6005c1b2805312ae259400089830892059c027c5cb012a13642f94013867e00a2008c0130021013600982188093004c2d440478026325a021c0130bfd00fe009870a807b004c01f403780262f72019c01319b100a600981d6804f004c3ee401d853e0f0426981f7113a156c2038424802f00cc009c5b70e1d004665686fd0b4200da004cc0b0a7a023c02886d70002005402187010c961b4437e8047028e076c31680b3004e023c0f68b2702ce172c5de801f09b2013c2e6800900221d8c5ad868d0099004602488ac8003004400085990b421b5c04a801500be076c2cf87d10b1607540298013002e260c47e89730b2a0ab44b38ac70d72219c28640178002004c2cc85a10dae076c00a81d50022167c3e8803d0052005c16088eb0856015400e4029802607542cc85a10dae025402f83ab00c61b3c26a88611a02214a009c571068a0a8c2e280130715004600085990b421b5c04a801500be167c0ed87d1007a162c2bd889f1192231401681d500aa0f2c00883450546081c41c4011916e0fdc436801106da00a4451813b0e9901562b881250f2e00340e385c7040100062cc85a10dae025400a805f03b6167c3e8803d0b1615c402a84cf0002019c2ad8bef15be08c407b806900a60194031856110a101a647e897312f600c44a2406780aa302c2b881db0e15000636b800080ab16642d086d700ce000604a831b08760154000406780d216642d086d7002a01ac47e806703e620f2035c57119b216642d086d703b6025400a805f0b3e1f4401e83ab0c9210ec638881507260082034c5990b421b5c04a801500be076c2cf87d109aa10ec03383ab0c920cea033c5990b421b5c0ed80150b3e1f4401e82c111fa23ac2158c0b00390196472843b0ad6235a01ec01503b616642d0859f007a02543e888bb11de25940318854807b18b401e405f8a0a14244c1405d839235b4059405b86762d6c46940598b260b8202ac89f041a20e200dc2a51af900661a8825d0036024c00c403d8b9a00264228015124e00240f988a680130024496803d11b6010c38086d1002a249c4768928807b00244968059002a249c4948559114d002602a8555002a249c49488450a72167446d820d114e07cc573859b0a8a2c44315803d18160d74176821d001215ec16a812d16a6045c3fc8a27091d0166005884480ab00544938879114e01544968929108a317c36c86530d26167446d4055924e24a429b85a510f2) (q (ReplayFast.packedGroup 3 0xdc283804b0b2e259c52c88e906da18f432e864907f209a45f48d0f1ae2016c05d818d0005002e0ed805310fe005c00085af0086112c0048049008e005400280070a0e002c01f8a0d0021002e00084cd00ba073c65a40018012005c0ed887f0002002c01f8c0b001a007c1af833910160cfc01e400d90fe005c0268047181600bc00081db00a600ac01c400b90fe0054002801710fe0dc40ed800d0099002643f8015000a001c283801703b6014c00480330a16011c242803f005e003c27480430026000402680390062007c005804a8027076c029887f0a16005c0048015000a1184009400f82ce21fc0ed850b0012) (ReplayFast.packedGroup 1 0xa7a002443f8015000a001c00b81db00a6011c02480010b5e010c005801f0082000c0a380348007007c157844b03ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20767 : (runProg 6 (evenMask 217) (s20767,get4 s20767 0) p20767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h90 h100 h112 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u120 (R u112 (R u100 Z2073 100) 112) 120)
  have u108 := (R u112 (R u100 (R u76 Z2286 76) 100) 112)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4989,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),Z6606,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1919 u69 69) u103 103),Z3422⟩,⟨⟨Z269,(R Z5242 u115 115),Z269,Z269⟩,⟨Z1125,Z7308,Z1125,Z1125⟩,Z2207,Z3645⟩,⟨⟨(R u76 Z481 76),(R Z5504 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1396,(R (R u112 (R (R Z2506 u104 104) u108 108) 112) u128 128),Z3859⟩,⟨⟨Z705,(R Z5855 u115 115),Z705,Z705⟩,Z1640,(R u121 Z2963 121),Z4430⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5063 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z6823,Z971,Z971⟩,Z1968,Z3469⟩,⟨⟨(R u7 Z308 7),(R Z5327 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,Z7499,Z1222,Z1222⟩,Z2295,Z3708⟩,⟨⟨(R u76 Z575 76),Z5606,(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1469 u30 30) u61 61),Z2596,Z4091⟩,⟨⟨(R u71 Z745 71),Z6062,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u65 Z1695 65),(R u127 (R u121 Z3057 121) 127),Z4567⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5106 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,Z6895,Z987,Z987⟩,(R (R (R Z2055 u36 36) u48 48) u56 56),Z3533⟩,⟨⟨(R u7 Z340 7),(R Z5388 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7594,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2345 u125 125),Z3750⟩,⟨⟨Z618,(R Z5638 u115 115),Z618,Z618⟩,(R u126 Z1535 126),(R u120 (R u100 Z2704 100) 120),(R Z4183 u84 84)⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z6146,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,(R u100 Z1749 100),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4701 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5188 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z7003,Z1077,Z1077⟩,Z2136,Z3595⟩,⟨⟨(R u65 Z415 65),(R Z5438 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1376,(R (R Z2426 u48 48) u63 63),Z3801⟩,⟨⟨Z654,Z5766,Z654,Z654⟩,Z1585,(R u120 Z2917 120),(R Z4291 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6330 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u100 Z1848 100),Z3357,(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5016 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z6713,Z917,Z917⟩,Z1924,Z3428⟩,⟨⟨Z287,(R Z5273 u117 117),Z287,Z287⟩,⟨(R u7 Z1132 7),Z7332,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2233,Z3663⟩,⟨⟨(R Z517 u12 12),Z5532,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1403,(R u57 Z2518 57),Z3868⟩,⟨⟨(R u7 Z714 7),Z5962,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1655 u128 128),(R u126 (R u121 Z2997 121) 126),Z4446⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5073 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z6846,Z975,Z975⟩,(R Z1973 u104 104),Z3475⟩,⟨⟨(R u7 Z316 7),(R Z5343 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z7520,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R (R Z2318 u46 46) u61 61),Z3715⟩,⟨⟨(R u76 Z583 76),(R Z5612 u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1476,Z2610,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6082 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1703 65),Z3091,Z4583⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5119 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z6899,Z1023,Z1023⟩,(R u57 Z2089 57),Z3563⟩,⟨⟨(R u7 Z344 7),(R Z5406 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1346,Z7637,Z1346,Z1346⟩,(R u126 Z2382 126),Z3756⟩,⟨⟨Z629,(R Z5645 u115 115),Z629,Z629⟩,(R u126 Z1546 126),(R (R (R Z2741 u54 54) u55 55) u61 61),Z4211⟩,⟨⟨(R u76 Z801 76),Z6178,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u100 Z1753 100),(R u127 (R u119 Z3257 119) 127),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5203 u90 90) u115 115),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7069,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2161 u46 46) u58 58),Z3610⟩,⟨⟨(R u65 Z424 65),(R Z5460 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1381,(R u127 (R u112 Z2433 112) 127),Z3808⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5781 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u127 Z1592 127),(R u57 Z2945 57),(R Z4307 u90 90)⟩,⟨⟨(R u65 Z854 65),Z6370,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u100 Z1867 100) u104 104),Z3375,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5034,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z6795,Z938,Z938⟩,Z1937,Z3445⟩,⟨⟨(R Z294 u69 69),Z5290,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1143 7),Z7417,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2238 u108 108),Z3677⟩,⟨⟨(R u76 Z523 76),Z5575,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1412,Z2560,(R Z4050 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6014 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1659,(R u57 Z3022 57),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5079 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z6887,Z979,Z979⟩,(R u7 Z1981 7),Z3503⟩,⟨⟨(R u71 Z327 71),(R (R Z5348 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z7582,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2323,Z3729⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5619,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1487,Z2629,(R Z4138 u84 84)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6106,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R Z1734 u36 36),(R Z3121 u108 108),(R Z4631 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5125 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z6946,Z1044,Z1044⟩,(R u121 Z2112 121),Z3569⟩,⟨⟨(R u71 Z365 71),Z5418,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R Z7737 u108 108),Z1358,Z1358⟩,(R u126 (R u112 Z2390 112) 126),Z3776⟩,⟨⟨Z644,Z5723,Z644,Z644⟩,Z1564,(R u126 (R u120 Z2809 120) 126),Z4247⟩,⟨⟨(R u1 Z814 1),Z6262,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,Z3319,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5213,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z7217,Z1105,Z1105⟩,(R Z2185 u108 108),Z3620⟩,⟨⟨(R u65 Z431 65),(R Z5477 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1388,Z2440,Z3833⟩,⟨⟨Z680,(R Z5802 u115 115),Z680,Z680⟩,Z1606,(R u121 Z2949 121),Z4339⟩,⟨⟨Z877,Z6390,Z877,Z877⟩,Z1871,Z3384,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5049 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z6807,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,Z1955,Z3454⟩,⟨⟨(R Z298 u69 69),(R Z5308 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,(R (R Z7479 u104 104) u108 108),Z1193,Z1193⟩,Z2245,Z3691⟩,⟨⟨Z535,Z5599,Z535,Z535⟩,(R u76 Z1439 76),(R (R Z2582 u54 54) u58 58),Z4063⟩,⟨⟨(R u71 Z736 71),Z6038,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u1 Z1675 1),(R u127 (R u121 Z3045 121) 127),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z6891,Z983,Z983⟩,(R u7 Z1992 7),Z3524⟩,⟨⟨(R u7 Z336 7),(R (R Z5378 u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z7590,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2334,Z3737⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5626,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,(R Z1497 u125 125),Z2670,(R Z4154 u84 84)⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z6130,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,(R u100 Z1740 100),(R u126 Z3206 126),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6965,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u121 Z2123 121),Z3585⟩,⟨⟨Z387,Z5432,Z387,Z387⟩,Z1370,Z2401,Z3783⟩,⟨⟨(R Z650 u69 69),(R (R Z5743 u115 115) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1578 u63 63),(R u126 Z2816 126),(R Z4263 u90 90)⟩,⟨⟨(R u1 Z823 1),Z6294,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1790 u36 36),Z3351,(R Z4932 u115 115)⟩⟩,⟨⟨⟨Z247,Z5237,Z247,Z247⟩,⟨Z1119,(R Z7253 u108 108),Z1119,Z1119⟩,Z2191,Z3637⟩,⟨⟨(R Z462 u12 12),Z5486,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1392,(R (R u112 (R (R Z2501 u104 104) u108 108) 112) u128 128),Z3840⟩,⟨⟨Z693,(R Z5812 u117 117),Z693,Z693⟩,(R u64 Z1616 64),(R u121 Z2956 121),Z4371⟩,⟨⟨Z897,Z6546,Z897,Z897⟩,Z1885,Z3390,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5008 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6610 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3424⟩,⟨⟨Z270,(R Z5243 u117 117),Z270,Z270⟩,⟨Z1126,Z7314,Z1126,Z1126⟩,Z2226,Z3647⟩,⟨⟨(R Z491 u90 90),Z5511,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1398,Z2507,Z3861⟩,⟨⟨(R u7 Z707 7),(R Z5858 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1643,(R (R u121 Z2964 121) u125 125),Z4431⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5064 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z6829,Z972,Z972⟩,Z1969,Z3470⟩,⟨⟨(R u7 Z309 7),(R Z5338 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),Z7506,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2310,Z3710⟩,⟨⟨(R u76 Z577 76),Z5608,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1470 u30 30) u61 61),Z2602,Z4099⟩,⟨⟨(R u71 Z746 71),Z6066,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1698 65),(R u121 Z3060 121),(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5116 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R Z6896 u104 104),Z988,Z988⟩,(R (R (R Z2056 u36 36) u48 48) u56 56),Z3534⟩,⟨⟨(R u7 Z341 7),(R (R Z5393 u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7595,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2346 u125 125),Z3752⟩,⟨⟨Z620,(R Z5639 u117 117),Z620,Z620⟩,(R u126 Z1536 126),(R u100 Z2706 100),(R Z4191 u90 90)⟩,⟨⟨Z798,(R Z6150 u104 104),Z798,Z798⟩,(R u100 Z1750 100),(R u127 (R u119 Z3254 119) 127),(R Z4702 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z7004 u104 104),Z1079,Z1079⟩,Z2151,Z3596⟩,⟨⟨(R u65 Z418 65),(R Z5439 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1377,(R u112 Z2428 112),Z3803⟩,⟨⟨Z657,(R Z5775 u117 117),Z657,Z657⟩,(R u127 Z1586 127),(R (R u120 (R Z2930 u104 104) 120) u128 128),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6350,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1854 100),Z3359,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5017 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,Z6754,Z924,Z924⟩,Z1925,Z3430⟩,⟨⟨Z289,Z5275,Z289,Z289⟩,⟨(R u7 Z1135 7),Z7337,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2235,Z3671⟩,⟨⟨(R Z518 u12 12),Z5540,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1405,(R u121 Z2541 121),Z3875⟩,⟨⟨(R u7 Z716 7),Z5970,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1656 u128 128),Z3018,Z4447⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5075 u84 84) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z6884,Z976,Z976⟩,(R Z1974 u104 104),Z3489⟩,⟨⟨(R u7 Z317 7),(R Z5344 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z7529,Z1235,Z1235⟩,(R (R Z2319 u46 46) u61 61),Z3725⟩,⟨⟨(R u76 Z584 76),(R Z5613 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1481,Z2611,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z758,Z6090,Z758,Z758⟩,(R u65 Z1704 65),(R Z3095 u58 58),(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5121 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z6919,Z1025,Z1025⟩,(R u57 Z2095 57),Z3564⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5408 u90 90) u115 115) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1347,Z7676,Z1347,Z1347⟩,(R u126 Z2384 126),Z3757⟩,⟨⟨Z635,(R Z5648 u117 117),Z635,Z635⟩,Z1553,(R (R (R Z2743 u54 54) u55 55) u61 61),Z4231⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z6194,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,(R u100 Z1754 100),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5204 u90 90) u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7097,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2162 u46 46) u58 58),Z3611⟩,⟨⟨(R u65 Z427 65),Z5462,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1384,(R u112 Z2434 112),Z3809⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5784 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u127 Z1595 127),(R u57 Z2946 57),Z4318⟩,⟨⟨(R u65 Z856 65),Z6374,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u100 Z1868 100) u108 108),Z3376,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5043 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z6796,Z942,Z942⟩,(R (R Z1945 u46 46) u54 54),Z3446⟩,⟨⟨(R Z295 u69 69),(R Z5298 u115 115),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1146 7),(R Z7418 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2239 u108 108),Z3679⟩,⟨⟨(R u76 Z525 76),(R Z5579 u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1415 u12 12),Z2563,(R Z4051 u84 84)⟩,⟨⟨(R u7 Z723 7),Z6018,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u1 Z1663 1),(R u57 Z3032 57),Z4462⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5080 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z6888,Z980,Z980⟩,(R u7 Z1984 7),Z3505⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R Z5350 u90 90),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,⟨(R u121 Z1274 121),Z7586,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2325,Z3732⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5620 u115 115),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,Z1490,(R Z2635 u55 55),(R Z4139 u84 84)⟩,⟨⟨Z787,Z6114,Z787,Z787⟩,(R Z1735 u36 36),(R (R Z3123 u108 108) u128 128),(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5146 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z6947,Z1054,Z1054⟩,(R u121 Z2115 121),Z3570⟩,⟨⟨(R u71 Z366 71),Z5420,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1359,(R Z7764 u108 108),Z1359,Z1359⟩,(R u126 Z2391 126),Z3778⟩,⟨⟨(R Z646 u69 69),Z5730,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1574,(R u126 (R u120 Z2812 120) 126),(R Z4255 u90 90)⟩,⟨⟨(R u1 Z817 1),Z6266,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1779,Z3324,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5216,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z7248,Z1108,Z1108⟩,(R Z2186 u108 108),Z3632⟩,⟨⟨Z436,Z5479,Z436,Z436⟩,Z1389,(R u127 Z2443 127),Z3835⟩,⟨⟨Z683,Z5805,Z683,Z683⟩,Z1611,(R u121 Z2952 121),(R Z4354 u117 117)⟩,⟨⟨Z879,Z6410,Z879,Z879⟩,Z1873,Z3385,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5052 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z6808,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z1957,Z3455⟩,⟨⟨(R u7 Z302 7),(R Z5314 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1203,Z7490,Z1203,Z1203⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3692⟩,⟨⟨Z545,Z5602,Z545,Z545⟩,(R (R Z1442 u84 84) u90 90),(R Z2584 u58 58),Z4067⟩,⟨⟨(R u71 Z739 71),Z6042,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u65 Z1689 65),(R u121 Z3047 121),Z4545⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5089 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z6892,Z984,Z984⟩,(R u7 Z1995 7),Z3527⟩,⟨⟨(R u7 Z337 7),(R Z5380 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z7591,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3738⟩,⟨⟨Z599,(R Z5627 u115 115),Z599,Z599⟩,(R Z1498 u125 125),Z2675,(R Z4167 u84 84)⟩,⟨⟨(R u112 Z794 112),Z6134,(R u112 Z794 112),(R u112 Z794 112)⟩,(R u100 Z1741 100),(R u126 Z3207 126),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5178 u84 84) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6976,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2125 121),Z3589⟩,⟨⟨(R u1 Z389 1),Z5433,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1372,(R (R Z2422 u48 48) u63 63),Z3784⟩,⟨⟨(R Z651 u69 69),(R Z5745 u115 115),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1579 u63 63),(R u126 Z2818 126),(R Z4271 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6310,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1793 100),Z3352,(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z266,Z5238,Z266,Z266⟩,⟨Z1121,Z7258,Z1121,Z1121⟩,Z2194,Z3641⟩,⟨⟨(R Z464 u12 12),(R Z5495 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,Z1393,(R (R u112 (R Z2503 u108 108) 112) u128 128),Z3841⟩,⟨⟨Z701,Z5826,Z701,Z701⟩,(R u64 Z1626 64),(R u121 Z2957 121),Z4391⟩,⟨⟨Z909,(R Z6550 u104 104),Z909,Z909⟩,Z1893,Z3412,Z4982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z6654 u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3425⟩,⟨⟨Z271,Z5245,Z271,Z271⟩,⟨Z1127,Z7322,Z1127,Z1127⟩,Z2230,Z3649⟩,⟨⟨(R Z514 u12 12),Z5513,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1399,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u7 Z710 7),(R (R Z5864 u115 115) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1649,(R u126 (R u121 Z2992 121) 126),Z4434⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5067 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z6833,Z973,Z973⟩,(R Z1971 u104 104),Z3471⟩,⟨⟨(R u7 Z314 7),(R Z5341 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),Z7512,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2313,Z3712⟩,⟨⟨(R u76 Z578 76),Z5609,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1472 u30 30) u61 61),Z2607,Z4114⟩,⟨⟨(R u71 Z748 71),Z6070,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1700 65),Z3071,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5117 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z6897 u108 108),Z989,Z989⟩,Z2083,Z3547⟩,⟨⟨(R u7 Z342 7),(R Z5395 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7598,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 (R u112 Z2377 112) 126),Z3753⟩,⟨⟨Z621,Z5641,Z621,Z621⟩,(R u126 Z1541 126),(R u120 (R u100 Z2709 100) 120),Z4195⟩,⟨⟨(R u112 Z799 112),(R Z6154 u108 108),(R u112 Z799 112),(R u112 Z799 112)⟩,(R u100 Z1751 100),(R u127 (R u119 Z3255 119) 127),(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5197 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z7025,Z1088,Z1088⟩,(R (R Z2157 u46 46) u58 58),Z3606⟩,⟨⟨(R u65 Z421 65),Z5441,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1378,(R u127 (R u112 Z2430 112) 127),Z3805⟩,⟨⟨Z663,Z5777,Z663,Z663⟩,(R u127 Z1589 127),(R u57 Z2940 57),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u65 Z851 65),Z6354,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z1860 100),Z3372,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5019,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z6767,Z926,Z926⟩,Z1928,Z3441⟩,⟨⟨Z292,(R Z5280 u115 115),Z292,Z292⟩,⟨(R u7 Z1137 7),Z7347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2236 u108 108),Z3674⟩,⟨⟨Z519,Z5557,Z519,Z519⟩,Z1407,(R u121 Z2542 121),Z3881⟩,⟨⟨(R u7 Z719 7),Z5990,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1657 u128 128),(R u57 Z3020 57),(R Z4450 u115 115)⟩⟩,⟨⟨⟨Z35,(R (R Z5077 u84 84) u90 90),Z35,Z35⟩,⟨Z977,Z6885,Z977,Z977⟩,Z1975,Z3498⟩,⟨⟨(R u71 Z319 71),(R Z5346 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z7568,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2320 u46 46) u61 61),Z3726⟩,⟨⟨(R u76 Z586 76),Z5615,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1484,Z2612,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z779 u12 12),Z6094,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1712,(R (R Z3118 u108 108) u128 128),Z4614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5122 u84 84) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z6920,Z1028,Z1028⟩,(R u57 Z2100 57),Z3566⟩,⟨⟨(R u71 Z362 71),(R (R Z5410 u90 90) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1349,Z7695,Z1349,Z1349⟩,(R u126 (R u112 Z2386 112) 126),Z3763⟩,⟨⟨Z637,(R Z5713 u117 117),Z637,Z637⟩,Z1554,(R (R Z2744 u54 54) u61 61),(R Z4239 u117 117)⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z6234,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,Z1755,(R u64 (R u62 Z3277 62) 64),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5206 u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7101,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2180,Z3613⟩,⟨⟨(R u65 Z428 65),(R Z5469 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1385,(R u127 (R u112 Z2437 112) 127),Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5791 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u127 Z1598 127),(R u57 Z2947 57),Z4319⟩,⟨⟨Z864,Z6378,Z864,Z864⟩,(R (R (R u100 Z1869 100) u104 104) u108 108),Z3380,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5045,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z6800,Z943,Z943⟩,(R (R Z1948 u46 46) u54 54),Z3449⟩,⟨⟨(R Z296 u69 69),Z5301,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z7428,Z1182,Z1182⟩,(R Z2240 u108 108),Z3689⟩,⟨⟨(R u76 Z529 76),(R Z5582 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u76 Z1426 76),Z2576,Z4055⟩,⟨⟨(R u7 Z725 7),Z6030,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u1 Z1666 1),(R u57 Z3033 57),Z4463⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5082 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,Z6889,Z981,Z981⟩,(R u7 Z1986 7),Z3519⟩,⟨⟨Z334,(R (R Z5369 u90 90) u117 117),Z334,Z334⟩,⟨(R u121 Z1276 121),Z7588,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2330,Z3733⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5621 u117 117),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,(R Z1495 u125 125),Z2666,(R Z4150 u84 84)⟩,⟨⟨(R u112 Z788 112),Z6118,(R u112 Z788 112),(R u112 Z788 112)⟩,(R Z1738 u36 36),(R u126 Z3204 126),Z4642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5155 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6953,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u121 Z2117 121),Z3572⟩,⟨⟨(R u71 Z368 71),(R Z5427 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,(R Z7782 u104 104),Z1363,Z1363⟩,(R u126 Z2393 126),Z3780⟩,⟨⟨(R Z647 u69 69),(R Z5738 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1575 u63 63),(R u126 (R u120 Z2813 120) 126),(R Z4259 u90 90)⟩,⟨⟨(R u1 Z819 1),(R Z6274 u104 104),(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1787 u36 36),Z3326,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5220,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z7250,Z1114,Z1114⟩,(R Z2188 u108 108),Z3633⟩,⟨⟨Z440,(R Z5483 u115 115),Z440,Z440⟩,Z1390,(R u127 Z2446 127),Z3837⟩,⟨⟨Z689,(R (R Z5807 u115 115) u117 117),Z689,Z689⟩,Z1614,(R u121 Z2953 121),Z4362⟩,⟨⟨Z882,Z6442,Z882,Z882⟩,Z1876,Z3386,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5060 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z6812,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,Z1959,Z3456⟩,⟨⟨(R u7 Z303 7),(R (R Z5323 u90 90) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u56 56),Z7491,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R (R Z2267 u12 12) u36 36) u48 48),Z3696⟩,⟨⟨(R u76 Z573 76),(R Z5603 u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1447,(R (R Z2585 u54 54) u58 58),Z4071⟩,⟨⟨(R u71 Z740 71),Z6046,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u65 Z1692 65),(R u121 Z3048 121),Z4547⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5100 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z6893,Z985,Z985⟩,(R (R Z2052 u36 36) u48 48),Z3530⟩,⟨⟨(R u7 Z338 7),(R (R Z5385 u90 90) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1302,(R Z7592 u104 104),Z1302,Z1302⟩,(R Z2342 u125 125),Z3739⟩,⟨⟨Z609,(R Z5628 u117 117),Z609,Z609⟩,(R Z1499 u125 125),Z2681,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u76 Z795 76),Z6138,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1743,(R u126 Z3208 126),Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6986,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u121 Z2126 121),Z3593⟩,⟨⟨(R u1 Z392 1),Z5434,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1373,(R Z2423 u48 48),Z3786⟩,⟨⟨Z652,(R Z5748 u117 117),Z652,Z652⟩,Z1580,(R u120 (R u119 Z2908 119) 120),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z843 65),Z6318,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1817 u103 103) u115 115),Z3353,Z4935⟩⟩,⟨⟨⟨Z267,Z5239,Z267,Z267⟩,⟨Z1123,Z7294,Z1123,Z1123⟩,Z2196,Z3642⟩,⟨⟨(R u76 Z470 76),Z5497,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1394,(R (R u112 (R Z2504 u104 104) 112) u128 128),Z3854⟩,⟨⟨Z702,(R Z5830 u115 115),Z702,Z702⟩,(R Z1627 u30 30),(R u121 Z2961 121),Z4414⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6554 u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1894,Z3413,Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5015,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z6674 u104 104) u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3427⟩,⟨⟨Z286,Z5266,Z286,Z286⟩,⟨Z1128,Z7326,Z1128,Z1128⟩,Z2232,Z3661⟩,⟨⟨(R Z515 u12 12),(R Z5517 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1401,(R u57 Z2512 57),Z3866⟩,⟨⟨(R u7 Z713 7),Z5958,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1654 u128 128),(R u126 (R u121 Z2996 121) 126),Z4439⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z6837,Z974,Z974⟩,(R Z1972 u104 104),Z3472⟩,⟨⟨(R u7 Z315 7),(R Z5342 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z7516,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R u76 Z580 76),Z5611,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1474,Z2608,Z4115⟩,⟨⟨(R u71 Z749 71),Z6078,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1701 65),(R u64 Z3090 64),Z4582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5118 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z6898,Z990,Z990⟩,(R u57 Z2086 57),Z3550⟩,⟨⟨(R u7 Z343 7),(R (R Z5404 u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z7599,Z1341,Z1341⟩,(R u126 Z2380 126),Z3754⟩,⟨⟨Z625,(R (R Z5643 u115 115) u117 117),Z625,Z625⟩,(R u126 Z1542 126),(R (R (R Z2740 u54 54) u55 55) u61 61),Z4203⟩,⟨⟨(R u112 Z800 112),Z6170,(R u112 Z800 112),(R u112 Z800 112)⟩,(R u100 Z1752 100),(R u127 Z3256 127),(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5202 u90 90),Z141,Z141⟩,⟨(R Z1097 u30 30),Z7055,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R Z2159 u46 46) u58 58),Z3609⟩,⟨⟨(R u65 Z422 65),Z5458,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1379,(R u112 Z2431 112),Z3806⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5779 u115 115) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1591,(R u57 Z2941 57),(R Z4306 u90 90)⟩,⟨⟨(R u65 Z853 65),Z6366,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u100 Z1866 100) u104 104) u108 108),Z3373,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5027,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z6793,Z935,Z935⟩,Z1931,Z3443⟩,⟨⟨Z293,Z5283,Z293,Z293⟩,⟨(R u7 Z1141 7),Z7413,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2237 u108 108),Z3675⟩,⟨⟨(R u76 Z522 76),Z5564,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1409,(R (R Z2556 u115 115) u117 117),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z720 7),Z6002,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1658 u128 128),(R u57 Z3021 57),(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5078 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z6886,Z978,Z978⟩,(R Z1976 u104 104),Z3501⟩,⟨⟨(R u71 Z320 71),(R (R Z5347 u90 90) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z7578,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2321 u61 61),Z3727⟩,⟨⟨(R u76 Z589 76),Z5617,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1485,Z2623,(R Z4131 u84 84)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6102,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1729,(R (R Z3120 u108 108) u128 128),Z4615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5123 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z6933,Z1032,Z1032⟩,(R u57 Z2102 57),Z3568⟩,⟨⟨(R u71 Z363 71),(R (R Z5413 u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z7734,Z1352,Z1352⟩,(R u126 (R u112 Z2388 112) 126),Z3775⟩,⟨⟨Z641,Z5715,Z641,Z641⟩,Z1558,(R (R Z2745 u55 55) u61 61),Z4246⟩,⟨⟨(R u112 Z804 112),Z6238,(R u112 Z804 112),(R u112 Z804 112)⟩,Z1763,Z3317,Z4922⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5209,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1103,(R Z7158 u104 104),Z1103,Z1103⟩,(R Z2183 u108 108),Z3615⟩,⟨⟨(R u65 Z430 65),Z5471,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1387,(R u127 Z2439 127),Z3830⟩,⟨⟨Z679,Z5794,Z679,Z679⟩,(R Z1600 u87 87),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4331⟩,⟨⟨Z875,(R Z6382 u104 104),Z875,Z875⟩,(R (R (R u100 Z1870 100) u104 104) u108 108),Z3382,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5047 u115 115) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z6804,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R (R Z1949 u46 46) u54 54),Z3451⟩,⟨⟨(R Z297 u69 69),(R Z5305 u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1183,Z7438,Z1183,Z1183⟩,Z2241,Z3690⟩,⟨⟨Z532,Z5598,Z532,Z532⟩,(R u76 Z1430 76),(R (R Z2581 u54 54) u58 58),(R Z4059 u90 90)⟩,⟨⟨(R u71 Z733 71),Z6034,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u1 Z1672 1),(R u57 Z3034 57),Z4531⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z6890,Z982,Z982⟩,(R u7 Z1990 7),Z3521⟩,⟨⟨(R u7 Z335 7),(R Z5371 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z7589,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2332,Z3735⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5623,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,(R Z1496 u125 125),Z2668,(R Z4151 u84 84)⟩,⟨⟨(R u76 Z790 76),Z6122,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u100 Z1739 100),(R u126 Z3205 126),Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5163 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6961,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u121 Z2121 121),Z3579⟩,⟨⟨(R Z386 u104 104),Z5429,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1369,(R u126 Z2394 126),Z3782⟩,⟨⟨(R Z649 u69 69),Z5741,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1577 u63 63),(R u126 Z2815 126),(R Z4262 u90 90)⟩,⟨⟨(R u1 Z821 1),(R Z6278 u108 108),(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1788 u36 36),Z3339,Z4928⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5236,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z7252 u104 104),Z1118,Z1118⟩,Z2189,Z3635⟩,⟨⟨Z459,(R Z5484 u117 117),Z459,Z459⟩,Z1391,(R u112 Z2484 112),Z3839⟩,⟨⟨Z692,(R Z5809 u115 115),Z692,Z692⟩,(R u64 Z1615 64),(R u121 Z2955 121),Z4370⟩,⟨⟨Z885,Z6538,Z885,Z885⟩,Z1879,Z3388,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5062 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z969 u87 87) u115 115),Z6816,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,Z1960,Z3458⟩,⟨⟨(R u7 Z304 7),(R Z5325 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),Z7495,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R (R Z2268 u12 12) u36 36) u48 48),Z3707⟩,⟨⟨(R u76 Z574 76),(R Z5604 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1461,(R (R Z2586 u54 54) u58 58),Z4083⟩,⟨⟨(R u71 Z742 71),Z6050,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u65 Z1694 65),(R u127 (R u121 Z3056 121) 127),Z4559⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5102 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z6894,Z986,Z986⟩,(R (R Z2053 u36 36) u56 56),Z3531⟩,⟨⟨(R u7 Z339 7),(R (R Z5386 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7593 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2344 u125 125),Z3741⟩,⟨⟨Z615,Z5630,Z615,Z615⟩,(R u126 Z1530 126),(R u120 Z2703 120),(R Z4182 u84 84)⟩,⟨⟨(R u76 Z796 76),Z6142,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1746,(R u126 Z3209 126),(R (R Z4695 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5185 u84 84) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z6996 u104 104),Z1076,Z1076⟩,Z2131,Z3594⟩,⟨⟨(R u1 Z398 1),Z5437,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1375,(R (R Z2425 u48 48) u63 63),Z3792⟩,⟨⟨Z653,Z5759,Z653,Z653⟩,(R u127 Z1583 127),(R u120 (R u119 Z2911 119) 120),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z845 65),Z6326,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z1847 100),Z3355,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z268,Z5241,Z268,Z268⟩,⟨Z1124,Z7295,Z1124,Z1124⟩,Z2198,Z3644⟩,⟨⟨(R u76 Z479 76),(R Z5501 u115 115),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1395,(R (R u112 (R (R Z2505 u104 104) u108 108) 112) u128 128),Z3858⟩,⟨⟨Z704,(R Z5833 u117 117),Z704,Z704⟩,Z1637,(R u121 Z2962 121),Z4415⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6558,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1902,Z3415,(R Z4987 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20767 ok20767)
