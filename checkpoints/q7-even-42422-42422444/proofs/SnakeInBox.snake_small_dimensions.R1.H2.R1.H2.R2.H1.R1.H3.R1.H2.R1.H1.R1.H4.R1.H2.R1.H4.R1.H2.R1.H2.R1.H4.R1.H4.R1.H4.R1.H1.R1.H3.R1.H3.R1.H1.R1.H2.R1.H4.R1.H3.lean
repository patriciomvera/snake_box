import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s35533 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 119858981978166) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1103475377126588436) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 7231871351402665394188) (lf 16040911075) (lf 16040911075))) (node (node (lf 42334217674757) (lf 1080966172666970123) (lf 42334217674757) (lf 42334217674757)) (node (lf 1351106279510409228) (lf 1026937269984591936) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478159274122) (lf 1130534359360454692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 9150485866255372320796) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150611993433217990732) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 1130525565817438282) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991345) (lf 7453232293481722200100) (lf 991345) (lf 991345))) (node (node (lf 120409073868947) (lf 8043600170231632674868) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 9150666050922397696102) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 7453250292487068925960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 882798990822244394) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1008908577555349562) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670170696942895236) (lf 1130494776001740822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355549855972) (lf 7231979437793722482700) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7527046280383705464964) (lf 1053958868151468043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1026943867054456896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 1103483075184492586) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 8781415873493153955862) (lf 2007251) (lf 2007251))) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 101716973740181) (lf 9150593983432754987092) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716439) (lf 630578720528236552) (lf 16577716439) (lf 16577716439)) (node (lf 3547567) (lf 7453340379872779288612) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1116991671687970868) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 1103473177297993736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 7231979435594699227144) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 909823887121399856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 3825508361) (lf 9150566947541339553850) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 1130494776270176282) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 693635712381304852) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695889) (lf 1080987063388209163) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1117024657037197376) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 1130514568956166192) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 6272631660065350516762) (lf 2007221) (lf 2007221))) (node (node (lf 14429642899) (lf 963864884029161516) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 9150611998930776129622) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498056) (lf 7231799291609604079624) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293455) (lf 8781442903887011250214) (lf 3293455) (lf 3293455))) (node (node (lf 1826975) (lf 123157382692916) (lf 1826975) (lf 1826975)) (node (lf 105015844192430) (lf 134699301928968) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 8191264197013148352568) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 963880277192015936) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291179273090748661770) (lf 1103475378200330276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 855765298966937620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187981) (lf 8264961085922410414108) (lf 1187981) (lf 1187981)) (node (lf 7583834161) (lf 119860189937736) (lf 7583834161) (lf 7583834161)) (node (lf 6107586627) (lf 1130511271360757822) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264353848) (lf 792718202718519322) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1515657) (lf 9150566939844758159404) (lf 1515657) (lf 1515657)) (node (lf 1515577) (lf 9150612004428334268512) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 6789140484234552836104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 8191264187117543702566) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 1116992771199598646) (lf 2886000675) (lf 2886000675)) (node (lf 1663171) (lf 1130507969470382092) (lf 1663171) (lf 1663171)) (node (lf 9003074083391570215076) (lf 6272568601973985820684) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 111056580640842) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 9150611981338590085174) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1103486372243030036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 6789167508031340363788) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 112155286831115) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 14227767360) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1103483074916057126) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 7010501420816051503126) (lf 16175177905) (lf 16175177905))) (node (node (lf 46731190509573) (lf 9150548916650155622428) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824099) (lf 9150639015030982262860) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 134706147213392) (lf 121510330671253) (lf 121510330671253)) (node (lf 925761) (lf 7453250307880231714852) (lf 925761) (lf 925761))) (node (node (lf 8043618171440365453450) (lf 100067638165556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 131957099724906) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 7010555456314998652936) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440941) (lf 7010591507102250238000) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 126455515504802) (lf 1116994970222854202) (lf 126455515504802) (lf 126455515504802)) (node (lf 14430101705) (lf 1130507970141470742) (lf 14430101705) (lf 14430101705)) (node (lf 136355549839560) (lf 882782498684698636) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 139271) (lf 14228217940) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 1117015860944044096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 1103492970789290026) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 7453313350578433622038) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 810742495222071340) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 6272559592575707807752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 8191264186018032074788) (lf 3227913) (lf 3227913))) (node (node (lf 14832345229) (lf 9150485879449511854132) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 1103478674856214536) (lf 12685058221) (lf 12685058221)) (node (lf 15101321437) (lf 882780299124572168) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 96762929479728) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150611983537613340730) (lf 1400875) (lf 1400875)) (node (lf 1477229061188648968) (lf 1130504671874973722) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175177963) (lf 7453232284685629177876) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 1080989262411497483) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8265060189303468556360) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1130525564072607792) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 738675007189975066) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1116987273641459756) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 8781325793804024987656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 828753596270444582) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1103512759717183496) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 1071957873766563896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 11543085067) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 13422362688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 1103483074781839396) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 909808493958610964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1450129) (lf 100066027552796) (lf 1450129) (lf 1450129)) (node (lf 131953275027628) (lf 125357748158536) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916739) (lf 134702925807678) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 828746999737548826) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 8855464070661142249516) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362543159) (lf 9150666047623862812768) (lf 4362543159) (lf 4362543159)) (node (lf 14832853205) (lf 6272640657369000624136) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 999890383050309670) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 8855355989767643299894) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 134699570298892) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 675616915288408076) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 9150639002936354357302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 134700107169812) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023753) (lf 7010555458514021908492) (lf 15504023753) (lf 15504023753))) (node (node (lf 95118293082253) (lf 1138752) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 1117010363385823296) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495237412451287052) (lf 1103492970520854566) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 6789149499130388987926) (lf 974899) (lf 974899))) (node (node (lf 10182981059645083369476) (lf 8486511165991677591580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 29140480991253) (lf 8265105231896812109908) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1130534363252768862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 792723699739787300) (lf 3219847) (lf 3219847))) (node (node (lf 1279038238836817932) (lf 900818886352961588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 1103463281693196296) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245099727) (lf 792708307113869320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 828759094365454384) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 3288653861) (lf 9150503897146556252218) (lf 3288653861) (lf 3288653861)) (node (lf 15503909059) (lf 137998776270870) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098538) (lf 6272568606372032331796) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 1008926169741606923) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1117018059967332416) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 138000118513706) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 855766398478565398) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 100067101294636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 128657088397396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 666607517010395144) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7453250308979743342630) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 7896161325630509187124) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1103486371437723656) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 909801896888844296) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 7453340390867895566392) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 8855491099955487916090) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 1130514567479771162) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 765693306419363860) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 16107044875) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8265096218100487585864) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1103489673193881656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 7453232287984164061210) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 9150485875051465343020) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 125358956118106) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 6493947543058389352456) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 7231979452087373643814) (lf 3227927) (lf 3227927))) (node (node (lf 1843359) (lf 8043618185729653817398) (lf 1843359) (lf 1843359)) (node (lf 1441187619047669808) (lf 1130485979237498892) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1603336999258325028) (lf 7231790286609372577804) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 909831583702794302) (lf 3391821) (lf 3391821)))) (node (node (node (lf 614411) (lf 12080021515) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1026932871938015296) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1103492970386636836) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192058031) (lf 1071938082557263892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 900805692213428252) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011216) (lf 136352864600136) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 1130514570298343492) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 7453367395972985421850) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 8855473108646722584676) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305037) (lf 7231871349203642138632) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 7453277332776530870314) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 8855392018564662329398) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1130534357749841932) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 7453178237092054122508) (lf 1892579) (lf 1892579)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 136351656640566) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 1130534358286712852) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081637) (lf 7010591487311040937996) (lf 16712081637) (lf 16712081637))) (node (node (lf 112711552835717) (lf 13690830859) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 1035947767908483136) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 134701315194918) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 8781397859094644441110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 9150566961834990714964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104422856315822162) (lf 6493884492663606050824) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3285391) (lf 828752496758816804) (lf 3285391) (lf 3285391))) (node (node (lf 156132597465100) (lf 1008905279020466228) (lf 156132597465100) (lf 156132597465100)) (node (lf 9224227824150620029098) (lf 1103466580228128776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973726) (lf 7453313342881852227592) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506485) (lf 855780692129726512) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 3288653833) (lf 117660227125306) (lf 3288653833) (lf 3288653833)) (node (lf 126458200129730) (lf 1130525562327777302) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407411962027) (lf 8781325800401094754324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 15435874368) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 1130507971886301232) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 909809593470238742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044238822162438) (lf 9150422824656682041388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638441930791) (lf 119861129461846) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769429) (lf 6051207670890045292552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7010555472807673069606) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 8265105214304626065460) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 1103492968507588616) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 74772696924168) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 10469212171) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1130525562596212762) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 7453313349478921994260) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 3288719405) (lf 8265105225299742343240) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 138001057972280) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 765696604954247194) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 8634031084182186917932) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 9150639022727563657306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 693629115311538184) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 882796791798988838) (lf 3162395) (lf 3162395))) (node (node (lf 1843345) (lf 900819985864589366) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 8191020978444014092300) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 909834882774548548) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1663115) (lf 12214255627) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 13690830912) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 134701180977188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317913796782) (lf 7453178242589612261398) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 1080949679992602652) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9150566957436944203852) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 8781559990880253329434) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 131952938975276) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 131956697071716) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 8781397851398063046664) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 7231979454286396899370) (lf 3522857) (lf 3522857))) (node (node (lf 3557138469) (lf 117659958689846) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943860034904068) (lf 1130488178797658132) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911015) (lf 7231862344203410636812) (lf 16040911015) (lf 16040911015)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8855446061760190873654) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1130496974890811412) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 7453232280287582666764) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 1116994971498381370) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 1035944469373550656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1130496976098770982) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 6272631657866327261206) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 125358016593996) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1130534361910591562) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991329) (lf 747687704002871332) (lf 991329) (lf 991329))) (node (node (lf 6862900449933387776138) (lf 8264961099116549947444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 131956831289446) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 765686708812726280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 882798991359115306) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1026922976333267002) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 1130496975025029142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956832239816) (lf 7453340366678639755276) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 7527046286980976582794) (lf 1080980466318344203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 1035951066443415616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1130504672948715562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 7453277321781414592534) (lf 2007219) (lf 2007219))) (node (node (lf 12147925125) (lf 128653330300956) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995749) (lf 123159530176596) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967038103) (lf 8781280757807751200776) (lf 14967038103) (lf 14967038103)) (node (lf 3383707) (lf 855774095059959844) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 12080119860) (lf 10537312397) (lf 10537312397)) (node (lf 12685107381) (lf 1130494775062216712) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 7453340364479616499720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 909823887658270768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 3825606665) (lf 119859250413626) (lf 3825606665) (lf 3825606665)) (node (lf 44535120437257) (lf 1130496975293464602) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 7453223277486374420500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302667) (lf 15033171979) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 16107044928) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 134701986218032) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6493992588950267789338) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282224791) (lf 1008900880973955116) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 9150621006130030886998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987481672) (lf 7453160220494521352200) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326223) (lf 7010591501604692099110) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 9150611980239078457396) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192414) (lf 137997836812296) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772442819) (lf 5682263784414951669772) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 8781560007372927746104) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13490004101) (lf 1053936877918584843) (lf 13490004101) (lf 13490004101)) (node (lf 129205167055019) (lf 1008916274136809536) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385855918090) (lf 1130496975964553252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 7453367392674450538516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 8633895967397272535068) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 9150593976835685220424) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 1103492972131467326) (lf 6107586579) (lf 6107586579)) (node (lf 16712130745) (lf 7010591495007622332442) (lf 16712130745) (lf 16712130745))) (node (node (lf 101165137297544) (lf 119858310889516) (lf 101165137297544) (lf 101165137297544)) (node (lf 35737953558581) (lf 125359358771296) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 7231862342004387381256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 8781559997477323096102) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 12214337590) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 1103489670241091596) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 6493929530858903093260) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 130849266401360) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 125356540198966) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 1103489670777962516) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 7231889365801174908940) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136196747268) (lf 128649974513675) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 981902372551442496) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 1130504672680280102) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 7453223278585886048278) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 8265123215508996046876) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 128656551526476) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 138004682096720) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 794689) (lf 6789194542823244169252) (lf 794689) (lf 794689))) (node (node (lf 8043618172539877081226) (lf 837768491032854580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559987) (lf 136355146301546) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025195727) (lf 7231916385199915925512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 7231952435987167510576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750852) (lf 3506539) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052375714) (lf 12482773050) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503843529) (lf 1103492969447112726) (lf 15503843529) (lf 15503843529)) (node (lf 1925227) (lf 909804095912099852) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 1008923973604081750) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 15033172032) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1130514568553513002) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 828744800177422358) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 9150395803058917769260) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 9150621005030519259220) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 6493920521460625080328) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 8781559996377811468324) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 109963242962996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 1130500272620437512) (lf 12685058205) (lf 12685058205)) (node (lf 15101313244) (lf 882780299661443080) (lf 15101313244) (lf 15101313244)) (node (lf 3473723) (lf 1071953475720052784) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646789) (lf 1130507970409906202) (lf 1646789) (lf 1646789)) (node (lf 15906726117) (lf 747678907372978196) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 8855355999663247949896) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1130534360165761072) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 6494001596149522546714) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 11543248940) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 9150593986731289870426) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 6051225685288554807304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 828753596807315494) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (node (lf 35738356228145) (lf 1130534357481406472) (lf 35738356228145) (lf 35738356228145)) (node (lf 195719848542276) (lf 6493920523659648335884) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260747) (lf 1071957873766629432) (lf 3260747) (lf 3260747)))) (node (node (node (lf 106507) (lf 11543863340) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 954875276826345536) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509478091) (lf 1130504672546062372) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090855) (lf 909808494495481876) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1204243) (lf 837755296893321244) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 126457259802696) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 1130525565012131902) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 7453340374375221149722) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 131956428636256) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 6494001586253917896712) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 1071947978161979430) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 9150503894947532996662) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 137998105182220) (lf 1613893) (lf 1613893)) (node (lf 1612353544697692198) (lf 6125012663782550487052) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 128655075131446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 137998642053140) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081639) (lf 7453277316283856453644) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552868493) (lf 1053954470104891403) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 14362001472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 1130514568285077542) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 7453232285785140805654) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 8855446047466539712540) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 8855401042256591503444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 5460866824533992112136) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 792723700276658212) (lf 3227907) (lf 3227907))) (node (node (lf 156132597514260) (lf 918833285130879028) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911276715) (lf 1130484879457419272) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 8781442887394336833544) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391797) (lf 8191183127821809025072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 3825524773) (lf 112162668904506) (lf 3825524773) (lf 3825524773)) (node (lf 15503909071) (lf 134700241453078) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545428901930) (lf 7453160227091591118868) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 1053962166686400523) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 15301640256) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130525563669954602) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 7527109346167288709164) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 666607517547266056) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 765703201487142950) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 8265096207105371308084) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 1130507969201946632) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 909801897425715208) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 855785089639366712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9150639005135377612858) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 134700509823002) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7453277320681902964756) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 16107266160) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 8855392028460266979400) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 1103492971728814136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 747682205907861530) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 109962706092076) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322663) (lf 9150621008329054142554) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350171) (lf 7231817306008113594376) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 7453340380972290916390) (lf 3277079) (lf 3277079))) (node (node (lf 1286289) (lf 8633913996089433210934) (lf 1286289) (lf 1286289)) (node (lf 1597507) (lf 1130488178260787212) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 7453151215494289850380) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440973) (lf 8781560010671462629438) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155211) (lf 12080734260) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1035940071326974016) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 1130514568150859812) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 1071938082557329428) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 981870486714056732) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8855392030659290234956) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 134703328395332) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 909811792493494298) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 8855491092258906521644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 126459138850916) (lf 8120639541) (lf 8120639541)) (node (lf 15101304989) (lf 7453232278088559411208) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 792726998811541546) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 9150539923744552026166) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 1103464382010146836) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 6272631652368769122316) (lf 15504007335) (lf 15504007335)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 900822184887844922) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1130488178931875862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112393) (lf 7231952416195958210572) (lf 16175112393) (lf 16175112393))) (node (node (lf 112711552966797) (lf 963886877818667092) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 1080983764853276736) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 1130525563401519142) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 6494019608349008805910) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 125354795368476) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 119860995244116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 7231754255613330292744) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 828752497295687716) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 1026919677798383668) (lf 10537361557) (lf 10537361557)) (node (lf 9224227824150620029082) (lf 1130488177992351752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 828737103596027912) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 8781505959779352690736) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 3825524745) (lf 8265123232001670463546) (lf 3825524745) (lf 3825524745)) (node (lf 126458200178888) (lf 1130534358420930582) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407411765419) (lf 6125012668180596998164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1080992560946430016) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1103489672657010736) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 909809594007109654) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044239291965446) (lf 102266124582956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638441930775) (lf 8855446079352376918102) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865737) (lf 6124994647185017716744) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7453277330577507614758) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 9150548929844295155764) (lf 1302683) (lf 1302683)) (node (lf 105015911309487) (lf 1130514566271811592) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 1071931485487497224) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 882806687403638840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 10470121500) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 828743700665794580) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (node (lf 4362477613) (lf 9150548940839411433544) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 134702523154488) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 7231916395095520575514) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220745) (lf 9150539918246993887276) (lf 1220745) (lf 1220745)) (node (lf 9076626847213796245654) (lf 128657491050586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 8781343808202534502408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 882796792335859750) (lf 3195163) (lf 3195163))) (node (node (lf 123155906789520) (lf 1008906378532094006) (lf 123155906789520) (lf 123155906789520)) (node (lf 13624713411) (lf 1130496974353940492) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 8781316788803793485836) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 107758045757508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155085) (lf 102263910039610) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 963886874261880896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634004080183119200394) (lf 1103503965503078436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080995317913600174) (lf 693636811892932630) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10403111059) (lf 1116978477548437532) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 119860458373196) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 134703731048522) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 6494001601647080685604) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 136350985551916) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7453340383171314171946) (lf 3162411) (lf 3162411))) (node (node (lf 6778363941) (lf 8265123229802647207990) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342723) (lf 1103472078591655956) (lf 112713432342723) (lf 112713432342723)) (node (lf 2023655) (lf 7453223273088327909388) (lf 2023655) (lf 2023655)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 9150593966940080570422) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 747674509326467084) (lf 15504007335) (lf 15504007335))) (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 1080980466318344256) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 1103478676869480486) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 8265096193911231774748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 9150621000632472748108) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 16442392656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991297) (lf 6789167521225479897124) (lf 991297) (lf 991297))) (node (node (lf 8043492070650799079562) (lf 8855256909476329340980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 136354877866086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913153249393488019486) (lf 765686709349597192) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326251) (lf 909820588586516522) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1035930175722225722) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 1130500273559961622) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136354878750920) (lf 855760900383555596) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046286980775231620) (lf 1117009265149542484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 1053965465221333056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 1130507971483648042) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056439) (lf 792716003158392854) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 131951865233436) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447589) (lf 8855464092651374805076) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 5534689829625983565832) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 7453367401470543560740) (lf 3178761) (lf 3178761))) (node (node (lf 12684861589) (lf 7822320306140008218676) (lf 12684861589) (lf 12684861589)) (node (lf 12685107373) (lf 1103475376321282056) (lf 12685107373) (lf 12685107373)) (node (lf 6510338129) (lf 855758701897170952) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 8191264192615101841456) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1333096279248781348) (lf 9150593969139103825978) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 48933166948361) (lf 1130500273828397082) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 738671708118220820) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1433739) (lf 15033524320) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 16643981376) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 138000521101360) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 6789140494130157486106) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429708439) (lf 1026915279751872556) (lf 14429708439) (lf 14429708439)) (node (lf 93696104703966975552176150) (lf 126458199326806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 675614716265152520) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7231952430489609371686) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (node (lf 105015844126878) (lf 1103503963624030216) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442787) (lf 6051198665889813790732) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 101160975990840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490069641) (lf 1080958476085461003) (lf 13490069641) (lf 13490069641)) (node (lf 129205167022243) (lf 1035937872303685696) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1103478676735262756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143666798638) (lf 882786896194338836) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187977) (lf 8855256896282189807644) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 123158724870216) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 1130514569895690302) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437688) (lf 7453313352777456877594) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 9150593961442522431532) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 126458870415456) (lf 3825655861) (lf 3825655861)) (node (lf 9224362949183415074970) (lf 7453223270889304653832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 91265371340838) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 9150485880549023481910) (lf 11476967587) (lf 11476967587)) (node (lf 1859779) (lf 1103492968776024076) (lf 1859779) (lf 1859779)) (node (lf 61029808365607) (lf 7231799293808627335180) (lf 61029808365607) (lf 61029808365607)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 9150620988537844842550) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1103492969312894996) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128805) (lf 7453250294686092181516) (lf 16175128805) (lf 16175128805))) (node (node (lf 95117487743109) (lf 136348770959424) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 1026938369496236096) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495239061920104516) (lf 1130507971215212582) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 6272640665065582018582) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 9150566931048665137180) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 131955086458956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 138003608223832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 7010555471708161441828) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 8633913994989921583156) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 136355548954736) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025162959) (lf 7453277314084833198088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506477) (lf 7453313364872084783152) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3539307) (lf 1089541) (lf 1089541)) (node (lf 126456052433063) (lf 109963645616186) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503909065) (lf 1130514567211335702) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 1053959967663112203) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1035953265466703936) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 134701583564842) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 828744800714293270) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 126458065109076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 7231790284410349322248) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 6494019617145101828134) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 9150503893848021368884) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1103483072902791176) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 8191237149027105013768) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 999895880608448560) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150620990736868098106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 1103489671180615706) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 7453250299084138692628) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695919) (lf 1080992560946429963) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1103486374658949176) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 6789149501329412243482) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851410) (lf 7822320301741961707564) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802505339063) (lf 123159932829786) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 6125012661583527231496) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 8191183122324250886182) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (node (lf 4362592313) (lf 1103463281961631756) (lf 4362592313) (lf 4362592313)) (node (lf 195719848542244) (lf 6789068428839538032652) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293515) (lf 882809985938522174) (lf 3293515) (lf 3293515)))) (node (node (node (lf 221195) (lf 98965375156276) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 963882476215304256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410282221763) (lf 1130507971080994852) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090831) (lf 8781559987581718446100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 9150422815860589019164) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 128656283091016) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 1130534361105285182) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 855768597501820954) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639543) (lf 136354475212896) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 6789149491433807593480) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 6789194546121779052586) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 112162400469046) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1103503963892465676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353545167495206) (lf 6272586616372495335436) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 9150666024534118629430) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 134700107235348) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175128777) (lf 792710505600253964) (lf 16175128777) (lf 16175128777))) (node (node (lf 95118293049477) (lf 1080976068271767563) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 1008926169741606976) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849541) (lf 134701315129382) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 747680006884605974) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 9150593952646429409308) (lf 12147925139) (lf 12147925139)) (node (lf 1387139475112869924) (lf 9150548947436481200212) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 5534653800828964536328) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7010591500505180471332) (lf 3252619) (lf 3252619))) (node (node (lf 156132597514252) (lf 954862082686713908) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911276699) (lf 1103464381204840456) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 7010591485112017682440) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424565) (lf 8781478938181588418608) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 2617548809) (lf 9150539925943575281722) (lf 2617548809) (lf 2617548809)) (node (lf 117661570236610) (lf 137998776336406) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630361895557480490) (lf 675621313334919188) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 1080983764853276683) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1053968763756265536) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130534359763107882) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 8043618180232095678508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 136353669906516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 8781316786604770230280) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 765703202024013862) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 1103489669972656136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 8191264170624869285896) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 855785090176237624) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 1080949679992307723) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 137999044706330) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 792714903646765076) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9150539933640156676168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 1130514569493037112) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 747682206444732442) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237129) (lf 9150503889449974857772) (lf 1237129) (lf 1237129)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 7453178234893030866952) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 855775194571587622) (lf 3293463) (lf 3293463))) (node (node (lf 1843357) (lf 9150422830154240180278) (lf 1843357) (lf 1843357)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 666609716033650700) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 104459510874174) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1269899) (lf 837769590141796359) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1080976068271767616) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 134701180911652) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 6493947550754970746902) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 1008892084880932892) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150539935839179931724) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 134703328460868) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 909811793030365210) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 128654404042796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 9150639028225121796196) (lf 8120705081) (lf 8120705081)) (node (lf 14832804045) (lf 747672310303211528) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 7453313361573549899818) (lf 3408169) (lf 3408169))) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1130485979774369812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 6789140486433576091660) (lf 16577847527) (lf 16577847527)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 954865381221597242) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 1103472078725873686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 7453313345080875483148) (lf 16711983305) (lf 16711983305))) (node (node (lf 6346382602072256233604) (lf 1008922871206674443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1117012562409111616) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130534359494672422) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 7453250300183650320406) (lf 2056437) (lf 2056437))) (node (node (lf 10537312389) (lf 9150620974244193681436) (lf 10537312389) (lf 10537312389)) (node (lf 1387139475112755220) (lf 8412724220483030745172) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 8781478931584518651940) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 1035926877187342388) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150619963546) (lf 1103472077786349576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926440472734) (lf 828737104132898824) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 882802289357127728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 3825606693) (lf 8634058113476532584506) (lf 3825606693) (lf 3825606693)) (node (lf 126458200178882) (lf 1103472078994309146) (lf 126458200178882) (lf 126458200178882)) (node (lf 129207851638955) (lf 6493947549655459119124) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 1026943867054456843) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1117021358502264896) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1130511270421233712) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 82469278318614) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 918828887084367916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 9150593984532266614870) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 6272568599774962565128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 792724799251415078) (lf 3244303) (lf 3244303))) (node (node (lf 1302679) (lf 119858847760436) (lf 1302679) (lf 1302679)) (node (lf 105015911309471) (lf 134699301863432) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 999873890375893000) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 882806687940509752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 918828887084204043) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 918844280247222336) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979607107) (lf 1103473179177041956) (lf 58829979607107) (lf 58829979607107)) (node (lf 8855504637150434525356) (lf 828743701202665492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436219409) (lf 810733699129049116) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 117661166649416) (lf 3288702993) (lf 3288702993)) (node (lf 5704933443) (lf 1103503966845255736) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7453277323980437848090) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 116559775957036) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 909818389563260966) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1026920777310011446) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1130500272888872972) (lf 14161584323) (lf 14161584323)) (node (lf 15906676901) (lf 6051207673089068548108) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 1071964470836330564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 24740152582149) (lf 981886982677020730) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351106279510458380) (lf 981901273039798336) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478226456714) (lf 1130525563267301412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317645164718) (lf 8191048005539336503318) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 10469507100) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 123158993305676) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 138002265931850) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 6789149506826970382372) (lf 1810621) (lf 1810621))) (node (node (lf 120407194820755) (lf 6863008549512073887796) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 9150639029324633423974) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 6789167505832317108232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8781505956480817807402) (lf 3195179) (lf 3195179))) (node (node (lf 6778429477) (lf 8634058111277509328950) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853827) (lf 1103473178103300116) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577781927) (lf 6789149493632830849036) (lf 16577781927) (lf 16577781927)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 1103483073708097556) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 747674509863337996) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1117009263874179136) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1130500274633703462) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194289) (lf 6789140491931134230550) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 138003608223824) (lf 117112149942421) (lf 117112149942421)) (node (lf 925793) (lf 7010528450110397169700) (lf 925793) (lf 925793))) (node (node (lf 8043618172539944263818) (lf 9150404814656219037748) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629402) (lf 9150666053121420951658) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913148743045081579550) (lf 6789194527430081380360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 93464394596394) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 100067236438178) (lf 1080966172667019322) (lf 100067236438178) (lf 100067236438178)) (node (lf 14430052547) (lf 1130504671606538262) (lf 14430052547) (lf 14430052547)) (node (lf 136355549855944) (lf 855760900920426508) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 139275) (lf 14227767307) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 1080987063388209216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1103489672254357546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 792716003695263766) (lf 2023651) (lf 2023651))) (node (node (lf 14295670933) (lf 136349911810076) (lf 14295670933) (lf 14295670933)) (node (lf 103916265447573) (lf 9150611997831264501844) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650839) (lf 5682263782215928414216) (lf 16577650839) (lf 16577650839)) (node (lf 3211529) (lf 909817290051633188) (lf 3211529) (lf 3211529))) (node (node (lf 12684861581) (lf 8265042163909842763828) (lf 12684861581) (lf 12684861581)) (node (lf 12685107357) (lf 1130496974085505032) (lf 12685107357) (lf 12685107357)) (node (lf 6510288977) (lf 7453367386077380771848) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 8781560002974881234992) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 1333096279248764936) (lf 123157785346106) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 48933703852041) (lf 1103483074110750746) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444022773874507946) (lf 6789149498030877360148) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695883) (lf 1053967664244621323) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 7822338331533634011208) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 134701986283568) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 7453223280784909303834) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1035922479140831276) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091763) (lf 136353804124246) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 675614716802023432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7453313359374526644262) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 1130525561388253192) (lf 105015575691422) (lf 105015575691422)) (node (lf 8634112179769926238370) (lf 6124985642184786214924) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 999900278654894136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 109960827576452) (lf 1116987274916986924) (lf 109960827576452) (lf 109960827576452)) (node (lf 6862972516324592599178) (lf 1117002666804314176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1130500274499485732) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143398363182) (lf 882786896731209748) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 9150404801462079504412) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 9150611991234194735176) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 138001460625470) (lf 14698586323) (lf 14698586323)) (node (lf 2056427) (lf 828746999200677914) (lf 2056427) (lf 2056427))) (node (node (lf 50029859676187) (lf 123156845821996) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279136309) (lf 128657893703776) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 738665111585325064) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 1071947978161913894) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 109963377180726) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1130514566540247052) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 7453160222693544607756) (lf 65428391780391) (lf 65428391780391)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1130514567077117972) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 6789194529629104635916) (lf 16711999717) (lf 16711999717))) (node (node (lf 112709673787525) (lf 524299) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 1080981565829988416) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104460) (lf 1103489671985922086) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 6494001593950499291158) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 8412724189696705167388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 138004682096728) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7453277329477995986980) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 102266661453876) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 1130480481410842632) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162911) (lf 792708306576998408) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522861) (lf 828759093828583472) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 8043699252721969889338) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430101699) (lf 134700241387542) (lf 14430101699) (lf 14430101699)) (node (lf 1630363545429098570) (lf 6124994653782087483412) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 14362001419) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1080989262411497536) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 138000118448170) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 7453340372176197894166) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 9150404810258172526636) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 9150639019429028773972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 7453151213295266594824) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 6789167522324991524902) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 112162266251316) (lf 2080595991) (lf 2080595991)) (node (lf 851282596235411612) (lf 1130504670667014152) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 7231979461982978293816) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 126456320278586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646729) (lf 1103492969715548186) (lf 1646729) (lf 1646729)) (node (lf 15906726061) (lf 765693305882492948) (lf 15906726061) (lf 15906726061))) (node (node (lf 927837191354318986) (lf 1117021359777448042) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819226791) (lf 7896161336625625464904) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1130507972423172152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 7231871359099246788634) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237141) (lf 8265042159511796252716) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 9150612001129799385178) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 6272586614173472079880) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8781478932684030279718) (lf 3211543) (lf 3211543))) (node (node (lf 1302685) (lf 837769590544482358) (lf 1302685) (lf 1302685)) (node (lf 4362592305) (lf 1130484879725854732) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 882809986475393086) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 1116991672963498036) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 1008918473160097856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 1103489671851704356) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 81369766690836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 131953275027600) (lf 131954818023496) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134467) (lf 1103492972534120516) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 8191210137324945391642) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 9150620983040286703660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 8634112179761805312100) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 7010510420318724866056) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7010555475006696325162) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 8265096208204882935862) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1130525561656688652) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 6493947545257412608012) (lf 16040911075) (lf 16040911075)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 131953610063926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1130525562193559572) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999689) (lf 792710506137124876) (lf 16711999689) (lf 16711999689))) (node (node (lf 112710479093893) (lf 1117004867103031372) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 1026940568519524416) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 137999850012710) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 747680007421476886) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 123155772080156) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112869908) (lf 8265123246295321624660) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 5682227753418909384712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7453313358275015016484) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 963869282075672628) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1130485978969063432) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 7231952413996934955016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473717) (lf 7453340386469849055280) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 3825606695) (lf 116560715481146) (lf 3825606695) (lf 3825606695)) (node (lf 126457663258818) (lf 1103503964563554326) (lf 126457663258818) (lf 126457663258818)) (node (lf 131407411962059) (lf 675621313871790100) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1117019159478976576) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1130504673351368752) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 882787995705966614) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 8633913990591875072044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 5682272789415183171592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 6789194543922755797030) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935505438) (lf 1130511267736879112) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772459235) (lf 8781559980984648679432) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 8191210153817619808312) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 9150666026733141884986) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 137999044771866) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 792714904183635988) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 134702523088952) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7453250302382673575962) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 8265096202707324796972) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925158) (lf 8855491117547673960538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 693629114774667272) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 7453367402570055188518) (lf 3326231) (lf 3326231))) (node (node (lf 15100780689) (lf 102266795671606) (lf 15100780689) (lf 15100780689)) (node (lf 6644392003) (lf 1130493675819008012) (lf 6644392003) (lf 6644392003)) (node (lf 15369789605) (lf 666609716570521612) (lf 15369789605) (lf 15369789605)) (node (lf 3490125) (lf 909834882237677636) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1400971) (lf 837769595577647158) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1117004865827602496) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 137999715794980) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796814) (lf 7010456384819777716246) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 1026906483658850332) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 116561923440716) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 1103512763743715396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 8191264180520473935898) (lf 2007229) (lf 2007229))) (node (node (lf 102814874558611) (lf 9150666019036560490540) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 747672310840082440) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 828755795293700138) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 9150548930943806783542) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1103466581033435156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958119) (lf 7010501415318493364236) (lf 1958119) (lf 1958119)) (lf 3342681)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 981886979388473402) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1130493676490096662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 828739302619283468) (lf 16712081609) (lf 16712081609))) (node (node (lf 7526974222789667537028) (lf 1008922874092453972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 14630469696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1130500274902138922) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007267) (lf 765694405930991638) (lf 2007267) (lf 2007267))) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740197) (lf 8486511196778003169364) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 630578719991365640) (lf 14430134423) (lf 14430134423)) (node (lf 3514795) (lf 7231979450987862016036) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1080962874132135988) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 1130493675550572552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 8781478916191355863048) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408183) (lf 882802289893998640) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 3288637449) (lf 8855419042361449857082) (lf 3288637449) (lf 3288637449)) (node (lf 1646665) (lf 1130493676758532122) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498250) (lf 7453178241490100633620) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 15704342592) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 1103492971191943216) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 6125057707475405668378) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 954857684640202796) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 6493929528659879837704) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 792724799788285990) (lf 3260687) (lf 3260687))) (node (node (lf 1564831) (lf 9150593965840568942644) (lf 1564831) (lf 1564831)) (node (lf 860289795624386718) (lf 137997836746760) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 1071931485487562760) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 909828285167910968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 1008900880973791243) (lf 4899086345) (lf 4899086345)) (node (lf 102816082649251) (lf 954873077803057216) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 1130494776941264932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7453340371076686266388) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (node (lf 7583703085) (lf 8634058121173113978952) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 1130534360702631992) (lf 6107619411) (lf 6107619411)) (node (lf 8120901689) (lf 792718202181648410) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416360585) (lf 117659287601196) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 6493992579054663139336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 909818390100131878) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1080963973643763766) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1103483073171226636) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 6124994649384040972300) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 1071964470836396100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217707533) (lf 1053944576715079738) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 1008922871206674496) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058123378647646346) (lf 1103512761596231716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 8781343815899115896854) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8855464088253328293964) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 138002265997386) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1126034063100707004) (lf 7010510435711887654948) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 120409073901723) (lf 819754092523339828) (lf 120409073901723) (lf 120409073901723)) (node (lf 136351858475188) (lf 128658296356966) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232909938767) (lf 7231889363602151653384) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 7453367404769078444074) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 9150566945342316298294) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1130494775867523092) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892519) (lf 7010510422517748121612) (lf 1892519) (lf 1892519)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p35533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7148794715a1a6308488580590396446415986eb0e29446e81d8c92a23312c464b511780b202e4871813ca22b0364889c1611745442e07580f12215444606e80b8a0bb0c5482e8386a21f214c3d2510d87b612a2885d0a5188144260b08ba697af09cc5eb5107909e1cc2882d0ef1a0d440e8778beea13f1a6484f880ea203013404e476d8eda43fe427877ca1df12fc87750fd8e72213439750fb80e6010c04e50f98de21bbc021804503551c7605c871d0e8543de39e80b8a1eb12ec2cf50ef8dd243ba879c95f059643c6012826ea18f1bac86350ef8a46167a84ac07521291c6602c8718a1db40ec62850eb81e21c62874c0590269439e87180b88e331c6405c50e5907e1d42871c751107e1cf2870c1e321bf17fc11447198e321cfa86ecc4904862e6a86dd0db18b206dc60d50db835e06cc61c50d980da01bc62150d7988a06bc612509180e6068c8485093909a1d327f7c0b921261c9238ac0b90e7a1c543a88fef078143561678349044d434e0df83c2a19f20c43af50bf838a0f120e5c1cb21a2434c66f8c81217e426c12090cea1a71bac1a483c0a1a3072c64090bf2136327411a90cf9796433602190cb889e019a864c2cb07891c6638c87530269072e0df81caa18f0cdc1e050b1844e3fbe19b81348857327411c82371796058466f43c38dd642c20e5d0bf03960a4c665842b17960f0c11c82431fde3272862c1af0269430e167835aa1830674857442b8dd60f040b0842b0d621a940aa835a885742fc026807321360b3c0f180cf00ce10ac11450bf839642dc85150bd909e1d6a851c6f10dda1bac37382a5055201dc165886aa1371bac83e486b83ca09ba0e5d09d196a21ac85b8ccb04ea2fc4070909d196a42dc665886b04ea2fc403982731902013404e819d18b60634435909d196a42dc665827517e201cc1398c81009a02740d18c19055a01bc077909b039630ec02c81af214604d43a887150e7a02e485c8d03217712b468541cba13621ac84e8cb5216e332c13a8bf100e609cc640804d013a02840df81cb2172340c2a38d110a4606fc37586e90b3e03341e250b98dd2425e373903a83971ba437381cb21191f2e05c875b0e23213c39d41cb999609d45f881a3183203bc24182ad00e601bc68584ad0e22425c68886e903aa072a388c1710eb61d7c38887190e761f2c05c800b08bd426e85b909b199542de0df90b58dd642ce16283c4a14706fc8518cdf0dd60cdc19e83c9059e3272858c2cf078942be37586e9215b01d40c350a3a14642ae37590a9837e0f12853c6eb078942960e2895ea1470b1466582cf193a058411c8bcaa143213c3a3486b837e1bac1e083c510d60b3c1628c9d199608dc1188cdf19020ddc108509f90a620e284ec6eb0dce408603b909c8ee701e4810471b8e361dca412c8511049425637586e921294276165826aa1370374685421983aa166a108c2110036086284cc34b0781425e37586e9036e06cc61d8c5b212b03ec0c55093909a1ce2848c04b0139423e37486e70966423681d8d02a1171bac844c0bd017e0f22843c2cf210b078c113486b8dd621ac1e05083859e42060f18228a0ff1bac033907d817a02fc1e2507b8e0a252a83cc04900cd3fbe1a48cde90d721ac352869d1fdd41de00e8029041d21ae435897a92bf1bac374895d80ea062a46dc4bf0b3d21ae43589530c361c044bc486b8dd2258c375893b10d6343c37786af0d3a14d429d895f12ba143482f81170312236c0b58c5aa0eb12fc2945073897e16aa1e1c6eb07830f0c06483c0a0e3032c1e247a38d7e101c2ba850a8e431c843d1505da0ba1e92837c6bf0dc921260f681ef0d711c7e38f8848a0db051c1ad506b82d6064a3c9c8510f2541a636082fb065d419e0e683c5019a1672832d027005525a61708968a0c70e9c08f90608f3b214c3ce50618d760bf41be832ea0bf1afc27285770242143282ec8530f21416e35f82fd024e0cba82cc4db0a0120f641e86988fcf21143f350578ff2214c3b150558df61a2a391c7230ff21522829c801101a1eb23f1c7e320a3214c3fc47ef81d20b9a28cc5190fc6214c3f7504f8dd60e6c1ce830904d141363b28795908a1e52825c2cb04cd4126164826889c7136c27183f5002a1eec426870ca08f19342b58471093d4116296904389b213fa820c019004e10720f3c1e703ca40e281fc39b207201dc0f282cb04d140f6291851b02093ffe1f08ffea07701e425c83e109010e7e37583a5073d40e6375839ea06f02f4060859a839712fc0e585230b2d40d621b86d5086940ce4188752a06312e4817c437205b17c42fd86b8a0570e8c17e832ca053031c015502783ce07a435c50258daa12e421b5023897210d25e3c0790dce2f1c810c4bb0901407e26180cea03b15c4252501b8d4e1acc2945019895a134a80bc571095140564a583a51455404e4a483a51451404632d86fea01f0bbc806c0c903b5402e37386eb14a940260738066a00f1144033500581d20bba801c115040200aa800c2c70cf93ffe03c84b908f116665dd8547178d16562cc80cb0b293ff6106820500553fee2bc83ad0dfd3fe62bc86fe9fef0b341354ff583d6099a408c85110213fce2b886fe9fe311642a74fef86f61b927f6c10303093fae27484eb00553fa617c83b307093f9e2be84df0a913f9610e83690489) (ReplayFast.packedGroup 6 0x1c543ef4a558c5a29528d4c2b707060044009817508ba094a8c5d18b183d469e39c80b8a34b465c1588ca4a34740ec2568d00a343468415e82bf1919468664e82bb19d931f60f2823518f921ae11a886aa287459411a8c3ea15718b451e4c1f837a42ac06480c30dce1bac6109143184609bc0f28235183d456e294843ca28742ac6109143187608e48868c24a28742ac0e08c390376306c37486e7217230b42a3911b8c5a2d6a886c0cb01921b9c8b850ab837603248ad81c1221a42ac625510d80da456c88d80c9234208e411a90ab035a02f40648057228632e463682e705de45948ac8687221a09c46528be119da0ad406984b7223920ee428883b0d3146868558ceaa2b7446c09986b10d4a0ec41af915aa33720fc3a890a4a30f070462c515ba27e0cfc8c3919b03761bbc37486ed0dce40ec628845913da456c252519ba30e466c0b581cf11d1466e37589d6a23704cc0dd80c90dd21ac435286e7188242ac0e0835f191a326c8cd911b233f1ba437591870766290a8cdc1c1193603240dd8c410196030c37486e70dd6466c641826f005212046498547233b1ba454f519b8382326c06490ab191a06ec62086e90dce1bac1c18a1f2237151c88d43b587060ed28a1c0c901861b9c37581dd03c2450a8ccc3d90869320665a91651901456e0dd80c9047208d48ad8c44a32f0adc1568cb8a32b465481d8d00a32b032c06486e7096a448c6884bff805e00c45ec909117fd464e15f8cb4a323329419d8ca2a31f339419d8cd4a31b40ec672518b819603248c4c6e72245423e25b908ea30f1ba4500518590621ec2886d165194a032c05e80c901861bbc37486ed0dce0bbc8ac868719da18b4672847d221a12028c1c27105cd460665c833f184945fe07881af00de0e0c19f816f214a45f6872875c98cf20243c1486b8dce1bac6338c9f00ee21aa8bdd17b18b545960f29164a2f70e0c65a47bf907e1efa8bcc1e5054945de34382eea2eb01cc37386eb050e09aa8b9c2c722e31a1c33d516fa1fa02e28b6c1e5041d45ae39d80b8a2d3327c1c18cb8a2cf01dc88f51658dce1bac03b828304d943560f190d4a2af015c069808500c2455638a8732a14b03c409a4bf9870609324b9c70315c9257e037824c8eef0b6c16f8aba830f2fe403a87a50de21a7437486b10dce1bac0dd818703361ddc4e4832f06f2426a3bbcbf90376257c01290c10dce1bac52a9157212a01d43d286b10d4a0c3c4b9897522aa1ddc85283588eef0bdc37886b10d4a1bb41b0905d062a0ec43cb835f106e086c88f8777054a0b5c12249738376257c00c80252182425435886a504e244c4107897318ce42dc074835f22c30b0c173515783ee2fe403a86f10d3a1ba435886e70dd606ec0c3895f2182066c012833322ae07e44ba91558de21bb437386eb05520a9c8a0c2c104dd447e37386eb22a91e9e42887a6a1bb20c43c04bf9a282311488f8bf902ba056c86e5141a23e2fe43d286b10d4a45040af8151216e0d628a0d1411735457e3f087b30e6d450662b90b722be447c5fc87a50d621a9462580e922c20d5c0a99140a2c71e0c4048734a2c3015c161916322c20184392884d105e0b0c17786810d0e315462d82bf096219928b1c02f00662f4c8adcc3f22b3038c14982e6a23f1e9419b810722b2055c0b08c1b1736315c02c803122b6312c0da911f0e9a2134392915f00c2458606d8c54a2bf111c62a515b869242dc8a95159989245641b7837322b5457603980e3052644028adc69d0d4a1b9c3728abca2b3041c35886f10d3a0cbc8abc6e713911c7638e87e0a2ab07ac164826ea2a7310411c8c44a2a30b0c113514d8f2e449641b87768f4b44fc3d2471f8e3e1faa805c2c321091e963d2900aa14b06fc85b86f10d3a1ac489290a521820cbc01280192146083a034c069190d44f62ff822c8ff721443fd47a58f4a1b9c55f47a58dce1bac1e0914d199e44f417c83870f4a214c3c8870522a20df44e4831503fa2ddc30c913aa2a31b9c5c54b678e162d9a8a7d0e50efd453634e86a50dce0d841ba83690dca28428a5c74101714526625909518511f9642887e4a28f0bdc18b514585ee0e1a8a1c26f194944fe89f900a94a31a1452851419882312c35886a50dce1bac60d835f067e274c89fc6e7227a0ecc55f513d8dce284a89dc709171144e6376868aa26f1c045c4513585ee0c52899cce5096a33b2898c0750dce1bac136826b004a03244af509b957e1c145c5509583864252848c0750dd21bac07a819f031141ee07090908e8f1d1c42787269887310c3168c5098bf434c83d8237047a090c62f909b174541ee869907b191608c411c8c6b175e426e84d912f808e432a896cc41046e31222ccc599173544ae1a583c8a25308fc62f512781be43ea892c0f52149448e2fc867ea24317dc33f50a785a6429a82ec2f720b9447e09a80f101da2fe288ec24f0e2302e4388877c8ef721343bd507b8dd60f041bd8bd7a0f625ea4b9c97317ae2f6a88cc6e90dce40ec6555115907e1dba885c135184543ce06c80d5171d42661188239173d25ce13c827518c51c5641f872880d31bac84c90d300d244540e586ed0dd21b9c6108715035a06bc62090ab00ea257c86080cd0596009c8518bd90d16325c641848104ea1a14649862d12e501a637586e700d201b40378c411906)) (q (ReplayFast.packedGroup 6 0x48148b990a720323234906c239197145ce3739172a41742dc67352098dd21b9c903c0790901481625f83b6a20b0acc15e8c86a0330edc60f901901a2036406980db198a448c1c18beb00e612fc90090b9220946be19f862d13a544161d8857b0d621a9437386eb19fa44146188c9706be0cfc8d789d30c5a342a900c2c3019d448e5f590db195d425e37384b12246423280cc6e9212e40628fec443099d47b603c86e90dce12041ed847d0dda0b0c06780e3202d40668f68383076e307c80c84ab23fa43bc9009203a3d2340c2588cfca40330b41d886b10d4a1bac649835f23ff0cfc4eb51fd876e406425584b5095a116c8fe91e91a1547f61d88c1f0d621a94877835f227d46be16391f0a03347b415b81b1076e01b460f80570dd202e439e883f0ea2406452a90ef097e46bc6165019a3da0adc03681b100ae02e439e883f0ea20edc60f86e9097e167c28a91ad23d247ec80c845721de30b28d6c6e9183e12fc2cf851500ae46b48fe50198dd20edc60f84bf0b3616842cf851523da0adc03681b100ae02e439e883f0ea21cec427877d0e7221343ed83830af61b9c8fd81e104a6116422b91fd0bee19dc34090191863441461851fda1de30ea22bc1b100da115a8fbc0c1019a0b9a8e3c057238d448e1689122a3e7130c68551eda17247b48f984b1096a33f28f9d1ed057e06c41db806d183e015c37480b90e7a20fc3a891f322ce43bc25f91af184547ce8f683b723d647cc1db81b1057e01b402b80b90e7a20fc3a891f723f7307c02b86e921de12fc61091afa35e167a8fbc2bf00ae02e439e883f0ea20ec460f86e923ee03342cf851521de08e48fcc057230204ec61251f780ee307c37886ed0dce1bac135826f03ca0aa425f91f581c2033a8f9c077076e307c16091f1897e47be07480cea3d70afc03681b1183e1ba464190ef097e47ac61151ed876e479468190bb196a01dc88f8c9d076246840d8806d183e1ba487784bf187647ae2cf80f1067e145488b4c81996a01dc88f8c9d046a32028f2c4c323ca47a61689188a3cb307c26190eb2242478e6418239193d473e15882bb190d45d637484c30b3e14540d8806d21de448464184571845448637382cd224143ae37484c30b3e14540d8806d058e43bc07480cf00ee32ac6418caf18460aec256845781e20cfc88b43b78dd21b9c81d83b708ae036c68350db858245d222bd1cf076e344468084b500da059460f80570dd6115c67591e519660ae48f18c9b059e0f2419b835121b643ac8e251e3876e478c8f3cc1f2169479660f86eb2191115e8e783b71a22115c8b38a551965115e8e783b71a2212d403681b100ae0afc05c873b109e1df464d8457196618b41c181e104a5115e1db8c9b239e344425a806d0362015c15f80b908ae478e11c8cc888af01dc39d884f0e1e1ce4426872f076e01b402b86e70dd60b048ba826b04de2fbc13881dd005e221c042845702d200528f0d0a51861477e06082eea3a3036406d8ce7216e3312676c3db01c612a2639c1cb19d90ede37386e920760eda443c02f01111ec61af815706ad0ede8e78547211e06cc036805719fa036c1db82ab01721cfc41887b118e632ac4438ce5059e0b148ea48878a8e33f468186ed0dd60e0c8e882c3110d47462a391df1a0531ce062911f058247521dbc54719fa036c8e78d03211e06cc036805718e6472465582b901721cfc41887b1076d221e3458cc10d0a29621dbcc1f0dd6474415c81b30dd60e0c44383b7019e03a41e78cc0a3931b9c37591c898e7151c67e80db239e340c84781b300da307c02b86eb18e632ac15c80b90e7e20c43d891e1078a46f28f0c5471a060ae40d9838307720cdc89e91df870606cc15c83b90a8e324c19f8339238a055c66a4c73818e151c37386eb18e5476638a877ea39f47648e782c705a2332411c8c9aa3bb1b9c8904c7d8dce1bac88f8c7ca3b703640698bdca3b3473c16882c70a8e1ba4373903b23a9475e3ed84d0a3ab33048e9c239192547461e28ce4a39f1b9c2609120a397000c03051c980ee31ce88f826f03ca31ca8cac27318bd462e16983c4a14f307c8534c7d84de31f464d4c73992608d46394c1f8376462c06d8c55232a1ba43758a43037e462c06d8c1f0706339a60fcc1f2316036c8dad167195d46568c580db217233f42a3918b01b60704683518b983e032c06486e90dce462c81d91892369462e0dd8c1f22ce43640d680cb0192015c8c581bd037e07048e0919501721cec39f884f10621d6c3be87c7100e462437386e92076472c8e491a901e205d41c191cda23633928e4cc3b239233b28e5c6e91966160c3858a9ea39303c41c18174a38f001c03051a9985230b48d491b08e871d0c05c518b8376307c8b390d9035a032c0648057037e07048de91c12376465405c873f0e8220c440487b11066462c8e18383076e0ee419b8709045a178c3334a5587061b9c3758a54a38b30e42a38c2ca38734442a3908ca37f459c8c491bea383470415b82b9231233b28e0d167194a46248c951bfa23212d465a51b9a32646e28cac0cb01921ba43739189211e4652846c6e90dce42328dec6e90dce33ac81d854719c946ee88c8547196546e665282b919d946de05e80c905cd46d660f9167037646ce0c38c4318b546c63168464a3270adc8c951af8a2a46b60788136a357) (q (ReplayFast.packedGroup 6 0x201c37486e70dd633146738d0b22460e0c51e81738c5a05ca403c06901b6034c06c80d1183e33145f582c700e61f1e26080ce8b07467c8ce4173a07633f2034c1730f8e160c52190d300d1160e2c18ce7100e0edc80c48078b0646d43e385830472325a3e3c58302e633122c1c3b7183e1ba435886a50dce1bac2c184ab096212b4658908d212e429c81d90ef19ca324c8f2835f185a199e1c1833f13a1160e0b98a430b06434c3338069848608e40348c8a8ccf05cc521858321a6434443e86ed0d1601b40b28c1f00ae321c33380b90366435c8778cc88ccf1cec42787c70cce327c165886a8ccf1b9c374903b19820edc036862d2362118c5ab83d5099232f42258ade8b0705cc3768a430d160edc2c186671486201c8b391b900da015c1db81730dda1a2c2c18b5b036202e439d884f0efa1d6c0b28a3e96b71ba43738c73194a1a1481d8c80947f32d48bd8a3e900f160c1db8a4302e61bb43458239193a199e374868516b9160e0b986ed14861a2c1db806d00ae1ba43738cb9199631dc0d8903b057e01dc88f8cc10172321c39e883f0ea2431c3338cc916b6160a333cc1f0dd2167c291851523f1160e0d8806d00ae0afc05c8741101220cc39f8831100e1cec42787c70e72213439283b70b06199c26684cb238e117a863c17300ee447c6438249019a21aa5adcb5b0cc22d72521d0a7148642ae26091e89487290c8558239191942ae1db86e90dd6431c85550b590762072855ca43098244848554a4382e60edc37486eb0982448452150ab8472320a640cce50c5a2d5a51fc3b700da1ba43758175147e003c16f824c98ef1ba43758a43a2d2290a43ed1a1220a43420b9cc1f02e6459c1618c77095642ac8df9189211e21f463984b5216921f684783b7183e1ba4375887d190142d63748d0719fa47b42cd50ab895612c425691e9211931de63b90ab0362482a855cc7702e60b0c8b3806d183e015c37590ab07920cdc1a890eb2312072c85a8caea1d701b402b8caf1a0242d615c80b90e7a20fc3a8805723c142ae63b817322ce0edc6578ce720331ba437590c69a031304685487d870621f48f84c818dd21b9c3758cb31a2240ec1c190ab1a0131de63b817305860edc60f86e901d222ec0674c7782e60b0c60f86eb078a31dc25f858698ef05cc8b384c1076e1ba43738c77194a31cc81d91cc98ef05cc8b384c1237201b402b80b90e7e20c440383b70dd21bac64090c7097e32ca2c3c1b1036633aa0b9cc1f0dd642cc0b98ce702e60edc37486eb192e290c1c18caf22ca08d463b417382e612ac25884ad22e642320b9c58702e601b460f80570dd212fc2cf91730a2a46849094c7d909e1f1a2c3c173076e307c2c384b1095a31f48464587836205cc1db806d183e015c37486e70b0e167c28a8c7d234202e439d873d109e20fc3ad877d0f8e1d448d691fb207643bc22b91a923d603a4686c0770582033a670c07908f931f637486e70dd60b1c81d91f121d60e0c43e4587897e05ce1db806d00ae1ba437381731962161c6758c8d036640ec6729173234231cc05c873b109e1d6c3e38c7d19c132c637486e7095e468a2c3c17322e6468437386e9207601b40d8805701720edc3758cb1088e161c863873f1062201c39d884f0f8e06c41db806d2169161e21f806d0362015c05c873f1062201c1db83d3086a14542c34cb18e76213c3ad8739109a1c940d883b700da015c80c8cb10706472c0ba4cb18dce1ba481d873f1062201c39d884f0f8e06c41db806d183e34342c185a319620b048e4911b08be132c5ae511b8dce1bac03b826b17c30b940674173876e01b402b86e90dce031c06684ab02e633ac0d9903b098233948d08c7301721ce439d884d109e1cbc3e38ce1000e2f8488d8ca497c31b9c37590db04d62f841388487011133868d8845f194a121c86d8be098fb1b9c374903b19ca0edc03686ef0dda0f4c00883d502e2338411a818d18da112c2ef805522ba129420f417389560edc03680570dd21b9c37581b10982468405c873b0e7e213c41887c7100e40ec0b98c7d216a431e1c18a42a16b1bbc37486ed1a1a160c263845f15f6446486d84a49a1b3404659845f21b6121c5f74c7d80ae0edc26084ab00da06c48d080b90e76213c3ad873f1062201c63e8173088e10fc39e883f0ede0f4c008801302ea343428a84390bc6087c1d9919c9a1b06c425585878b0e343263ec1b10956320464d41738dce1ba481d873f1062201c39d884f0f8e06c425583b7203205cc63e8c818b4a160a63ec4ab019a031c1db806d18f905ce39d884f0f8e1d6c0d884ab0182031c1db806d211a320422f838309061214243817319f22fc40c6804f013d31f663e8d01236232ca80cc739109a1c948e343b7a03247441db90d321690ede1db90c72267325c11c8cc4a18f479c863865f20321ba43739217207644ca863d01918e6429c85ad01919ce0ede9029019076e47a463984b1216a434c65c82b3242942d61db82c3216e406490283b723d231cc25891c124290ede37483b7183e48142cf85152032483c63984b1242e42d488290ef218e48640d7823918414866258806d00ae02e439e883f0ea208e48fd50c780da059486b8c2501e2431c88b5217a34248561db86e9183e48142cf8515203201b402b9213a1de30a407881af242302e48718136a41f) (ReplayFast.packedGroup 6 0x1bac4e989fd02d6238c87c90ca80fb1ac4352835f0dd60e0c03e8c9323fe30b203ec6b10d4a0d7c0b983830902039c03e8599067e295461d445b8b06151c8e2833f193501f61c186e90dce1bac43a887713a2274c22d854716ae18b422e80f1193a344425f81e10b3e145422b813d0ea61d44418883f0e2e1e043ae8015049a05bc016807d04e2063404e8bf08ccf18b489f459994aa3272240c0690dce1bac5d18b97235e2f2a23ecadf23661ac4352818706be05cc3748ca51956320c6118cb5067e12d41e184bf0b3e145422b86e9097e166c0348ba701ce1bbc3768caf01ae2f6c021847d200e127a23ec04300e6039c0ea809e87871ba48dd8a008433308419c8c2683971ac4352835f00d21ba43758ba3172e2ecc2cc8666830f061c56f91b302aa01a437486e70dd62ecc5dd8bcb070618b451e90ef0b31061e0348155174d05ce0b982b7056a32320b9ca43194902c6649833919a901a685c80b100d2307c1e1406980d2061c0b980b104320b2c1698a3f0396478c31691d284331bac60f83c5016105ce8f380b18dd21b9c058918d00d202c48a48c4b0dd21bac03a8c1f031603ac01281730902061c0388219191a459c652847d0c5a31cc16888070e7206dc67584c323d11ce602b87390171201e25591e88e73015c39e883f0ea242c210cc173241a02c637486e7207601a40c380b10432459c43e909518b202c410c916710fa1ba43758075183e062c07a80eb004e00940b98481212a464c02b8807185a303c655803100de1ce405c84ab24051ce602b87390e7a213441f87250ea2018409b8135087e145419b8b5a900f02c410c916710fa1ba43758075183e062c07a80eb004e00940b98481212a464c02b8071100e2f6405c480780d2061c8b38b5700ae1ce439e884d107e1c943a888070c5a300c8858031066e018409b843f0a2a2d6e113886b819a10d2403c73d107e1d4439c884d0e4a015c60c803100c204dc21f85150bfe10e210cc17300d2307c3748807215e21ac1db84bf043121ae0b991d5016246840b9880700ea425424086e90dd6307c0c5802501d621ac5fa8b5b17b312d485d4b5ba26209c403886e90dd601d460f818b01d642bc0c68481212a015c05c87390e7a213441f872f0ea22d6c11c8bff010a2f64144912896b7015c6128b5b190d2fd637486eb00ea307c0c580f501d6009c857818d212a310c61f4bd3836a0edc8778c1a96af30e461d4a3f9982327c3168cca90d71b9c37580cd04de21aa058c4c123d213040b98c1f0dd21bac4038075212a42bc0c5818d01ea47741668a3f016206d40dc8c2517ea308c01890c1186a2f446188275088e455a51fc1730982201c03a9095183e120437486eb0316477416680eb239e015c51f859f0a2a2f4c6418c21192601bc09b875310621cfc5ab80b897a713043748c1f147e167c28a8173100e01d484a84810dd6062c07591cf047233048c08c2500e2445c2568cc496af05cc2569132947f05cc260880700ea425460f86e90dd6062c01385f70d4a1abc8ad480780d2454a240cc1f2182476a23ed197234a327a0b9c069030e1ba43738adf02e631cc23e862d231911f60b98807058232920b9cadf183e1bbc37486ed0dce05cc5ab9167058628fc43e807908fa1204676920096af1ba4373903b15be46840b98069030e307c02b86e90d621a943758bd300ea4254857818b147e0d7c0c6802701d603d41608b570b3e145461f8c5b0c5a324c6168c0f03c20cfc0188cff02721d343a9884d10621d143b8810f043e13f42f18c5519e1316e84a8cab184606d46214c3f80ae30ec60c8cb5193a06d419f803103c230fc687874d0ea6213441887450ee2043c10f84fd0bc633e462ac44b086d2d5e16086e90dd601d460f818b01d64254034818700ae0edc5ab8c432232324c61681e1067e275c09a824b0ea624c441882e30ee2285c330821e98871ba43758075183e062c075909500d2061c02b8071096a18b46418c23067e04d43a988310e7e02e406990c117b52d5e03483b70dd21bac03a8c1f031603ac84a8057196a344461f806f211e1d4c418873f16ae02e25e9c0691882450c43e4b5781a62d5a43ec069236505ce03481870dd21b9c5e9887d22ce34040b98cae90fb01a45e98c43076e03340638adf183e1ba437386eb2342315484a818b004a03ac137903b10fa21aa621c0cd018e01a40c38c1f0dd21b9c37591f30976315467e818b0c5a00941378cae97a703340638adf00d2307c37486eb097e0edc621916723262f4c628c18b004a437a621c069097e0edc56f91a101b603340638c1f0dd21b9c3758bd3212a062c01280eb04de40ec435c4ab00d2061c02b886b00de02e439e883f0ea230fc3168c9316b630b261fc05718762d6c64e486b89560334063805710d6320c6118071067e02e4871910a97a7036c25580cd018e01a40c380570dd21b9c3758c5b2076310c628916521b609ac0388c3f17a609c405c8033090e43f40444c59836a30ec6168c398c5a308a5adc33f02692d5e8608bf095bf1b9c16384c122e1290e15d8c82947f01d48f7487d80d2307c06980db17d6430462a480780d2307c37486e70dd6312c6528075100d21ae0348c1f0dd21b9c3758c511956201e878818a876f06d40dc8c39212a3162034c06901b2036c66290b7076e01a406c80d301b6)))) (q (q (ReplayFast.packedGroup 6 0x199c4f6471181ce44ba333c33f190618b464e447d88b227b222bc33b067e322a215c2c722ed02c602c805b184101f603e9167016242ac8d940b1816201f422b8cb922ce3294672806917661ac4352842b199e05541ac866718e618b423e8c73199e32e40348bb301ca1a7435286e7008e078c033822b0c2a339c372868515760dd45c3466799720b4411381e308fb08f4636442b816210aa22bc069176603948b386f10d621a9437682c30e221d4c153804302aa05841ac822d049a0bba058c457070602c403e91670d621a94375873f02c205541ac874108fa1d34333873918591d363758cdf18760f2c19d89ce8e830b4435886a506b217e4116473999aa463c39c473f816201f48b390ab00d22eac5dd86ed17961a2c39f445780d201f48b38ba70162327c378869d0d621a9422b8ca307960554611835902b64644372832f13c20dcc4bf40b1836201f48b390d90d621a9405891b90e821d343a9827102aa05841ac915103ba2fe43bf883f0ea21d6c3338c2d231e0164852475b8362337c61d8059067642923a9c0e922c11d360348bbb14aa2f2a3a0c07d22ce01a4378869d0dd21ac435286eb174e1c446318155184605840ad805901e246448528ca3065a0d64601874d007a0c4c426897d13021d140b5810c8e230584388473d837a033a38bc02908451c4635886a5201605541ac459983c6084a2c3c01d086d12063888252816342ac03ec07d016231140348b9b02c244b20c3c0771fed02c603e806900da02c45d98ce5191a32e402d82af0b0e07046738187100e10ac39e8481199d061e0d781868b0f32e4646842b199e33ac2c3806917660abc02d806d19ce166439e8481907e1d440aa8c2901e20cf409a442b80d205845d943cf859a19fa1e6c04700cd02c6058807d0dda1a2c35886a508560f342408357079e2b0c3428c970d0a1c5c66c448180d2444c03e80b10dda1a2c21583cd02c201a435886a5177e1a140ab835f172e0cfc50b43cd8d621a94643848106ae32dc19c83cd13c510ae2158cca8e7f01a437386eb174e2efc1c1862d14a11c5e19c89e2890301a40b08baa88fb28fc89f41cb81be4332058c07d0de21bb437386eb016201dc166826b04de079415480e10f8e1bb4378807d0dce02c403b82cd0dd609ac13781e505520384065867f0cf611f439f81ca88fb006c034824d1755072e0349099174502c635886a50162072c6498cab037a0d7c38b8c2c83971b9c05880cb019219ec33f80bd037a070423e84810e7e072a240c0bd00d21cfc5d3447d80fa120423e81ca8e7f010c126c61500cd02c603e80690d621a94375824d17763304655838302c20d5c66a80b10e730f2c4e7459981ba12bc05c44819966151c2cc845780d244221e1c73f01710ed60ac835e849b01f434e86b10d4a1bac1e1824d1906321c1c1816106ae1b9464583cb139e0db4514424d80fa0f0c8e781b100da1ba402d84810986166c22b8739070607843ad82710ea609340b0877d0f06213c40487410f5e201c66c83cb06720ed2403c4ad22211d6e07281d521f51d4e0f08383239e06c4036869d0d621a943758271049a05843be83570dca32dc42783390f5e0ed41ba89d48e73473c64f8caf01ba1ce222bc4c30dd2167c28a857b239e1bc437786ed0dce1bac15284a50ea60e0c22b8cc517d609d449b893508b224ca22bc4ad0eb62f7406e845722062f423adc4ad07061bac06b848708ae24cc13a815518491d4e8e78c9f17b632bc06a8739895a45d2240c05b239e06c423e84810706078439c8d07095a03940368cc901ba02e439d884f0eb61df4126827121f641ec0c68c1701de05ba240c739196511f637886ef0dd21bb437582a5094a11f41c187530902331468382750a8e24d23a9cbef0e73151c0b085998d621a941ab858289031ba43758487126628bc13a8547199111f63748bdb196632bc2a3848715f50f0e8e781b100da01a45d18bbf174e2eac02d80dd095a0e0c0f080b90e76213c3ad877d049a09c413a8273171e2e7c039804d20f603845c9809d01de06340b7407d8d621a94357807d0786312c62091870af606f41af8c1b18ae14a419f851713f10f0e03e80c9018601a437386eb07862ecc23e8807194911f603e83c3191a33943a98c730c5a06f435886a506be0704614806917661ba437391bd090227f21e1c07d0192030c03486b10d4a1b9c37583c31776324c43a835f185a0cfc2cc880719550f0e03e81c10785116e02d917e87871ac4352887506be1d4c03e81ad0192030c37386eb0786459486d826b04de09c4036873908f90f0e1e1838308b621da1e1cc8318460cfc1e148778dd21b9c37589d313a218b48e14875837a01f2403c73904dd1d4e886807c8e2f0cfc2ccc6eb0706275a03ec0690dce1bac03e8077058209bc2cc873917351666375807d0dce01dc160826f00d2166439c8bb28b3301b42cc86eb00fa1b9c03b82c104de09ac13890db22ca06c438b873981ce006c865471780d22eec23ec069179612d45d1805b08f9166603e84c10dce0b0488d867a88fb01a45d18bbf173e2e3c15d8039090e035c22ed16f011101f603e845d17a6312a22ec1b1035e161c0c3d0ef185101f686c80690d621a940c3835f15be46cc23e807d176633946468c731852039c316845d09030cf40b08cce88bb01a45d986e90dce) (ReplayFast.packedGroup 6 0x208a405c85310351ece3d9883490131ecc40547f78f661fda3f0c7b30fc11f063d987c08feb202441947bd90621fd2387c84f0e1d1c4e42787bc8d3320e434c40158e260052387c70f00291c363868014974703c402c90c4973f1b448374b9b874641825cbc3a320b52e4e03b9048971f01dc8254b8780aa401a23cc07908f1029603980a4814301cc05043318d820cc2199c6c1066511ee03c847a88ff01e423f46418dce1902137c07704dd099e03b826684d301dc134426b80ee09aa5adc0771fe909b603b826c87371bac1cd450d8d7e14322b0c6e90ac1191637386448ac71ba42b145658dd215922afc6e90abd027e039809e813b01cc04e40a380e6028a2f0c6bd0bc1144e35f85128a1f1afc287450b8d7e142a288c6bf0a21190e37386428c8f1b9c323463f8dce18fa197c6c1065d0cd63608334865b1b0419646e58d761b921d0c6eb07410e76375839c87331bac1cc4b5780ea3fb20c2c0750309060e03a8182831301d40c44adf88a605ca1dbc1b1076d2aee360902a94ab0f848114a51808e4022521c069179528fe0348bc2947b01a45df4a2f80d22eea4fec069176d27460348bae930301a45d5497d80d22e9a49bc069174524d60348b9e926701a45c748e380d22e6a43ec069176521de25f843490eb0a6c37f48079ec612c47ae474d84e21d6a23ecd2f031e347205cc74d017211f479d866702ae3e323fcc7c71e611ebe2e1802a8f4b193437f478b906e1e2a3a9c5e307a610fc21b447d8e9a02e43a9815708f91e0e11c8d5488fb199c23e47538e9a02e46b9815704863d1a3a8c65b05363fca3a6c15501711a7632d82a0826b01bc0d883830e9a05ba05cc0b9026a3d4c34e8f968e77056c72f469d846e05847d84135826a3b7479d8f711d4601b41c182bb03c21d4209ac69d0ea61e9439d81e100de0ac40da833f0f0637c413a824f026a1dfa3c1c1e100de0ac41c1875184a61dfc41f87510e611d4e1588f311da23a4c701806f03620e0c078827504a21e0c404876102de063c0ad8e488d3b1a743a987a582c21d7e11b8f748ea71d4c3af4135907e04d43bec2371dc904d602d8751026a057c71f475f846e0584772475383c201bc158838304a61dfc41f87510e621cee0b082371d511cc60d8805b067e429234eced11d2601640d88f310706037c1588731031a1cec34e877e8e633a4c078805903620e0c037816f0eba1a7641f8751214a058422b40b981721a72394c15d1cbd15fe0368752817302e43988f3b1e6235cc7688e9300de0e0c0d880f10ebe05d40b7818d01b2015c03782b100f6038439d877f107e1ca43a8857f026e137c2a487f91ebe3d7442984470ec6018401881988aff036402b82b10afd1cee037807304a609440ef827122023c022bfc77f0efa20fc42787510e7615fc09b475f81e20e0c03782b10eba1d7c41f88310e921e04129825103ba00140ef82711e02013403980e120f60274724818d021a1d6e187820e8e631cc43ad476f80da06340d1816f01de38ca3adc75b057601b40d887af0f8e3dc205cc69d0172115c3988f3b1e6235cc7688e03056201bc1c180d9005e09d4128878310121cd4042818f02ba392205cc7a50d3a01b40d880b91e763cc46b98e931c060ac41c1805704ea09448cd877e817306c4036805b0576201c6c68f711d46384c1c181e101e2034c01782530efe1df441f884f0e261d443b7873b002a04f410f80b907a614542f184ab0879201e15d81b100da1f1c3d7c38303c2094c3be884f0f5e0ee23e7c1c10b3d1f1e11c8d808aff15fc05c47a59da21d6e6aa875984723b723a9c1750e9b1cfc12947418b36167427685648e7f43743af4731867e3a8c11c8d428ccf08dc333469d9ea63e5c11c8da28ccf08ec6c645839f1a11f611c8d9888af115c749833b1e8d115e19f83391d5108660348b97175e0cf45d1418b8f661f3a0b9d0b700f902c6426875880fb01a4378869d0d621a9437686eb00fa059484a80b108fa0d643d28173177633946608cd5185a463c1e589cf0316459c655824b12620a9415090910086037c0f1832f0456019c3088214831711f405881731982335411b8c9282e701f40b286b10d4a425423e83590f4a062c10c916702e6329210cc18b191a11f40c58ccf016208dc65c418b80fa4254058847d037643040b286b10d4a0d643d2821922ce199c37486eb00ea062c0128583044e115c168833b232218b466f46678de21bb48b382a5184e30945e88c23079609d44a5421980fa059435886a5212a11f41ac87a50376430437786ed0432129422b45838dde1bb4252447d816201f4034816117762ecc03881bb215e066c0c690c1212a01a45d58b9721e62e3c5c982b100b206d401b847d010a1cc4427873b100e2efa23ec06904e209d48988ba6826b03b409a40b181620b0c03e80750dd21bac0dd8c5082e718b48558c72816301f403a86e90dd606ec0c5802501621b9c3759140816301f40748165212a1ac4352835f0f4a05cc0588ce5194a18b42158c7281631ba437580750376062c07580e9218205943d290950e7e086423e80b10dde1bb425286671956340c6168cfd17ce01bc0da81350962035c873447d80ea0b1c3e3445788fa160a10cc45704311cfe0b0858300d21bbc3768ba317762e5c19f8459094a27b239cc44f2011199e2c18b5708b2)) (q (ReplayFast.packedGroup 6 0x69e05c874d034e380c0e58ed11ae603a440382c501a600bc6288bb298b316bc2e84bb381a600bc5d94c518e4e441c62c4807858a034c017818f1c9206fc0a78f5f1d262ebc3929093184e2e8a3adc2b921ed072e7688f310e9a35cc0d38e0301a600bc05c8bb301d23d4c0d88383056e034c02b806d0e4a1dec406825104e20b9c1638806834f31cc05c80e30e9a35cc6498f311da232443ad81a3034e06a4724803103963d4c1628c5105cd072e07781ca98e706343adc74d1ae602e48ae8f0104823d1c79881df01c601cc768806d1eba036c6398f53058a055c80282e71d261a1c13881af01e23d8c7af82b90eb531ce8ae8f0103be0adc1c182530efe1c548ae8f0100662eca636c2c501c6457414d804d052606a4050875f05d9072e09a8c6303ba077c3ae8f010e9201340e54c63870606c40b74c27866e0f1a3a6ced10172316c3a64bbb878e1d8618190388e9b380c798815b1c9203bc01b818f02c23d1c3a68f53058a06fc0aa8e93035e1d843ae8c2702dd1d86077874921ca2eea3a6c18f006e03bc15b83830362214c0b781dd03be1d743b08f010e92319c023810d0e9a094262dc0b901ce43324e9c64313a531668c1808498af0b148ac4c3b839a30ea3adc059049e1dfc87f90e522d604dc25585170eb6033a628c2990dfd19ee33e867b189716f43224c4589ca1e8a621c66d019d1d7e32986fe8eb707347b041cb821a0a4c3ad40b983963cec05c8f8d0ebe199a620c5e3086d1d7e0e58f3b01723e340728233225e3c3a01ec03d0626043214ec33d1745072e0e580b9053a1d7a61fc4c30ea130ee169901e987316dc322477d8c92191214ec1cb01720a743be47779df212c4779470d82aa39e205cc0b90eee1c3479d4c35816205c2386cf711dba384c0b08d8d0e1a0574729470d856a0784077802f01a601b402d81571d463e8c0d78fa1088e1c325e1c02f01a62f0a1c2c2f70709306e34086228ff3122c04347838aea14323bbc1cb0eee05843c1477783960a743bb47c78842195c80e477782c21f1a0e5ced10eee3cc205cc0b903961fe479d8c1b1b191c360308725212620343868137095612c41e985151f4e30c62fb843c985b0c7c10a4c1b9dba01b47b8815702ba3a8c72981af0062038415a805b00e63e8406d8c2d00c21c9460d880c985b3e8460fc4471f451fe60e58c1f0ff130a605f80bd078d309e1c083c4984b00a420f4c1f983e072c11c829d1aa9308e813821298431aec37f4c1f8eee3b4260dc4af183607347d24c1b895612c406782d31f4d306640691d697b3114424f4bd189fa043a3a8c2d30cf9160e25584af096236d46db81cd17a10a763bb80b9053a08e411b81e10ea2056c0ae85828ea30ab43a88e1d1cb209d406a818f006e2f0a3a8c2ad17b2093c63387350ea205841514bd984ea058468e429d853a038411b90cd0b050a7611c875102ba0a723a8c0dd02c236c214ec23902c2055c6978d431b6603bc6d881af046208e46b2829b009a2ee451780e1037e2f646db82d3053a0d1c81c83c4853b0b4c14d804d037e1d441df81a90dfe40e40f3829d0bba0bf410b4bd983c2016c156806f09621a148a58bd918ce120c12782710141305e291814c981f05bc39f8252980715d437f4bff89822fe61ec8436975703642238baa89bb043426e810e97eb12c47344bf18a2a178c21e4bef85361bfa26ed13509ba2fae34c87908547347423e82a31a5d2f9e01b818f01090a8e01b8084853f0a8c37d829e97bb0f64225842085370134070829b17b7069c04e4bd9901a0f0c3ed903309a61344298813697a70b4c1e34bd185a6033a5d7cbaf00c12f2e1ec8420978f193c1524bc3810a2efe8b1824e8eef1ddc701827501aa2efc6b9802f04863d1c0ab815d1d2639247af81af01e2063c04288370e661d24872810f0a5a04da5dfc15b1c92063c0778037010a1ccc3a490e502c23d1c0aa8e9317772e8c1b2810c97672ecc0304bb7834e06a437f43dd87be0f7435c4875853a21d24acc1b310191dde07080b9192632440e58d73047e090c7808f4702ba1d440d381a90dfe3d7c724804d053a028424e86530c9a3d5c289877709fa25623a8c04d01c206fc3a84bb39ebe2ebe2238f5c97571a1425884d08ea3027404f875103b52e9e3ce8790910f0e041e04853831e0d72428c15d08f9138e8728ba286bb03bc09a435586aa1aac1ae445d80d61172270c4e109c5213e8128528909b0f8481848458246400a09ac2b7026920fe0378bf8907b036c8fe483980e246c241bc06b22ad20d6375903e906703a4807483180d6221a417c6e9178d018602b806082df01b40b7408980d60222045c06b0115093e037824e82e301b40b8417580da05d2042c06b010911860388460843f016c10f413d80b204f209bc059026d04e602c81388277016409d445f80e2117a231c07108c5021e035808684a701bc129446580e21192128c06f04a120a6422883c8f4321143d04813908a204a3e8c8510fa1005641f80148fe720fc3f94749907e1d22406c84d234d1c36426870c8f8b213441747b9909a1f123dbc7b90f6d1e6e3dc879a8f1f1ee43c747798f721de23b5c7b90ed5200640688008fd720343f547d7901a1f5a3b4c80d0ed1208e41b8828903f20dc40f47d5906e1f523e1c8370f85205641b88148d33214c34c481b90a6) (q (ReplayFast.packedGroup 6 0x136c2a447118e22057472647118ea608d478482c522b238347c28ed7031e1ca47bf85df00aa03bc3888ba3066e0b1407481bf05ce0efc148839f03ce0bf410a4bc3837e309a3bbc151002a069c3bb8b8784763dd23bbc0151ef6069c0a880b9046a05746548cab1e120a8c7068ed71c9a03bc0c787110e621d4e0ab8e9c8e2300bc3a79033220e42843958085010e0434087806104e20c3c1f682110bbe3dfa151c0e30545131617d832c82a302e400a8d81034e05847ba82330e223c2200ac1a70172078415a8151002a0b1426287771be200bc07482e704e21d4c12791d900c11dde26282c5046a456476344c5858a01a415a81e1098a06b40d981af046a08ec3bb8b8719a63c5c7e08e1d01d20b9c1388291052a2f0c37f818d0b52076a5c3c069098a06bc11a823b0eee0b1407482e704e2055c0f082b51bce2e1c5e1818f1c651dde3bb8cd318da3c5a5ecc4bf0879201e7938cfb18d91dde16291590b07055c74544c5856a078402d85830476131407482c500de2f6416282ef0d0e3efc2588fc2898b03a4162806f05ce0bbc138824f0efe43fc633871522d61cd43bb802f10622f0c03084c5031e057473447778d0e38ac2588e2c8edf0724067470f858a0b9a2c1c2c5046a038c15a81e100de016c8ac82e705de09c4343824f1e4e160c795401582a2069c00a8eeb0e1e06d473c823b02ae3b92387c151002a02e40d3876f0e1d1d4e77984471de91c3e775823b1dca37c401782b503c201bc02d80e902ba1c3c03087250ef62034127827105e21a1c3bb470f84763b946f8802f1c7e1d4c21f82b503c201bc02d833f01da43a43a7875520661c3c38d83c307a6087c2558c408edf038c6278069046a0a8c763475382ae39e200ac0b901d20052394c02f0886122c030870da2aa021a00ac151034e08ec00a81b1100e055c7d8401582a2069c11d8235056a078402d80b90ede1c347d88e230e5200bc03780ef031e2f0c13882f105ce1a0434380cd1fa63f44258914b21ee1fd438a80150cc61d4c030470d834e0ad40f0838304a61dfc87287310172054411a823b0ede1c340a78b8784760574754470d90a6055c3868e1c90a7379c4298e328edf01a43b78ce305463c823b7c2b503c201bc02d838304a61dfc3c090ff21ca433c8b587310ede12ac03981bd019e0b1c5c3818d18c603bc0d18bf51cd92e1e8ae81571e2d1dbe1c18e8b0ede45723afc64d0c891c364298e5885470a6c8ae8293009a06a4178875f014105460d380b902a20a8c6aa80e7058a0ad40f0870d016a0b9c17782710d02093c3c287e102c23b941198ec7170e294462b8ef11de610fc6f8848b09a11c3607382c5056a0784037805b05ce09c412790ff22d612ac3868ef7039a3234067470d895e3bca151c0e90545160e87f84b122d50a8e38681e1056a160c6a181571b320b145f382e704e2093c6338735029e0a8a5f3cbb9145e214663682331ac9160e16282b503c201bc02d81af0b06366414e874f206643fc1e1824f04e20bac3438db7096236c22c1c58310a2321a2c1c1af058a0ad40f0806f00b62f6403985831b611c365f3870c991b005c8654be782c2055416282b503c2056c1738271049e1dfc63390e50e6a2f9c641ce33053a3962615c1c9058a44aa5ecd14b18ce320a386c1550e191d861e283c7074e1d82386d0b70e1a06346438de7185631b40b08bd8990f06fc16282b503c206bc0788c0f07020efc19b8c8717451c360df82c502c21c346f38ea922ba08cc745470d856a078402d81af0e1a387414e8c878e9e0b9c87f8271049d1c360378073224e033c13884ab2239054605c80e9034e02e40a88eeb1aaa3234643803d8e1a010c0b08ee50672068c71f81a9031a0ad40f081b501da43a43a790a121fe00f41278ec704e20284649cb8705e2194c24f4c8d8e9a321e6f8870d067e06d4643815b1c7d321e15a81e100de016c01b80ed21d21d3c3aa90330e1e1c6c1e183d3043e12ac2f18c81889e10da3a6d15d0397058476382331dc905460d380b902a2078439d874d1b46214c22d81ca8e9b1d340ad81551cbe3abc01b8bb30e6632040428fd304e231ce163868705d51d360f0885308b61d3239dc07b056a07840c7873b1b4611f41c182530efe4394398814f1a851cee39d82b503c20e0c129877f21ca1cc43a6c15502b638ca0a8c74d034e07840a88da3026a116c07781cb9a86053c69741518e9a069c0f081cb1c4604d422d80ef1bce05446e941cb8e9a069c15a81e10172072c63981a318ee2ecc3bf8c83a306093a0e5c0b90e9a069c16381cb034631dc7e98bb3190205547574c81856a01bc02d81af21ee12c47e84bb382c243940aa8bb298ef078409a845b01de0554719474d8e9a06340d382b503c201bc02d8c731b4634741c181b100e6094c3bf90ff21ca45ac39884ab0e7a350a639c1a7056a078405c8c731c460e0c129877f21ca1cc40aa8de698e70ad40f0915d224e09c4127877f21ca05540b08c5197661cc45ecce8b04663aa25d9ceaf053a3ec2403c1b1035e3aba3a6c18d034e072e15a81e100b603240ed80b9058e01bc0e588071766368c3a68db69767449c02189d38532019c04f857117b1072e05c8fd11b6238ac0e5838302aa058414b829906aa115c1ce89d2900f01bc7118e2d0e9b0e0c0d884b10901072e6d891271c55) (ReplayFast.packedGroup 6 0x352a6f7c239047e3afa6f5cd511d9608d47614747888a13f43a380609a2f37bc68b82391bd50e561ca83c09bbf03b40788dc287270cdc0df81570726377c6f18e99858a0f1a3a3c747021d3a3614d804d0d461ac435b86ab204e01cc0df83c10616397a6efc15702c21aac35b81bf0a5212fc61c82c51a7e0cdc1678e8f00e638d41e0838b072a0c2c1848e5f009a08d47424d398b5206a40ed4393866e38d41c983c09a2b0f64027849d01421964211439382ae06fc5e981610726037406c8d4487270c24185839507160e4c1c0815702c206fc75980c505560b3c68a8d391a7a08e47464d398d6e1aac2948e5f1bbe34e272fc4bf0d461ac401583e11dba07542d4809d2022027a69cc02d009a397c3bf87151d2634ec1188d389d2708e40308e95088e3a5a72fc2531cbe07847404ddf8d561adc294862b1bbe3a646a182391d253a663168d4904723a6276ec1db03521d026efc4bf07c240ec23d802b0b12025c0ed4d159a2a08e46ef4eb3837e0f1a71ac1bf066e02fc1e34735806e0ab413a8e3504a21dfc63387150e6a3acc042818f1a6d38d613a862b207638d46a4862d1a8538d601b8eb30e4e441c4188085090e063c73c4e319c6e38c471a8d25088e0ab413a802f00c21c943bd895f03c2089c7174ed99b92376c6e18dd500de0ab40d780f11daf12c4764c05924213b1e076818f02df06bc0b7917d026d3aa676c8ea91d9208e486a8ed49d6708e40308447088608fc1138f031eb601542ef82149d5f01540154ea983be09dc4af4e8b8b7e39f636b86b89cef178432b86590149397e15681df04e6093a72cc0cd018208a400d80669ca7070c07d814c9c9b12fc21d4cf1897233c271fc2fb07560cba1bcc6d306f21b92178c0e301410ba617880bf05d10f2616283c89c5b0df41974e2b9e960cec74b4db78b5e17326dac4d90a5614026d1c80b101d344640885cc9a1f0df408f832e9a1715bc37f4d078ade142a681c4ed0ac1340607a818299ff0b2c1e34cfd89ce142a67cc6490dfd33c61f08436884b0c6c34a85d08837106c00e842499db1e6c18a4ceb8d6a1782673c5890b5533961be86e499c71ffc3ea849099bf15a4273850c99ab0bf481c4ccf8fca20442e5869309fd332e2738510999308241994cc58db20d62660c40d197b13942874cb9881a144a65bc4e50a1932d617d83309967206c3c34caf88261782655c6d9028e0d62654c25d073d32962db863e994715ac238855e993f15b464d4c9d8db2051c2944c9b82f6158264bc7fd0fce1402649c5bb0b7200aa5f0c2e317c132361d286fe990f04b41994c838216065a63bc78f04fd31b612e864098b709741cc4c5785ee0e22403c1e504d11ebe038806f18a1115e40384570f5e3d4a628c5b10c69313e26d854e988301c425a880c987301cc8fa4c278032083a607c6fb0dfa127a606c56b0ac92fd685a85e897cf013c04f43b987060ee25d9cce1240e0f6c80b473b976606bc39d4bb3976639dc0db8eee976706d40d881b91cf92e1e03084471cf51cee0d981b11d65165e06d80d301b238522adc4bf0376146c39d855b03ae165a4e9c6c10d7a0852429c5bd0c7d2146021809e900f115c75747af867e0cf47d847778b2213b42af474d838603ec0c1473b8ab62d5a398c0e70e230124803460789da159c2c4855e8c0303d40dd819b0305160e108821305fe0cba240c3d90a4621da22dc0d70076122c044435d8c9630e2081c183215a040c2af42a38b8a1eba14ec02701ee03e421e82998c02181c35c41cb8b8e1ae20d3c5770dfd05461f283e30d7104d61d5832c817301bc15b8383090100f62b8849e802b005401e80b91b02036c7c240b9802a00f462d8e0d01ae3e1201ec015007a036c7798015007a034c06d8e2b002a00f406d81a7017204d411a907b05263c9a09ac015007a036c03481a7017204d411a8806826b00f403481a703c2005405580ad017208d411d81351f62396478b838301de45740c68c0e826b0544077813519c60a8c790413583c20e0c129877f21ca1cc409a818d22ba160a0a8cc0d0546390a01ec015034e02e40a88d55053200f47758c57039500f601e82999be2035c779403d81a200f43a64151802a069c05c815105320a740ad8d1d01ae36c214ec299053a28bc5dc815d10a2366214ec0d103460d7214cc2c503c202ac0568299053a34bc23e80ef181e0e04854429d82c2055416281e1015a03441738271049e1dfc8728c83053a035c0c78c871d710a766f3829d1c390a6605580ad01a2116c6978bb9145e31b46b28b87177228bc0df80ef058a07840ab8d43190e06340ed8db305ce09c414c8297049e1bfc3bf85a921ca36d428b813688b7010c06890ca86bb06fc02181db13a6449a0a8c151034e0054056815b029e1c420a8c1a703c202e400a80d1015a05441ae877710a6055439d845b01ae3f42429c1e1008631dc7d88bb30efe093c1389127014206a41198c931e411dde0d381e101720054056815102c20d766d1835d1a5d116e0f0845b10a51cee711845b1bcd05460c6873b0eee05445f381551a392f9e8ae81551aca2e1e1198d9882a30784388815103c245748938271049e1dfc8728c508eef055c0b0871082a3388c0a88de68e2307846d18d4302a30e0c398914f04a5005600a80b9034e05443bb8711170d1d4e16287ee8e53))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbe0788ec8978711ec903856b1a052efe09183348b0b168c2c24baf890a122c7114b87838a0e5c0c1495f81d2221e0df80ce8eb303a439ac1c1019d13767de84431f8911f6260843a877f0b041df43d79f060b047cf43c99f0e0b047d443bf85060e560f2826687270e2c5c6870915890e2e380870515850d06277852107ca1ae216ec4ed193507b62d885d082db348c06780752071022e24384851ba102062a3845e80ff1ecc3c240158c1208ba005c6b50d561adc0df833702c205740ab8529097e38d45e983951a460b7403d83931a3207b40058d551a4e353c6ad8037057218b400a8eb3059e0b146a68d5103c2035413a8bbf011100562438d56801705840ae81570d6e1aac2948e35066e06fc5e9839505ba01ec1c986b5097e348c68c81ed00160bcc28a81af01e204dc3a790ff217a221c00a8005006e34a469a8d2f057218b40b68081049d00560d780f1026e1d3c883807b037e12fc691833717a60d8403f83411a5e360423e8ec701160e0412583bf059e00521a0c1af01e204dc3a790a1220e31f419b816d1d8e063c1c0808701160efc05780d5059e0b146bd8d6b04ee092c1a0846107ae13720b6c1af01e204dc3a78c7d21fe01ac6948d35057218b425a84611d92004c06a82531a560e041e4407f837e12fc691807f1a5e121c698407f81e206bc0358ec7031e0e041df82ab059e0b1403f8d7b1b02035422a8ec880ff04dc3a7910721fe01ac03f80851d9209d422a8d8c80ff01fc06a8d8d1ad611640f0824e801706fc25f8d231a8634946a48d3d1a6e00dc0c78d45096a18b415c80d7090e021c397877b0f721184231800b002631040b6825283db1ad435586b702ae0cdc0df852917a612fc71a8d2302ba0e5416e807b072634640b0802f01a60e2c3ac895f03da2e1c243873500c2111c74c8ea6970f00bc7518e331d760b140c7844717dd1cd639687e10e4e441c069802f010e06340c781db1c6e38e42d084470962133a0f6c0d3005e1ad419b8bd31a3207b474f8ea11d3a111c2588685090e01848d584d083db034c19b8b87059e07b439a4b8784ea2e1c11c8e2e970f034c017818f175e3a4a39ac39517a60efc1c082fd0e6a38c24afc337071606fc1e38157059e0b1475282391d291d661ca895f02ae06fc35b86ab0a520e5473d8bd31cfe1ad425f8d2302ba01ec1c98d191cf2034c0178b87090e1cb475987e1058a2eac73a438b85ba034c01781bf0d561adc0ab8529097e38d46918337072a05741c58bc30eb2121c2568eb305560b3c1628d170e4a1c9c396877b220e1f84043818d03b616841e084cf0702111c7548ee09a2f01842238ee1183f08e476a475987161ad40df8bd3097e348c1ca807b072634643ac83c697df0b9c13888368eb30b3c16287591da12f0e19b815d0d6e1aac0ab85291c6a0b741c5839512bd2ebe8aa808492bf06fc1e382cf058a3b4c11c8ede872706fc2c48deb07820e9c0ed438b81a6015c03581bf097e348c5e986b50a2a06bc07881370e9e40cc85e88870a8a34641c58393078e0aac16283c31f4212d47d54393871600bc06980f1035e04dc819872b00c21d3c883806b088e257c763818f0702021c1df8487058a307a1c5c0d3005e03c40d7813720661cac030806b0716111c1c9895f9cd6394473982b91a290e4e01780d301e206bc09b82390e9e441c763818f070202141df8275059e3cd21c5c02f01a603c40d78137047e08e43a7910707163b1c0c78381010a0efc13a82cf1e650e2e72590d51c890b760df86ab0d6e055c29484bf1c6a348c19b839517a605740b0851507262f0c03681af01e2345c61c8d390556143416e838b1a2a257c5d780d91d9212d47384baf837e12fc61c82c51ca9257e0df84bf18720aac68a82c5026e1d5c3fb874f21422ebc11c8bef1f52257c7ce4d1581b612b47644bef837e34e435186b11a2a2fbc0df84bf18720b1411a8f10975f06fc25f8c39058a0b3c155813721ca01645e98baf1e8212d487b80db1e792ebe06c8ec9096a12b47b3495f806213f4222810f0a7e06342d081da87170b7435586b702ae0cdc0df8529097e38d46918bc3072606bc0788515026e1d3c85e88870a8a05740b083951a2e0f0435a81bf17a612fc6918d1918720b14167807301e206bc09b90330e560e2c18583091d1a397c0168baf0472257c7af4baf9e7608d4787495f81b208e45d742dd866e06fc35b86ab02ae14a45e984bf1c6a348c35a8bc3072606bc0788515026e1d3c85e88870a8a34640ae8161072a345c61c82c5059e0aac87f90e505ba36346c08d7303c20f041c0895f1d1a09cc6b24887910e05d216ec1bf097e30e416282cf055606bc03680591a460cdc5e9816105ba35ac6bd8d9303c218b4443825285bb06fc25f8c39059e0aac6918bd302c2352c87b80dd1aea360c6dd81e10c5a0b741274d4b837e2f4c25a84ad1b752f4601f8bd09a4701dc16580ce9a2f03c40d7806d1a2d346681d8fff0c9a190268bc515026e40cc39581bf17a60f1c15582cf058a345c6e58e171c2a346401880db088e018268bc13720661cac68b8d231a3e037476b4d178b2e3b64018823900c2381c2238e0497871adc35581570a5238d40b08d17059e2f0a68bc337072a352c68b82c5178537ae2c481db0ada06aa6a5c1bf072a12fc61c82c51d1a37ac6f78d4d0462) (ReplayFast.packedGroup 6 0x2e4c13482c10b4a01c47878d6504723c0242fc17b0ac50a3e37c86f30dda01c403786590caa21d414788c903fa3c223c3c87111121a24070882d090601b4037848f0146028400d801d009a11fc23d80cd04d221743c3886511021e2c17b87ab0711217637d86f902f61ebe2b086b720711e1e036806f0ca216940ce8ec08b4b07f40fc8860891f1e1c416865511322304038806b0caa196446487af10561f5c24785a511151e1e41686f900e201ac03788cd10c6194446381ff04fe1e1c3c690510fae12441f583f31142226442e850b09ca139c42f489d80da01bc62b48998df216aa44ac0bf018209a4014847a8d132224438882d0df201b4038806b00de15ec34488cd10c6194446381ff04fe1e1c3c690510fae153424888b307d60fcc67e88a08d1321c4444857b105a222c4688651112a2264108868900de01c4784806b1c1a20b42bd888b09063dc445880df113922c6035806f00e238340508043113b08fc6c04899912a21c444488d1105a15ec4458b93113a02fc13481e50d1201c403588b101be226244ec871105a22242bd888b172622544688651113a22fc10888bc917f01b403580711be2071c25f8d0c917b01ac03888b19bf6416c1188e12915b130c16680ce913b2e4c41684830142006c021804d04d20b0444cc071113222746b282391e1d227611882351b1922667808f3b047e35ca44ac871105a120c25d889387c211ea3c5c06b00de1e2c0fc827e91171be4036807100d6196432a88c90f5e20ac3eb8801092215341f583f3116a33f44514863919a195443148898e12223a42fc071115a3f9c459485d905a1be4038806b00de22fc327864b10be22f40ff827f0f0e1e3482887d709220fac1f9889d0a1601b403884d709ce153c458482d905a195c44c482d919601ac037888911162174329864d119a21943d781ff18ee20b242ec88b00d601bc44a885d0c9207fc449827f19661eba445c6550cb62252444c88921e6193c32d888b11252226037806b03fe09fc3c3881b0f5e1c2444450f390ba1934431888b8f5e16c4413881303fa1732444c88b0c9a2222878c3a3073143be161822ca1d720443ba411189fa0442873c025003208525edc0e117b5438e0f1822aa1bb1adc1ad50db85fa0e8c1cd50d9839a166a76ec1e11db9435e0288130a1ab0fcc0f64d4b9a963bb2869c56f0a19434636486c51709433636c86d70871236e28d88da90a3037c42850c7850643162ef90c183ca084a85dc4e70ac142d60e38d0088bb035c258845ca1631ae41ee90af8b8200aa855c3d5090a117a853c5f71e412e4e0f58b929ec70ea47b150a585ce195417750078ae60eb4803467983920f1a33bc677019a19e284cc25d0541425e353869f0d5a1acc42482c3045142568be8174a123013c04e508f8aea1442846c19d030941be26d84fea0c315740c2505b80d601c4701505789ee1ae2825c6a90d6e0d7a824ccdf08391c7e38f86e0a07f15ac25250318db20d7a815c6b30a21409613c8088a047160440487568e3b1c74269501f84963fa238fc71f09fd40660ff9011863a403e71a85d2a00f195437f4adfa32a25f2517cadf145d36c66d884891a3d400e11a8f189ff318a431385b50bc13fde3c9831c9feb15d465b4fed88e218fa7e9c65b013612a25f7c1af17dd3f0e0fe91349f8307fc2e94fab8906108a7d3c5af0b953e9632c86fe9f471b4c1bd86e49f4308c411a8d9099db33b46db4f9785ea07f42d78db70d96427a7c3c71307e93e1636986e49f070e8c37f4f7f85060b9a7bdc56d0dfd3dd66ad91469ecf08e411a8f0a9ec719641048ceb0659355637b8d549ec31b640a84f5d8d661adc0fa4f5784de09a47a9c3031e830e941cd4f3d8aee142a799cfeb0a1d3cc6256848508be0fd4795c7bf0f913c9e81484369e43130421b4f17818202fc33f4ef9892e3bde1ed84789deb21241134ef388c2198c3fa87cc9de302740508eef874e3fe2775c54702e93b961f486b89dbf15747ff4edd856a087a3bbc56b08d21dda76cc0df00cd208e41187fe9daf08a401080ce9da7415c0ca4ed189ca3b2e36c86b89d8f0fc4761c5b10b951a3e34786911b753afe1bb8e3e9d7706fc6914eb787e2333a759c471094d3aa63eb88169d4f16dc12b86409d4b0c0408d83329d4719842d9862e9d430eb432d809b05493a7e1ff841100553a760fd82db05013a5602780a4989701e403b8c4a9d273cbc7a3862d1e9d3a362d885cd19db33b440c4e7f80e601dc32c8209054d39ee1f5850e9cf318b47a04e7586763bfa3e3c07900e6008c00b87c7094137a60fd85d29bcb39d46f484851bc939d624384891d6d39462b88e509cd7194437f4e5f8af21292728c6531c4538e62e68e35902a1e5a719c2f5062d38c62b78cb69c2309dc1398e109c5f031c061807900ea350c2ce85629c4f37dc13a8f0c9c4701e403984a49c2b16c42e648c58e062312702c4590a91355e03c80750ad2355a6f7c5b1049637ae22c86349b77140418b8d5b8f361fb26abc4e70ac935564e982a69aa319541524d4f902a172a6a6c1fb1b6d352e730818f1c4d35263d3879e9a8701e403a8d3d89da159269cc02f00c245544184d378e0a224269ac70510f534be36886e49a570b240f582289a530b0c8404d25809e028268bc1f103e61ae262ac6b903e640e2620c3d918a9)) (q (ReplayFast.packedGroup 6 0x194c44c85a7122d1f4e2aa86510df21f4a8a1d1430aa9453e26c8698a287194c44c8afd0e1629e28a0c10b104e07b289fc70514f144ee2aa86551296195437c870b227d217637c81f110b944ce2aa88991a1d15562aa87870ad616ac591513185ea0c52894ce35063915563c3856b0b561552709c6d706b515562aa861921e115563c3856b0aaa384c2d5910391fa1c2c48b4e138dd60e9c0bd91288aab1e1c2aa8e12a02b1da40c94e138ad616ac5b345558aaa1e1c898856b226644ec8818e13202a07fc085914306360bd44f14e138e1644fc0ff85ab0e16042c8788e130f2e20540f683f10c3e2b92881c5b10216450480a81ff22061b4c71c831d22930d8437251438b6238e280ac6eb0702252480a8c20a2831c2c89f85ab03fe0dbc18e8797102a07b46a683f116ca1854572513f8b56259a89dc56b0fa544ce3828ab3129607fc2d8810b1c720dcc18e51318ad616ac687512f85ea0d8c18a512d89223aa42e845a587e6020c2d2512b89223aa47614f0f85ae197c3454ee5809a0292449c6dd21f9222e2b38c2090c70f9c77247d98dba426a3e9c5ab1d7d169608584910fa61f643f3876b0a06320c26b81650ac111ce041849083e3218c44585a5172601e444983a702f603340658473205215840d5904f03e21aa40a7815d1e1d44a62b091058d421bfa787c35b078d389e0ff808304fd37c61608df090c70094013886298a3178430d841c8aaf013404f4555874a1bac8828e270aaa3c3c6108557073a40e41848303225231441e35129817a032c23d801d013e0a9c30c82149e1f43f4882909b1c4e3c3a88fc703122d2e9e1a18ba71c653c3e87890c7223e1af47879123821644864938f578e0a23f2787cf57161e3c3c5bd4f578e0a29e45598f0f87e607f486a8827902e20643cd87eb104e0c6a628c0bf019a0b8c23d82a5003a027a413c6970a05171e3628a928aab155487e86bb223e2c8a2aad1051c4e0e9437591210d76308488f85550aae18645b3824908a6343c75f8c51104e20ac3f387d70b4e245c309810b08a6092475f8c51104e1e5412c85c71e1e384c4ed83651c65384e7098a069e1f096412a83031eae0ef478745c787d2171a2d3c70b11fa29e408583f30b4d35963818d648b4f14142d3848ca2434464878511f8ace323288ec4f50302158288dc1fd1b6d44662b385aaa22f0fcc821478787c21e1a713c56d02f6389a882c3a50dd615ac8824bbb830a2eea889c303077a0e62888c2d30d154436385888e991b1bac646510b81960f1a884c027240d441637f86bb220716ac8785053953e1c145af4389a0a60e22880d0fb21e143f6544870516692da687e87090e0a1c2c5b450fda1fa1c0c3808aa6a1fb2b043838aa8a1f715c42d550f1a1e243ce3818705155543c656290ed8e162db2863c9cd21571c144d15099858209ba84bc025004e09bc0669206a0c3007410a505b89de00aa812c1cf019d3f9e2b88c209fa7140c7b8c7eb102d3d9e25e82cd04de00a490341c3838603ec0c24f3190861e4c3f283170d2e1402787c6bb0dd61ae47a086d3078d2b3e299853d159d3c26015830b1e0313c435c4ef389b6313c3f184fe9de3037460c44dd89ba3672775c69b0dfd3b662fa83ce9da312f43454ec18d760e4a75fcab30e162d8a759c70514b52c8e544870b164518d641488270c692dae75987090e162daa759cac30e0e2aaa687cd0f13813a9e1f890449cff44ec55f4b6796ce2afa713c5610d421ba46464e1386c638ca708c417041617826fdc9cb1be71c244d14df1859a1a2a6c6c1bb019d360620b84a89acb1c145524d55a09a0c72687c70b134532ce0f582c904dd2b6e29b85390a562b6a652c1c5019d26ee29c852b1375326e0dd81da98ef14dc29c89a897a712d47794b5b8dd63bc205cc1b10171044601f811092bf1bcc6aa48d187aa3cc2466ce111c4d1616257858487730adc1dc429d89820a72465c0e903b523263279098918f00e481248c184763d9a3e3c5710f8d22fe0d98eea917b15ac75948b58d7e3b423fcc0d70ff122ce162895e82df03c40b7483f856e20fa41cc4b5107120de017883690bf15b442f48a380aa431a450c4ad215522760e39060912b15e47e948898c9e3a9a440c3ab1a1d00561688014906307345e942dd8ada0b72417c0d3106101a6034882e90cb01b437386e900e243b2430c6e90dd6062401386e7215a032c90381c500f9215617e90f0905b192c65247ff8be6425a3d5c3a91cfd1e2e08f8ebe8ecf010c76c468985922d6a2d2c89511160282147c28f0c92123e44488d0851f2224468828f091e01ac03886550ca221c42d282111bf5169632886550b49123e43888890d1220b424186f900da01c4247886110ca1e2c3b387ab0ffe227444088b110aa228442e88b508fe313c1ed83e70a16228a458c06d00d60652450c4b91127338423d802907ce326c136486190c20a3c035806f10e22224344848f0ca208442d28df29117006c00e886384d2033423d486190c221c44448689091e20b42418269019a224a430c871105a120c0148787897211ea147c87111121a243c380e1051e20b424186f900da01c469280a30142012c43088650f161eac3ff889d1102217c45a854f189e135c28888a290c320b4328848301420134038806f10c2169478448618906028402680430036) (q (ReplayFast.packedGroup 6 0x2572906cc9d09de10da905c57321e147ee8fd8a86a40b1b6483652038136397a8ffc14706a947f608f833494cf1adc1ab49a99352299c5438537155126a64d4853b0a72298a7dbcac514d214ec54448c19e6e23046c34ee39f6e151c77151fb86de26d27f4c9f5146e3fa454451f981ee03e435c51f58c9e1b9c37f5025838216720e9c1d3204947ce4d182e11395468e8d189cca3e3285c1d98a58a3db0dbc1b98aa8933326fc1ba89988173078405c51eb8d862d124c3c97f130d1ebe1d685b70c9e097432091eb02f615b43d7839d05a607343b051eba30216dc327825d1ffe1912571c64f075a1b9c8f4498795c6261c1b489a0a3d315cc37f497f86e625fa8f3c2c105d5479653485351525119e80e8bb308ce1dca8f1ca5f0a6a29ea8f0c9790e12252a188c3110a0547768078314a3b71f8426851d782f615923a0c7411fe147561ec8438a3a3358477e82391e15471e42186e0a37f0bd48e84a8b89b613645454acd87e62b328d8c8150ba5465e0ea8096a3130474140517b98fa1f728a7c0c10b3d447654f8b3d8e122d720ebc3a7167a025c0eb80cf08d2162c42f4acd87e22b3258ac4db09be2c52857c5770a19208e4118ff085bb0b7418a454d8c5e208c2a64f298daa1ae42dfc5bf215d3c968bd802a9a870fac8c44ccf80aa107c62ac02904252e4e34b854a96cf0fac88e4b4da29e203a04bc09721e12cfe32984a895b713bc7454ad1a362203a565c8110fca38545c985009383194c66749678d9a2cfa3a0d1c703d919760ff892c8b230fcc1f88aca83e33dc486a4097a37e3afc8df85910e82418c0f8809716ce2dac5a68d0f0c3e07f432e857715a1197657e8b6b16ce2c8c20d84db07e611640f6880f20a215242bd838f07e611641088f2485bb38d40f641f1a0c61d042c881f116ce3e8c16e8aaa8b231aec8df83a70dd61c2c4b385770dfe164432e81f1153e29e45b3894b08b2418c4d181ff13822b465cf836115b52706385894b134607fc54f8a930b2a15f41c782111e5116464b38577074e1bac2c849678e161d045918967153e29e45b38b6b232e187c53447238e46203a4b3c1f10e830e9c37585790b232b445b541f1812e07c216ecb4d12ce16c45038b3f138207fc17a84df0d9a2fac897409785ba05ec2c8856d0b261bac3a083a70d7613b40bd86d118aa15b46a187870ada05ec1d3846d012e4672496c1fd125946561f88af69727041c0fb833295b7461c65b83eb020e4562568c653184118c62d8863083e315b40bd83a715a21aa435b91732072006c5c9919503e22b6c67f837b193f053c1ad4c558dd631548b941f18ada05ec0f8856295a315b40bd83a7193e159456d8ad0a3a707fc7e0827f023b1e3c40c4097823a025c0d551d183fe3a328e7c5b30d9619842f4c21d0bd1473601484f6a397140c7b88ec2a39307fc89851c7a0a2203a8e2c3f320de470e7b885d2a37f46fc87851c18a5212fc2cd51bf8c322daa714c3ed1fb63f642438e289b770bd426d8dbaa37b03042ce51bb89de3ff28dac4bb19c146ce27786b8a36341448274eef85ea07e477751afa32a013c0d54cffa07233fc1cd51ada1e20dec7c290f0a35312ec23d51a787da41128c9c1e52325465e26d84590a6e0fb426384ff091a1f543f45195835603840505031828e40c2779c4591de5413e26d8ff09cfb006c014841c9b031af42da8e7c9307100c2f0497f86da0dd44bf436b93320dac4c14c778af2195c04b8d809353413c53f49a5934a26a44df8537136926968ca8c770a7a26928cac9a70a7626ca827c53d14bd2c461b98ae386ca465a56dc0c3209d2b4625d859c86cf0d9c8ca4acf95a22b6c56791a695b346741cc4ad195a22b645714ad196222c8429a8ad095b314bc29d8ad8967b01d4010917295c72b8c2968b3ca34f2c542988ad4a34b1b1c3618a0ea3470dd44d151a187360e7403b919ca33f01d403b839ca33b0c24185802aa33701d403981aa9a2b01c468a519786de27828caca0506c62aa28c9c2c104d1464638489da9cd71af4735518f8d7a1bac18485bb0d7144762bb911ca31b07e418a518989ae142a8c3c4e50a150d9e1b3837113b5460e2608434a09f03240e6904ea3031af432b8ccea1631bac0158309216145fe1ed847ea2df012c04e511d8242144a3d1c65519190e3e81d87870aaa45bc27385690ac21afc37586530dfe0e3c88e80790f461b3c285841521611e8e2aa84e70f4633c267ec56919f945f6209850aa2f71b5c2e086b8a2eb012c071809c8fa70c0c3e980f5207145ce81c839b059609a28b8c2391b3545be2aa90f122d315bc2d551678d6a0e628b2c3eb0a21458e1ed8053083d24563858914a2c329e4041894aa2b71b5435c5159a25207b28abce390639455618183bb073143ae8758244a2a70c0c1d051438dfa15cc0c29038a2770fcc8a04b3789b22cda899c7030e0a2a82889c3f31de53bbe1b28314999f1bac7774bbb83aa4482585c055084125d61f98cce924707dc03d8249054d22660c7849090bb038404e47d3860640e488981848b4f1b4435c45558aaa40ea2d2c18517760e722aac5550b4a226459145a58aaa194c32a845310ba169c49186530df227243e989750b4a2c2a4bac65116ed1f4e32a89748b4f155432a865310ba114c899913b22861f4c0ff83f321aa450440b87d70fd6) (ReplayFast.packedGroup 6 0x1afc36089b913614d1e06d80d9198526ee4dd9346a47f1a6c35186bb0d8222cc900923e937726ec35d86bf21f93aa60fe8b26937726ec0ea86bb2245270e0fe891a93771b0435d90c6937326ec4dc492b938607ec495449389263aa42e94b1d8d2a0c52410c1fd20b91c86390882093671af435f86c1163a07f44d953538b5e427e84f85caa6a311142238cf2a69f036c951534d8e0a29820b6c1d10d361a8c37b86a1193a41b42c682cf02da0f129a5c1570a514d2635e86bf17954d1e35d90f0940b281438589e0a68b1a6c3508145038214a22a6c4590a994d0e32785bd0c814d0612e8265042517a636585e8a44b4534912533f90161e420d3c6bf075a069a99ec1fd06ca4cee17a8e8ca6730f9c2ac9206a66f42d42af533584b20e7a612c01b18494cce02580a4a6630bfc196532f88863e7a8bec57522f94a1e943802aa527130c949485f88e2217a932c1c724c92ad6276923a944b087417c8342928f251c55a824b14492b7e37886ed05422b7a996c6bf0dd215a437f532b8ace15cc0c253298df21bf41524f2b87aa118479583f6a50b010c9425327a4920f6c03e532582a632da991c4e519391c8e26d85b107e6172c22c8722a64338c42b7931f80a6142a28cd04309b21462702c4df1c09499e2de9266a63b15dc288531b8cd6214a98cc6c1065e1bc435c4a678d52299a98bc2cd04dd4ac6365821d25614c562ba8512a6270fbc2e55311803a019a987c1f903f6270a986c03300c14c2e011841e810b00bc042530981e204da081c1c5072e040a983c4bb1ded4c162fc8228a60715140c243df87be107a980c86111c54bfe0178060a5fb03fc0a652f780324bda1c3c2f9070d4bee0e38182a5f301bc0368deca5ef009c20f52f58052009c18683dc9d033a1c19c8e80a5e71f0439b52f183d60b2411352ef89720f8421e5001858e477c80052ed8ffe34a42f052eb87b646a295ec64b25794ba625b8668a5cf11c460652e585a208b2971c58b0b554b860858e328e2f015438b8216a5bf12b426852dda43600ac08a832ea5b70e8c199527186ee0bec93892cca5b3049c2874e3f825a38fa96bc4bb08f14b5635b86ab0a5149be360926ea5a73b44336863ea5a31bf428652cf80aa495a966c37724894b2e965836506de278a965c9a306d22622964c1bb03054b1e329865b05d11f3663387cc833f067c0c252c5909208aa961c5ff18814b060db8517249d09ae03b82c9019d07ce135826703e618fa95fc0fb11391d1e0188746a57b16dc32050bb8ad242ea95dc33f1f6936d67198d5b1b694ae63958060a56f16f463651458766451295ac63b08f5368e6d185eaa5670bcc34c52b185f20ecc1a14c5b874a316a957d02b0bc14ab6636825d22cd31b63278c6ca557182490c52a9842a084c953c3a905f64a961bb832e877306c41dc52678c92499a8fec3ab23f9475e2b691d69c23196c7084f678c763d9a657c657195d23261d288c8918f035446348bd8c9a22f2936c56724d9496e1d1925a894740ec03e44a189461be425052a3888600d40304bef80da2fba04bd26b012d4a863f488151bd14a7e40885d2a53b042c8a3529b824e434a94cc3a90dfd4a5e029841ca52b41ac8269146a5270b1c3ac5291a4be0baa947c07300f2129a946c07500f21592945c149248214a2944c14906b54a1e909921ea50b037c0505283968e2bc42968b3486d70d9c1b55281957216cc55f527f8d6a1a9c1ac527d86ae050c1e2527b89b6140a93cc1cd078949de0dd895ca47b48f456252519e8608d46ca51eb8b7649428d9c6d92365434686891eaa4eb0a9c15482e304dd04661068118a4e7436c0df8cfea4e3078c902526f85f63a2a7dbc7051f6d478e337925f0d1509ee125827a94c3478c297853b14c149b62c48d0298bf260462f8932a4d71bac1d391e890971e6c42586e0a4d310142748510a4cf19ac3204f018daa3c02928c65124a138267b68f0504f23822929c6510bc2014c929525780f2495a932c1cd0735494e328925318a1498e9098eca95bf260403e8adf12694986160826a9d9713b4765525f85820b1c320509d8582099a62fd09d18be09d44be47f980761fe292ec1e504d9496e17e832e984f0094613525987ce13da92bc3db0055495623f85b924a70f6c2f05251803600a4628524f81da04da926c0e312c94086165826e95bf1b9c8108adea49718b41275249a41201f291dc3e708f146ee35e923b0d7a487c8dd52479b3a3e4411c8f4aa29f02f48a7411987560462922c147240a33141678228a4870b4c33f5241897e10da91fc35f06fd4886910897aa47b296c1d98a18a4770bec765523988da127a91bc477105948d68d48564966f2c5459b8b18a467075487852319da2338208ccffd24360462917c6d724261ae208cc119065d48b6018806097a718b45e9522b9456092c55f51d18ca209b490e882c918323048e8522986de2a42913c37306ea2652912c1f90489488e1ad80ff0d7148865c5824b14b5487e36c8f00a43b19143378266929b253c29c894ca4370bfc180802aa4270c1490d49659e2e1a2a4a8c95112ca14dc4ad48c1a426230290dc307005548661688228a42f3d2c78d82351b3948560bc8564a3db3a9419982ff005526668f68998a42708fc1188d6ca347468c1b9836f1589484636c84f1060e1ae2907c1ab039e)))) (q (q (ReplayFast.packedGroup 6 0x63c9648c4697ab257c32a86f70e5e07dc153853305ca09c45ea815d029e2f945f1818d106e2fa25f1c6bf0d8204c40298be297cb1a6c35186bb0d820d644c392f118652f8e37a81bf1a46076c5f485ab01a634e425d8c7497ab30444af86550dee1cbc0fb82a70a660b94138807717d220dc0c6818f18a62e1c0dd818519362f4c1208cd697a71bd434d86a30d761b041bf815706be4b8c900495f8e5e1af435d843f0c4a257c11a85ff1929257e21f872f088e1aec35e8625046a17fc64c472f8d7a1aec32a8c190e5e2f4c4af843f08861a1c653862492bf2f4c06d8c190e5e0a0c4af86bd0d824dac17186550d022f545f28c7b17c64a8c39687e109a212ac257875917d931ee9c0872e97cb1af435f848317ca31c602a842297cb120c5f1848517ca1a1c34f86410f0d2f565e98c190e5e0a0c4af86c10a661bd434f86bf0d4219541388c71095231ec243848b19de20dc0c68bd50aa931ee06d8d3898e3036c35e86bf00aa3eaa5e9cc190e5e0a0c4af86bd0d7e19541388bd326f6015421f842309062fa4630c0d31a712f4e630872f0506306437a86bd0d761954340843f0c4a1a1c2f19267194e2fa465684a917a63422630cc1917d209c40698d3918322fa42418c190e5e0a0c4af853304e231846388c7599f612246794c718dea1afc36086a10aaa063441b4c6185061a7c32a8bd58d0e19022aac47b235211fc065855503061582397cc7518322f5439780d304e234e42458c6f08961cbc60c8bd501a61af435f82710d02106c343848318fe20bc258915e8e5f30645ea80d300d6195437b82a700ae1bd435e86bb0d7e0b94138843f0c4a1a1c63a8c7f088612c4637841b0bfe120c2528c5d105e12e415e872f1a1a06b44064c1985264dd460c843f088633da60cd37526e60a4c14386bd0d7e19543408c19012a026c3438bdd18e231ba60cd37526e60a4c1438c6100de01cc02b85330d7e1b0417186550d024e1c5fd80311832006c04c804f18de31c42609293255630e463d8c5d00c206b425782b51fdd31c6630869f0c8231fc3c384b118e20f549c24c19a6ea4dcc149828718c201bc02b86f50d7a1afc17282e30caa1a0404f84830d0e2f7463f849f09620ae425c8c19035a30e29c3c04b02614e1624292df0c5a4dde3ee8c7d08c14dd61498c74a6e70a4c06d8c7499ef4ddc6374ca7887e1bd434f827105064dd43208cf30952329c67b82b926e617fc3c3872f191e33bc3bd81e124953eae7d58d38a703015435e86bf17b94df60298130a5bf121496f4bd385721e1c67d83d509122f4a674c6bd0dee1b04172865517c234344dac07326d60a9a299c9b502ba26d407986c1004a1a6c35186bb05c614cc4c390df06b514ce4da853305ca1b0435e90e718d200cc674801f17c212ac340811303b6336c682c5a11d52335a674c0cb136a03cc36086bd21ce31a4299801f004a0b8c459869b0d460d641138c33846a32224dac9b50a66017436086bd21ce03ac63c803320ea0cdc09f8163186633a487490330e564df403080db1a094df6299802700321af435f843f084233d49a2c4431a0933a60da823519d20d2464c50758d761b041bf898719b526d600f869b0d4226d49a2814120ea2f824dac53305ca0b8c00f86f504e226d42d584bf0eb13aa606d844709aa46ac03049b58d761afc567843f0d821a8c35d86a1136a041409f8157130e2d864dd8c06936b326c0c6819d106e26ce4dd8bcc8a67006439c93808a571aec35f86c116c226cc2958533136926ce5b086bb0d824df44d94b618d7a1aec75489b30a5e07f45b04ea98d7a1aec35f852b0a663aa29c0c2e326fe04fc012869b0d464e0430a822906b64e0e0ae89bb17214e069bf86bd0d76189409f801f0dea1a6c35186bb0d7e17fc1af88b3086612fc5e085ab159d4dfe35d86c106fe261c5d6537d8a5e26fa8afd15f09a14dee35e86f70d7e0a9c4af8b0aa6f334ac69482a692bf00a400e895ea6ef013c9a453758dea1af435f841b00aa12941ed8420a6e712a45f18787105e121c6775371873e07141cc4c9789b6325c2a44ae593ea28dc1d98a88947328e44fc83b315251546534870b15c9125624a8551260d4dbe00d802908414a3e272915aa33704b41d58577233522ae1bb8cb4913f01e403b877c9137226c29785391155226e44d8533113d140626c852f0a0137b603c807700ea0e741d086fd0d6e1592209c657082521fe03c807300ee01d40418e0d1bda11640b5887e882715d4209928ea6db10348c34cb98ade32e29b5c017004208529b4c2b70e31312e3278c4a9ff7196c7fd4d5180e601dc6a8467b8cf6190a9b3c07300ee0a94039801700ee008432c8215053d4d9632b8e229af3031405d82ee9ad335a43168d78a6c701dc03a83a50739335603b8075074633529b0ccf109494d7e0148027061940ae2ba8413205632ba97dc02709e6303497d855e994b0e9414382c5194a40e28d0c02b030246829aec07700f20d729adc25d074a23249acc2a726af038c04f53559576496c0289340a45334ac3ff8640a0db1c04547428187e63b0a08ec281023a17424dcc4bd0ea1074e1b9922882db1aec36086a306c2261c655816d03a64d141b086bb0d82261c0ed814701ca058a0e9c3610dea1a6c35186f70d761b04350919b130e32ac8368c9d059e12fc0e949b18d76) (ReplayFast.packedGroup 6 0x942298cef060e0adc6e7835117da180c6ed82b91b922e3c32788530451180e0138609189a13c43018104856f0c1c2718cad004e2f3c5e682bf056e376c6e486090c72301e90f8c4c97db0e046778337195a02cc07583511b82301c68990e90e9e42f45f684c1097e376c6ec82b9117e37241cb8dc297db32b41558027003e06b40678bed00ca376c3048436980f37540598cef195a0d446e0833701d60d2487490330e56496c2298025180e4aac6ed4c0789c60064012865f057220b46e4825d1942085c6034cef995a0aac3aec025044d138e65682ab004a089c6568cef1bb60ae46e48cb3057e373c1cb8dc3004e007c00c919d070203ac0d6833706a2370408284f511b640ec6ec8dd3117e138c3ae4cef995a0aac0129304995b371c15d8dcf055e372c00f88b31b8e0af42608dda978712f431b8bc298c710fc2d18c7b036e06cc0dc8dc11b86373c03a92a30e5a1f8465684b91166372c214c157048637320f5c057095e31ec631408b81162f3c5e689b31bb207bc6eb85a31bb607ac6e482b900de12c463d8029003610a421b92c3087e113c6e88d1300ae33bc68c84ed1092149c6e081b718c533be2588dd303a632b431683d526ed10a66ed8dc9018212e42148dd30c8e18b457680671a252bb62238aec811700a421e92ef189a10e425584bf1ba6376c6ec8cef1b8e07ac6e4862d089e112c6eb8d131ba2022c2d183d526ee20f2677c4bf1bb212ac227844b1bae344c6e8808b0b460f5441e87dd046a31f46e2846103ca18b46e44003836a016463d800319421c9438a9093027643a428a800d19d214ac6ed4ca198f632840304003836a016463d8001000600cc8748dc521ca34a43048ddb19d312c415f90f699a7016c6e4806f0e4a2034662823b1b9933166e781b502ae3702656cc7b1ba6074c25684ce994f0ae49254bed835a0aac1598bed1b9532862238dd699334a8c6e841ad9baa06b425781c11bb1318e87b8be58e2a4a8a0d6cdd518f62f946e381ad037a06ec0df8c631b8131ee06d8c7a98ff18ec33f4c639b9e370c6ef82bb067e318a63dcbf71a2531d62578dd4980f00cc6e24be597ca17fc064822900522fca5f2c1ad0192344c2ff9081045234ac1168dc518ea372419b8be51bb601bc15c8dc11baa301c06d81bb1bbe1c6263acdc5047e372c05e80c922ed318e036871898a7145c6eb4c4d898210f2623c3a920d130ce074873c983312b41ea84608fff0f8403c8bcf179a197c3428dcb0bfe1ffc69590ef25de498c68c4bf781ca113c5fb8dc726222fca5fbc44f01ca0f345fb4c1585a6429c2608023019d30263428ef0980f2f3c5e684ad095e374c6ec89b325dd180e1678bcf179a009408086030d72487c36a822e8c0700941678603045130062de922e97ef371411981611b992fce22785ff1cb210da5f6c0e7019d2fa603782b721ed2f9612082351b9a0d3c6e34be387ba3aba5efc0bf018219f203fc2b9049e01fc3314bd589764ce25e9c3d50e2237425e4c0dd1ba92f162ae903a977312c46ea4bb1847e37125d2cc3b0b552e6622590a6972344cc5bd4b619572293c1d98a0e956b282c55983b3149524ee4a58931076624ea4d9c51b0a4221224d8cbb7013905be3508528829705bc30492ef05a208b42608cf10c3e07040a59101156926361d293709197232c13b82731bc5232e6ee82751d091d8629386b88e7f484c6624145828a058a0a5c14b0a671b642944313811639920e9c1d31cd212246ea41d3891612146e9416f8c120b44260816f0c9219fa0b7c2d10c12130495581ef0c8a19fa0b6c16f0e7e4e0c0b7873f26fe1a6c3518bad02da0d6c0de8ce9097e2ef45e086f50d761b042d58bc50b4626620b6c16f0e7e14cc17282e30caa17fc5e08bad26fe1bd434f86a30dee1afc36093791a5634a4039895f174a2e740b18b9102da074c18981bd0e7a0d442d581d525c62ec41cc84c3097606145e4864117722e64316838313191cfe36086bb0e7e261c1bf815b16c11cfe0b08155089e1d9c34d86a30dee19541ad85ff26f114ae26092ab0c1200a421e445b81da1c620b7c6c10d761cfc1bf845b050e01cc29986f50d361a8c17282e302ae05bc0e881d50a560e7c854835f20e64802397c06f26d114ae37a818525c648fa0b7c73f0d821aec0ab815d06fe0cdc22d82870e5e0b9413889bb182a30045f9852b03be1d840c6819d17ee05bc1c18c09069208d45fe47619196326c0d681bf17ee04ec604874f21fe20fa39fc72f04821b0435f853308b6257c143872f05c609c465081df180e26c40c6819d039e311c0778761199a20fc39f8c629363116c039872f00660b94171868113621cf40de8cdb095634140ed49b18d821afc299845b12be01740b1495f83464e1a2aac3f309b2472a0e9c6bb0a56074c4d8445b8e5e116c2aa815d136515561208bde88b72f5406d895f0e5e00cc0308727220e195437b81f7054e14cc1388d39106e116c241848717a609042aa4bd385ca257c138883717aa036c397803300c21c9c883845b1a72195437b81f7054e14cc5e9815d12be09c45ea80db1a72120c397803300c21c9c883845b0d7a1afc5f18c0a97a70634241818f0d7a1afc5e98c4d17c7112c20d4bd380ee2e1c0dd8c9b17a606122aac18d0dea1af435f86c10d42334466983db0aaa108c12e8053180e)) (q (ReplayFast.packedGroup 6 0x1bc3a1914b0f66319c3318ca70d0209c4175434b97ee344c11a8dc50572372a15fc2c105dd0ae61608f7e83d74bc480582a682b337540ac8dc717ee344c0f582c105ce0a0c11a8dc483d731ec2158ddb0bc607ac6788dd317ee344c6e4862d056e374462080cd214a190c5768dd6856f18b425a80350886074c1ea8f2b270a172460d41eb887e05646e3842b1bb60af42258dd51ba207ac0d68d0d1b922fdc68980351baa31ec0ac8dc709620adc03c80cf058a334c03042b79baa12c463d8bf71a26374c0e983d50c5a11845f287c883d712fc25c8dd91ba601c40c5c44b1ba2375c5fb8d1318c607aa0acc5e317ee02dc6894149909208a209cc0671cb2161a045c08b21bd02e605b84bf179e2f346e580b9087a145429189b31b8205643929093045608a419b82cf027606d46e740b99bae111c63d802907a60f641f08dd11ba612b469592191b92376c3429384816f43bc6948dc51baa02dc1208dcc816f0cdc1a783491b82000c6e740b38b6e1782057c3d91731005616190de800b26cc11440018166370400280011b8e0cfc6e78bf71a260cdc0d683c7058a08e46e540018bfe375401380af086e10fc0598dc1003e31ec00a8dd9016e344c00080b5036a06bc6e78dc31166372c2258dd125461cb43f080b909a2120c76f81d281731a043428c3f1bb5000601380af087a02cc05b8d1318f614546e080eb026e000481984b10e56376c9518b991ba102de01380af1901005663d8027015e10dc0598dc1036e12bc000844f1a25000601380af086e10fc21e85150166370400a80eb026e3b248198001257102be0598dc1002a03ac25584bf097237646e98dd5036e01c463d8ec90166370425f8c531bb1001600284bf1bb202cc6e084ab036e375463d80eb002a12e46e980710e3100166ea8027015e10dc2f18435002a31ec6eb8bf71a2602e409c84471b961d5481980b70e361cac6e38061000a087a05cc027015e10d409c90330e56056405c40af829240cc3958bf71a2602bc6e380b71b9637540accbc925464b0c6e840b7804a02dc161813c815f2fdc689814920661cac11c81591b9602bc05b4159889632646ea414982b2373c0c580b5016e372c5fb8d13029202e209cc0b31b8203ac28a813882930b3c0a4418b8166370407590e882b302cc6e080eb036a43a205bc0b31b82016400a80eb004e056416182c50582371c6e78dc9036a01bc05b82b921ed056600f81ad23dd052600f81ad019e02cc6e08025179e2f340db81af1bb2370c2ad8101015a08a209ecbb9260a376a05bd0e5222a04f45f88edc816700540758027179e2f3407d80fd01fe370c03680b3031605246ed82c705a60b341688dcb1b9e37246e38bc90706016c05b83511bb20ee46e988bf09661f2a05bc149016e376a0a4c0ff01fa2f3c5e6902d016605246e582c31b8e016c0c580fb1b8601b400a82b702b20ae48b542b781f6370c05981491b960b146e782c11b920e0c1618dc703c2062c066801501d6009c87f90bd04a605d4315862d0a8a481c6e941498166033407f80fd004e00945e78bcd056e371c056843d029208aa15bc0b3017e006411c90cb1a25062e05980cd01f6370c00f81b11b9e2fdc45982cf1a26372c05cc2391b8d02de5e68bcf01fa03fc14c40b3803e06b405c80cf016e373c0598dc701fe03f40138bcf179a40bc2278d13047637341a58c28817302cc6e382b9017237240f084ab018202dc6e7805b01f6370c036801501d612fc25c84c11bb2374c6ed81b30a8e18b43a1857f03160e0441c8bd31a2608ec11c8dcd1856372a05cc0fb1b8602e40d982b6817312e407d8dc300da005425580b31b8e016c1e190cf098203ac0128dd3017209bc1c088bf056d02e66e984ab00da005402d8743031618ac41680b90a8e0ade25f8dd8817312ac013801908ca118c1ea84831ba2112c20f40b7816e130405b80ff01fa2f3c5e68299004e02dc1a880b7057203ec6e180b31b8e009c07e80ff096e0afc86783b101d600945e78bcd1bb202e46e988bf0706372415b86390d72149c62640b99b8602e4903847b0ad6158205cc05b0c5618ec05c8dc8896f2f3c5e683511bb212cc6e983b9989a2f0c3b043518a46313215fc0b7057203ec6e181b10166371c02d806d01fe03f400a8bcf179a0f0c63a8dd91baa12b46e9852305324bba05bc0b7057331ec6ea40b79bb602dc0a080fb1b8601b400a81b10166371c02d81590e86062c01382b91bb24bbc21c8dd3089637542a388a11ba10ae60138bd882b303f407d84b7096a37646e9903d25dd02de6ed80b31b8e016c07d85e3016e2ee431585e31bb6370c0d8806d002a452c3fa8668816f03ec6e181b1076202cc6e3805b00da03f400a80eb004e009415b8dc903c20e0c05b82b9067220fc1298dcd04e218b40ac8dd31a262ee41e190cf047205d46e5854523ee481a15cc06d002a03ac3c090ff219e45ac0ba84b50a8a40ec6e942b784de3d0413440b79dba1dc48c283b8816704fc3ae40ad8c0a182c35c401589c632b45e78bcd056e374c00a8ddb057e02b46e74015804e009400a86090c6e0c1c60340ad855632b401282271baa0adc6e984b909c60ae46e4863d195a02dc05980ad01d6009c00c8bcf179a0cdc183835106a6487c35c8dc1086a13d4874843f1ffe1d5c3ff848323b50ade2718cad0556) (q (ReplayFast.packedGroup 6 0xf2765c0d325fd3ad616290a895db1b7486841a383462bb25d8c19b17613abe324931a9d3701ac97c4e8d89ca4c82742c56f0a253a0e18392229cb3192490e4de38caa49d2628c65118a11976187865c9bc3159c8a14ddf8ad648e26eec6e91d95376e32491e29bb3408c9274dd7842208540f293289bab03845f34dd380a241926e8c2c30eb106860d79308810b09d404240b5838e03d40d080b49b9f15743b94dcd859a18ec4034dcb8d5243726e4c6a70d6a1ab44d94d198b5e14bc68c4dc7824e32da6e2c6cd1b8716bc6e0c21d0bd5353e2bb91869a3334648214d3d824a103c2874d39844607d2646c65b191917a62d785e89a171afc6854d199a9e1fa2282c10b0a09344e08581929a23106c210804f203933162e68e35198934265af816b124d34165c28b8d0cc22e2a67dc56b0cae11b420184a699f30ddc96e812320d133de544810b11f933ce5fb823d046e3bfa33ec6450c7e0b3433e4c078aea142a465cc0711963782677c4e71c62162430383db029e213a675c5b522b5334e9af8150999309940fa4cc585ee0c6a656c32d19571aac3724ca188b2208c3174c998b5e198a643c4e5196e142c02983d9083d320617d91ba8167192c0594c7b848635d263ac2f91075166683484c502461662188c7e5062220ea01dc03b07ea4bcc0434c6783fe2c764088793163a1732631c2270d664b9a629c37b1a5d310e10882150caa45e2579c2a30ef92b4e77e8f15067e3a1a2c8c59115a60fbc5794c2d85ee47720d6c5b7044e195c05988bd03ca013414481ac831317e49724183830606240e3855e985736a42438da69837379475a4c0780f6232c74182791d352fde78682411b112fc603d82751c112fb60a8843497d3122c2448fd097cb03840514bdd876629a25e9c0ef0e8d02062598080944b0fcc8e540f981f2416a390ca250e4217a25e7c3cf24860e625e6c2fb24de3c925e4d3371a792f0e649820906952ee607a8184976303d45ccc1bb03092bb607089bf8096027a4d9c151087122fe0fe915687871be437e83c306d733ac199436786d60d9a451c645054e12f477c436786ce26fa443c64d1fd921260fe8605063920e62e282268fff361c7c784431f151fd6012801904251f2e8c485cc88ff193c12e83a5054d0fa61f4847e8f933c3c12247818ca63fca3b8c6491ffe4c6a3b0c6e719f11d7633592b68eab19bc62147359a221dd238dc3a924360cca331c3f30b9518f635b86b3041a106419986fb0bc118de20a908e8c170bec1bb81230661182617d83771955181671a85ce8b0f051c2ad8223044a180c21885868c070bec1bb8cab157607441e2458786ee15fc2c2c051008e058a2bfc02b022a4aa22adc2fb06ee48122a9c1fd1d19138e36e905289a30ea466444b780f212ec39a44658d7a3e921efc649105a0f7c31f442989ca45f21e1c405083214248f643b98dd215ac1a8c6c125310d3e2039314869719642f043498756321a175c749021d0b262979116856f193c12e8644844f11c43af421f840e04bc19941ad813a02fc8238268833f196c901413d8d6a1a9c1ab40b9895e06e440640b785a6221a03fc49722fd005607a819e801b19dc33e84bd0c89000e32688528003000c0008bf71a2603a46e582af0562371c6e7807f047e00346e24003816e372c5fb8d130472371c05b8dcb00062fdc6898bb103c6000405f813c801b078c5fb8d130692373412180151b95000e5fb8d13000600346e3807f0692373412182411b9637140f1801480ff000405f913c801f0bf496d400d80022fdc68982390171000e03f8dc1000203440608bf71a26015c6e781b5001e372c6ea80031b8e0cfc11a800d1b89000e0078dcb0006373c5fb8d1320163714019800100fe37046ea81b501a2015c9788dc917d21c54650400f80062fdc689823f0472003c6e281e31b8d003e00080bf17ee344c11c82271b8d000e6e7800f1b8e000405f8bf71a2637540018dcb047e43846e2418b83c62f8a001cbf71a2601fc6e083370005003e19b807f1b82373c0da800101a203045fb8d1300ae08d411c8dc51b963754006c00d101a43dc38c8725222a003c951821f1ba2178c620400d8002375403f8dc101a22fdc689806f001a372487488a32066374439592a282b3177c5ee40b981d2372a03fc0b700fe372a05bc0e9000101fe5fb84291a250006000807f1b8e2fdc11c8d12816b154c0c2407f816a375403f82c91b920b446ed80cd00022f245fb8d13258617fc6e88cf1056e374a05ac07f05560b246e48dd500de2fdc68985ff031602e46ec408b80aa177c6168be280ff37542ff808b0bfe06b42608ed680032fdc6898dcb0002371c2ff80b6800337546e581ad05d6000425884ad1bb6374c1638079019d00066e580010856376a000cdcb02b20d2c6e482b51baa31ec5fb8d1300ae01fc03790f7222a3b7419b874310120bac00081ad016a374c03c80cf058a373c19f8dc1029a14542918dd70b0a376205acdcb02b20d2c6e482b51baa31ec5fb8d1300ae01fc03787430f6618b4334407f85d60d2c6e481e117ee344c11d8dcd1b9605640d680b5198a0b14067842b05de0b9c03c8ddb0d0209c46e9862d00fd0bae1a58dc903c20ad45fb8d13047637346ea8c7b1b96056402b80cd095612fc25c84c11bb2374c6ed82eb02ae06dc6e042eb8c5a) (ReplayFast.packedGroup 6 0x163c0b3826b0a9a0dc42c681d91622033a2a6c6d909ca3a347188107029e10c47f7921310b622ec3b1887284d71bec0b383610bfe47fa002c14718a600144e78505075a414c0b5912082cf0f141629110800b00145f78c410ec900161358ba51a26163c5f783a50df63054345918b02ce2fbc37d8ba518821a2c32f81d918a6041c00283a50a0a0eb436c8d130b1e42b42bd89cf02d20ea41af91ff02c20dc443d8a37007a153427e8d531db608e4767454d96622c6c57b8b2d0b66153260ac3a918a614141d6858f174a273c68a816884d700141d28505075a2e94689858f215a2fbc4e781690752314c0ec826b182a34561b88be0982b38ec37d868b1c7a08e46938161089e30541aa4005974a1bec00282e305a21a2a002c6f10dee0014689c6fd0b552fbe37e907291532c6c08589bc86e3216c46b88a9117621cc1b88c1e974b314c1c949cf98a6273a52cc70914b123be013801d026121ee1d68147019e0e9428290ad0dfa1bec12b88ef1ffe11bc5f786410cea28dc5d2887a946f3ffc1f08cf1146e484a588c6fb17c219c434549cf874a22367598169939e34cc68a86f102d222344e786df02cd223668987651d1a223469a8b10939f1bc41d281691a2a34cc4e783ad0a0a38c40838a2b062e1e643b488fd20d62a7a4e7c2f305ea0bdc45a89ce9a6b22d41ec92129a6705a4718814f0d4e1d9427285290b1a3eaa68ac3a91345344e7188d0382ba34ba0b4c6fd02d216aa60fc16b253a413468948538cea214a0b4c57b0a0a0eb41d483a502d2416c60f4c97939e4b844c541698a0a0e942bd83ad075205a41b08c1f91fa28ac4d18a9f19ee1d8e0b5876297df1acc35a85bd0b8a041421b802b146f0264205901691df191432186b510f70b4481841698b1e07642c68bef0b1e16340ec826b028e28dc0b14167874a05a40b38a2a879703140a38e8d1c621d940ae83d90795059e1d283ad0a0a074437e85ab0b1a059c0b483a910f623bc1b08f7497df2244067416983a21bf42d5858d03b2059c6298169019e1c1446b416982ce314c37d8169050a0b345f7416982ce314c0b483a50a0a0eb44778c97183e0b8c1c94c1f818a1bf40b081d1215a07646818ba51a2a34cc60f83831b0a08e479a4c1f983e3562699cee107063dca68acf991b4a08e47aa4d0398a61bec5f74c978df60b441618bef8d160e4a477c1d10dfa16ac2c681d902ce0e9443d826b028e058c4778a37946e00742138066946f051c1d2873f0b0a018c0219241044a0d5475a8d0291df07641e280cf23fe008c5f9487b828e3a34718876502ba0f6439f83c5258647fa0b4c167028e314c37e81d90b5616340e883a502d205741358e8d0eca0f6439f80cf1a6a220a39fc0c50797484c39f426b874a05741d683a904d63ad41e290c9059e4814183938721ae0a7a135c15d028e0eb41d486f70de249fc8ff921104d604c49c390d7002e374414f416982ce314c28283a50dfa16ac2c683ad03a242b41d48e3110f6051c28a8e411c6e39bc03681af0342439481981691d6a0f1472b82ab05a603745f784b11ce505a60a38e3700b239840b48d3302c239748ff83cb1cae37441ba888282d31cac06d934f19d2399c0578e7282cf1bf40ec85ab0b1a15ec1d28505075a0744856851507521bdc37883c120ca3ba4697815d02ae0584718816702d221ec7208d331cc238dc737806d0362015c06d81a121ca40cc674872b1ce64d3c2fb8c411ccd21ee4c788ef021628da0b4c51502d21ddc1d98eed1faa3ac46d281a101b600c4819872b00c24d3c21f8fcf0a3631041ec860f205e108400d903c8eef2624474810b13e905a67208e610eee0ecc0b58a0082cf3dd40b3415980aa05620b3d0ad143a23ac43d898b143e042c0678e411a6638dc7378c97055605a40b38d149dd307441e086fd0b5615ec8568ee9211f3acc5154ee9a11e3ba41d987051a123bb2774ca01131223a40b58eed1dd21d8c0ae810b1c622b92847d08f02ba38c47baca9f13462a2467b8f74a11f3ba47da877702d62a7a832c3a920b70d8469789868eef1ddc47e4b93a0824df239fc6d921861cfa3b2c4e51a0d1d8e0c987650ec61e548288b93062d3eae2f88c409eeb3dd482c45058dfa339c28290f09a07432414f4bc987660e1a3bbc3b311d114161d683a50a0a1b44276926d0b12340a282c6fd074a0ea41d6877717922c8c5b58d0f2206416c085861f0aa23eac6978361228e1e5c3cc88150fd6419428285030a6e1a4c30c8afd0cc63afa832c55107da29e27d5c70b15fa3f440858b6b228e1e5c30c8613102a3afc64c8b6494c729bc1f68a6291e323c429b88f4979313b48c38cb71f562f2464384b9085a310282dca2b0e16291a3bbc3a5075a1dda81ec019061933ce67988c08eef1bf43bb861319ce2daa811c2f70aa5213e276884e8eef1bf481187771e1e10da811c6fd19ce3fce30f8b6a9fdf1bdc37880ad06bd213e427855e9fdb162487d4fd186c234ba681c74d0a51213e2768d030e9a213a7d5d36d09da461c65b8b9f080a2f240a9860f2482213a0c1c1830ac93e9636389f89eff1b3450c4f2b822e04940154f258d7e4a3a787c46d25f53c361b492b095bf1bac56f4eff8ace4b8a778c64925a530662428c189b931a7c6e4463d825e18f21dcc65b0771087e1d4821e98bf428c62f403d8ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c1a8427b84f64352733c6c107561d824bac975238d275e0b589d68ee7119c07087a10ee60272730c5710ca643ec23380e117b61e843b9c01d0ee53976229803c9caf09ec70a4e41809e2f6a71ec65b01360a9a71dcd4d03f60b6c13dc27b103138de22991129bcf00948e641ad8d7a379c35481ac9bcf11c42db875f04ca4b9c1cb90470722105c20191a0872f4b9c0c08ca308e219241cb8af30c8630ec047903e987f09748b382b690bf029474a804d01650e361c6839725cd0e363268471044e190c2de8c3e8207328c42f86b3020506b63258ae726ba16dc6f2838d03592b9e1d38f7a820715ac23882270206158a1c6c227082e09941c68a44959b2b545668ae69bcb15ac3d24ddf8ca6405a6e8c073270e00ac7f58c2b8802301a293c39721590b9629386d70879067e32a809b054e344c17182e50af206ac58f819f08d612ec2348c2b1bc6003c1c74c2b804a096493b42bf81d20afa569cc2b1a3523e656988f91d023a226e1c6531215144628883329b1b04b41a486b72639356e09683490d6e14325d0c2311741354e32d847a9a93193c3204d358d6e434a699c5670ec1332e2b48cca8a231adc2884d27825a2fca68ac59f22d1344e1d6809b0cb60aa2684c11f24b5331611b8d5e994318a464bc623183f1b3c3724c1b8caa0d4260ac52f2085302611f8d7698070e8c3c0498f8b5e263a5f9c5770a252e9607290790a252d2e35e86eb231e3c225a4c04500cd2c863168f8c963f01d46c64b178b56159c2b784f696231bd42d5427b8f1e09ea056c50d0dde02b2139c2731be92bde2ac84bb24752aa60618cd507892a8e4bc8aa185b62b0a54dc0ed0e5d2a661d28398952f120c23d45eb901617aa54ac62d183129fe30e8a7d8c360e4a4bbc2db05c225da531c6c51f4929668d99286949f3cac287435985f60ddc1ac4a4b89be29f2522c6e90d7228ee27a84f30055277651d8a0906ea277251dc36d06d22ac21f3c3e724dd28866f28c1b1bce122c75c4a1f87520cba50ec4c30b3d27ee258868509a91cbe0da872e85db03a417649ef838216aa4c7c8150f86207c2e78449046a17aa4acc2b7097a31b24a7cb570d7124b60f082b5049d24961d2825d178d245625e92b4820b060427a81048273113c5f985ff005204e405f8228915b01dc456491380da2562488c5170341243e2d781fd0b9d15f62be8adc92171afc60148f9867a39d247ad241203514e629d8539129d23ce0fd892c91e3192434548eb95e214b45a348bb88ea22ea470c4b1181122ee2b3858b0ac522a61fd8dde911b4534123487384ba4af23e5c2db03f61f2a3d0c4a52122127a282c4df02d63282253c5af262505a61b78fc2800b0eb4002887302d2129c48a800510e6141425387a107520e944468a4513321bf445488bb020e249245dd295169522a660f8b4a911b1c2c0b444a782d21c2c2828005075a1bc437b86fd074a0ea448988bb02d21e842538b491476242c58b836f253a1e443ce8f0d18a627ea253c6f10dee1bf445d8a47094e241448884db05ee314c47086cb1e1a1e7c41d85af121e186444644a782d6129c58f8c5313de273c8a244a79fa2307a0b4c7a1122621cc0028505075a0ea41d286fd0dee1bc437d816914422a5447a8aa9154605ac45d8a7f021623ac550861d094e3f4494e44a78216136c3c8879920a21da43f58c4f1906140c229807b07d6129c53141698a0a0eb43d0891310e60ea41d286fd0dee1bc40b48a9d11e62a6450f88bb14fa042c4548a9711d716bc0fe8cc4915305a42828873153a18644544169931e05a437886f70dfa0e941d489131176001459141698f4221cc00283ad07520e9413888eb22061bf408590590fda1dac8358169202523ae38387a1000a0eb41d2853711d634bc1b088f1183e286c30f8a2691e323c430f88f891d721cc562416998a63f444758169192e356c82c48bb98a61b448c388bb25ea287251bc16b17912876225924091771b4427288ba93af2f244e7cd491e19270e0e390ac9227244c4c7c00521e1249665b8b209227001446fc61316d522ee5cf93250a5122a63838a9a911b1c24489487b89ca21ea425c84b228d21ee285885b264521ce00290f290b70f64920482189ca32dc79583d90a151e8600283a91a1d1dde07283cc8a9b005c98543719e363e441188f4a82d3041c475898b021632dc50e4005875a0ea40b48371000a1c142a64763897a11e22a6c1071c62431c59a83878216249a002c00502d215341d982f906e214141d683a90ec627341b183170f22443c68483868ec71c140b4454d874a0dc4446400582d200141b8870514310dc60028505075a0ea41d2837113ae34bc1b08a0111d226240b5854d228e40543cc454d820e38c43bb437182d214141d683a906e20ecc2a688df137a05ac1c387a90f423c344e386131bf515361d98d2f06c21d8c30986190a9a1e7c786891f16aa2dcc0b588208a9b0ecc3c9854d138644ba3b1c7630f2b1c24492476387660be469783610a9a1e7c7868b3d02d6451482e87a903fa1e5418b929d020e38c4594860f1659153617c87930f4e0c5c1c3810702d638c4454437182d20ea41d2898f06e2186452c4371949607f48978797103e0dc4527861314b10dc63658dc284d716bc2f5400587520eb42828169139e1bf45d280050c2616ac2bd86fb074a) (ReplayFast.packedGroup 6 0x20ec5428a8f20da14bc8de483b8d8e224c41d8a2390861b844cfc52f152520ee87c899f075216c4408883b1c2a0bcc0fb8a230665292e8f4803c94470ea42d890f9133e20ec179815d0659267e5458a4a9317212c879836d20ba049c363856f0a260fac36e8ec3101e205482888470dc247940938a2d069e15bc28684d722d215ec829898b1f7215224c5d0531c0a29e247bc2010e35212e36e8987109604d44cf899b11ee2a044c5810b0f321fac8cb499f8dba431c17a85529317266c47b92e11501212e36e898710952506869816309d607440a648dd874a478a425d0f30d8e1b7446e8bdd1096250429a86e110861e4c4c5810717d639ec82e498b8dba47ba425c7010ade1b1c4c5884b020e434c28984d707d6267a425c98b0ade1afc36391dd21fe350c546899b155e14d43d1884b1445350e2d885cb1a861a6287fc6c7103220543cd884721fd47763638791108243fe71986e10a6a265a46ec13521e61c042b786c70dba480446e90d30a26135c1f5899f17d70bd486348dd820e237447b8aaf128a477487f8799080e1da40cc808314e1237608385b124062fac40b8819080e1da43cd8e3311ba24a44c9808303314806380856f0d8e4804869851309ae0fac4c5899fa0ba16c484f498b8ade1afc17a898b0f46267a900c7010d8e1b74083920120ba480e2d88ec307d62faa900c8190f3647be71990c697d7041c2b7850b09ae43fc4cf82f517d638ca87fc56f0a1613a48b4861517b1134635a84d0950743fc54151e98c2a4bba88fcb23223e4b846874e7b8b62204441d8ec309ae39ea8f1c30904b240e44c68bb8a3bb38cc4cd51db8806486a8e6c55d038e43d28e3c7e509b220ec2d98a65234e29ca836c6e10a5e41b285dc4e7246a42ea8d0c6dd218e41748df894a9283265c4a091bf151914f6104840d0a79262e17a898aa33f07f48984691862a1a443704e3da4360cb2689cd13057e38f284cc2a721320aa28a3c4052435444e4ce90ff8b66370287cc6e90ace306a49fc2391f1124f60fd893f12ea24f2832c1fd03f624a24c5c2f9131540ae36090fe995f32bc2099113205514f61d48ea50a7a0d2c35a821e9eff10e41f1850a94f71adc53d4f0f8b6a4192573c6eb15cd37963748de4833f0eb40cf49fb81ba27ea362c6c51efd021606980849e13466c8a34527838a149a61fc3a5187d356e2bb8d5a85db0b141764ded8ad63c3a652d0f90032218437886ef0dd61ba40218045241d228e45186408aff15fc10a47218d961c825f8c6eb1e1122fe1b988be979b1b045e648e1856623825e1c07319492b6616b8bf092af37b48d049518c9e4d6a4a6c2fb259914e629c89508a7b1eac5e14129a33e2b6208cc119025114e64a685390a7a255a8dec84310822b2e2d884d925662b2a81ec6551a153406806847b0196340481e51bb87ba014c21151658c1a0e4a6c6c6b907ba141c94b4349a33636341fe834895530314554432983ee0ca48b285d294f70bfc7ba86372435292e5258a7aa32f2a342808a80a31f049c7185147825a363498e820d228d0bc614982f0a3170dd41b689de944f0e8c5135189a0b2140459c518582fe45f42b186b724c945f60bf85649c370e3c2b1410586160412519c4db1c350ff620783fd243527b64f68a79076628ca8bcd22b129504d60ea90f282530eac09a83350252486a8bbc37506da278a779c16b1de545ae00e809ca2cf1c144f14ee985f23ba28adc58922d1455e0a09064a0e741cc150514d824e003a8a5c0e10549451e1028fea9217196c4854b4b8b6a1b542728e8d0eca10145a551459e5632da8a1ca3b02fa303289ec3ad08c944066959100a25f024c252511784460d5a861c4f12185445617d81272549444e2dc85bb1ee94446066843ca2070324403510184520b0c15050ff875647a287bc70522c23d5a870cfeb1e56434a86ec4c30b55317e62f807ca1ab1af437385b72421434669592190c81433e3368ef6a197050c1aa50c38db24a2a848d1a9071d41ce2ab82a4a0d71b642728fd0a0cb16e447a43a78dd60e9a82ec7051565300e3758c02a0b7159c37f504d80520074109503da17612ec8065015829e0d52809c1f30c85403627385690307060c07a8564a00f1acc2af4fef817a46f276dc21f1db53f4635f86b90dde14327e1c6bf0dd2139c35c4c5f945e317a1dac3b506ad3efe36e91a2877b0eec1de80ce8edf0d5c1ad83bb0edd3ee622c8a6c9eeb04bc7ba4fab8b3a071c2b24f1b85423c6c1524fa5a63e14327bdce8d083e1d9205bc1d9016d3dd608d802a908b0ea417d92a706ee21141964f73874a4ab2794c4ef1e5139ce5788bdd8e0a29a2516c12719bd286e2b88e728ce719cc33a80ce93b328b44ec8a2d17ba286a516ca2d0766279a79ac2f90713092c1c44f1b809a0852776cd1704d93ba612586349dc30bd4676438988b2137c0b583890a9d3b4e02a8fea9bdf39843c048239da6153a40dc8231bdd18c6407881b0c61386e0b58ff09b63049c4554d1d817e4032244c4891a3a121c2428e1a9a3b3ee42458e1c95a72b4c6d8848509163472244ce1f1f7e12247dd4edb84023faa71ec3ad1c793b3e15082a701c60bba75cc0e301453ad62d787cb81061f2a744ce35121d3a060fd8d4d05b620643bc8fe49ceb209440e4c038d82300a1d3c573074e401c3b091969ce7)) (q (ReplayFast.packedGroup 6 0x169e27785a69f73291c55583b3140d3e862e18e588197030406581da9edb4d64150488391063db45934f95a0ba2dea427c36716f516262c4884e9efb48f429d8ae49a6b049c69a4f6d87da0fc4580488387de0fc457a424b90ce092c4414f5f8c9a405a79fc70915dd3cb61b3923c8f4b1b9c3d24f298dd2416a69acd35065d347e68f8da49cb3192472c863e87bf495c72c83de9e4b099c6bd4f2188de1d7a781c66116e53bee3b38335055201148044ba58eca0f647bd4a858dde1ba437686e700fa4c9c5d24a8388de0d72297c52f150a3a4c1218a829aeb3aac7d9833f1e9131566ba8c549b1f33bc6ba82370472366c2208d9699df33bc6c78445088e3e726c7cd8f0882362a677ccef1b213bd61618ef49a3f3f542218fce9a37347c2208d7f1b1609d468d4ed398761a2a763cf011e5200aa731ccf11e4220b26c1cef70cf9347e6c78d1f04ea360a189c1d30626398a758c6e70b7a3c9256fd02115bd3ab621982d5019d3a2e01384208a230f0c2884e7b9cf6106c2a68c25025a356c769850c9cf715dc2bc841a9cf345fc03e90a32116155a715c1890d15387652a847d105937be97881892579369e059925706b935d66d38d75088a3d626d3c447088235c26ccc01d0871364e93392bd0c4935f68608d689af700343204d7394aa17dc4164d698c82190c03c82a2981330247d08d6704723c4a604cf3f18123c0a6a1c053084133be9978fa892e725cc5784c559aee3d6c2218f6497d7110c7a44b218bbe2faa333cefd1bfa09dc797452f8cce08dc11c852e8ccf199c7b68b211f29199e11d8666982b491c60a82370476364260acd7704863cfa603cc07182a4aec7564c15867a0ce47584c079c563d5215ac2b5057a0aec7be4beb98aa10825d2c4a919c12b2e1419192951f05448148bec951b090c120823b1df5199e3338d930c5a35ea545c031005e0002542cf2d1cf23cea541cd691ae52a066bf8daf0c5a369a539c05300aa0cd2536c07300f21282530c3f123863a9a525c775048d289e6499213116928962b78d0722d227bc46d49b588ce43ea4d4c4e721760f6c2b2498b860637b490949839d1616fc917494782f200aa1b3c36722cd1c6e1d4871b0f5608247b1832d0246476a3b9c07700e602ec06282ef05491c7e349850286cf1f64382836689a301dc03982a68947194c3b943678946134438f8367026a43cc4a3838b0ae21b043298fed21f639841e081d90dfe1634233916b2491251e38f90f306ce300c1c5471b8412196c199871b0d6a260a38dc2090f560ccc38d86b51c210dae82c906f020e0fac1b544a389a21c7c1b390f3071600143608c031fda1e041e084a286cf0d9c1c54899988a212e6778764904b139460343678e3e134436e865310960d9c35e8429026a186c4128fed21f6119c6f7897f06fe449c4e848258dba26a441286c70dc2210c3c9911e86cf212c38f865309a222641b387738ae23fb43b990fa9133212c0ea836690971c7c32984d10dba001442586bd130e43cc7f690fb0f02119c30d837f0ece2742425c4d1000a1c7c32986dd133e43cc87d81d103b216345f0868b115a0a840fb905d218e261c99d471f87161c1426890f3109607544c5918f0d8e1b7444c90fd20a629e426d91770c3629a429d83ed0e3d212e1c5870509a243cc09a898b128e1b1c36e89b5109643f44c389a320a62894890484b89a243cc4a3813513161b743b28e9522fe414c87b8a79130e116442549b58dba261c8d049478e0a251a4cfc65500ee26d24a3c6dd0726134487986dd128e267c51382091316196492a861b0c1a47ac55c822b21fa29e48298bdd043a116429d8f5e944f1b741c984d121e6251c4cf86c70dba48cc4c5897f21fa268c7ab9053144b0bd497084db0f221a643069280933f1b744cf839303aa43e444cc6dd21fa2acc7ab8a7920a60a041f984db08b2203c40b8a2520a21f5c44c904e944714ec4ba499f93464cf4559498b8f0e181a4a3d0f309a21b743b2839322d2456c32a93070ade1afc0028d0b12871e8c4a0c3c100f9212e1bf8e1c907715a49b643678dba1c0c8998d0f12860d9c8df48258e060d9a268c70509a118ce83d8dde8c5f0a2425045ad8dfa1bec9574511a4d2144420c91ec8a5f36646cf862d1af914063b38731055110462b789410a26114441d43ff84121eac1d48f63065a0ffc208921a89a30e2c8bb898b21e614bc425861b14c204d436386e109a22a4c42188250fca194436386dd21fa1364821850107d6041c3068bdd0b5a267c6018ddf007a4574229868b0cbe18bc31985b3128d267e42187e5234e211c40f91c714e61a546e045ad8ca2178400785ad18ea28aa268c60d15260824423881f10861f943638a83182a14041f5810709a20d2a4c5c84b0a5e43cc2b781270c3649a4306843890971b744c3852f026a1b1c36e898b21e614bc36e861b06fe20ec0838a930c36212c36386e11086211c3068793103e38cc889498b8c3629843708843108e1e4c40f90fd0c1a23f49709112927b267c449484b8a6a2f7241dc56f174a2502297d1770a5e4172380c571093e43ec25d87ce8a5f262c42586c70b621c0441d8a85151e41b426c852f1086210463a8a27159520ee879884b131620ec3638893144616c440885cb1c2a198c76383eb17ba292c536852f127920ee38086c70752) (q (ReplayFast.packedGroup 6 0xd9c08d8027003200942db80b318a241043088b0105022da208dc12f02363a9427592d0825f04bc193933303e60f0491e91650a0b249c587897b07d2020c6fb41f38a0a0c9c097812306ce16fc0f9836722ee0f720f9c6e70d8202cc32586111bde39f46c68da724ae17d442981f28a0b049c19344f7a2ee2302193c12f06620f04193916509ee48f41c983e90c2a106c4418f1e87d30fa45bd44f786c20d9c1eec39324ce092430a8e7314c64d3437088430f4e3fa475b905c871325d453c4327825e28b41939165030e135c1c987711492476c890909b20a62c3c759816b103625ea193c3670ee20e4a0c3d0d321e104be36086db030e1ba41ee812f071246ec19383c1109e0d9c4bb923d21fa0fcc78f83e983f625ea193c3dd0db6061c0978389072614148bb83c126660fa419390f71c310c9e360832716e90e2636d818707ba04bc36083c109ee0d9c91e838923d6048c4f044f78db6061c1ee86e90d8237bc2db80b3024636344f08a050c3609845b492c911762d02097c6e90d8204bc7e182a320190f760c38a2d07ba13dc282c90d124e2dec587897b1d6a2e1227bc187145a0f741e083e917ca13da1f4cab515ca0fa41f989ec89ef4b243829121127a352a1f4cab516c228e468c8ae487bb43c40c38a2d07821ba436d86c105020d9c91e83890c3626ca1c4c2e90cee239c6828f9a85030ccc37e86fb0dd21b6c36085b70d720a048f58e590ab216aa140c5b72232162c2ac867c830f0e240c386db0d820f741c9812305021b9c15184f687bb049c0c34389830e1b6c360812707ba0d9c28291db0ca247ac46c9255045623b430d838887bb1b9c5064187a1e20ccc0c383dd07260fa431c828186ce213c87e8b370502242231cc6fd0df61b6c36086390b8607640e885ab0eaa4b5c32146398de21bec35c92590c890fa60c383dd07260ccc1e086fd0df6434c35989ef03b245ac1b38b7b23b648f446c81fb24423c1a1eec18706661bc437d86db0d82285430d863907ba28348f583e906ce08ac8ed891d11b118e6199861b07821bc436d86c121a61acc31e8be5139e06246c990ef06ce476c91e88d9119a0b6c7b7418786661bc436d86c10726061c514863909ef1ae427b8de710c6396231cc1870b8a18e484e905494530ccc86986b31451061e0c3926120a928a637e89ef03b228a43aa82c120a928a63f781d91de2033a50ac3330de21b6c360911f141a1412508c25b1145283632585b707b9281664981f5148927de51d8bcc93cb07bc64980c5045127866498a44939f273c35c49d78d82308a4eacc392039273e0fa8fea92ef25545828b0914ee38ec518476d8eda24b2473c977158225dc473496f822a048c01546318c6238520e5d02703950bc602682f091f7136c47d49618106116489649498d9608746d18d4c91f70fcc84f479f88b21e7a473c2df12910d76124845306b920064008ff09053305418f8c088f5318446b9479f9d4639d48e746cd86ce2812140c6cd13aa239c4f589ff02d62b4414046cd8b621b344b088fb05f21e7c4148ab70f5228da47dc3f30b62293410e8da31f4d1e7e17c85b318ea20a43cf87fd1e1a2a7451988fa92c328c44818b0514ee275c57c450586ce1b3459b890912de16cc4b089f713aa239c50a89eb0a0a27fa4b0ca5705f225824b7d1c71701258610e85b317ea19845c649398456438c99846cd8d9a27dc3648a0c8d9b1b2c3668b42925f00745ec4921a6ba4024059490d95622434543490986ce284455e8909124124364868948923b0e24476490d93c22adc5488a2905f21b2c2d78b4d1a99242649c8a5291db2434481890911da24744738921162a11643648ee88713236416d8b19125e258417c8939203e273c1c4496193ca27ac4fb89ff14220fb42968ef292732d644eb8b7c925f29344ea8a411462294c10e845901063cec75c8e0291b324bc4b7893911b2275c4b04b19963227cc59589d71469447e65c86269afb1fd46be4ee98b663ba285fc68b22ba0efc25480551ad13de69078f79235d3cd63848b7887bb0f742f04a5794521c2452b4f258cae1ad490d84170bc1360e16990be96eb34cc8784b4183b244ca566c6a70d52447c85f488391062b32580cf25019a360a0c1c6a90d561a9c19686fb0dfa17840c18e7d24ad0e261c48a4c946f293448e8b53146e2832524cb0116ea292448c8a09169e25ac79a8b40871324745a18b53160a0e244b7500d9a02218c80651e384b63db28eec3f30e81476e4a488fb13c229dc5488a29153a3cd455e51c78e122ada282c6610a0946fe2d7866281f300ac07c80f30a51415e2028f7487bb0f7482b51bda49a02728d3c70523c9468636e870520a6426c8cbc45914f1153e26f854ea3272aa409e516b8eaa19028adc07901761e82865d14f0b3e30ec86550bfa17e49e42b05113a226227a8a3c02b08ee2bca899c1d1019d447e16982cb0c81444e359928ca2170fcc9a9454f82d6153a7bcc04f1ef143fe3b290fca177342c878506da07240a45dc505b819209a48144da78b6e07d46d34fd394560be44f1466387e63f4c3315043900e0f1e1cc83c720530e640e29038a04333c45ff863e845f03341174fa180523e8280bc70914d12fbe5f7843aa01310648a34fed882e476a7bccfed241d38867bc8f1f04ee38827f6c0a1017a25727e7c0cd2215) (ReplayFast.packedGroup 6 0x23661f588a291771b74855870521fa33dc1f981fd202122ae38289a303fa21b636e8a2b07260bdc6168ced07de21b455c48a399fa2894878411ba2ee1c1453c870513c61b7408d81fd05ea214c6768797102a174c1f78bdd11270e4c30a8ab882371b7447e89e30d8e0d9c37389a311220e4c8788649112629a430a8ab90b5e228c08d8fd3075243e46858a9f11f62a22451cabb02ba003a449c3670c921b9c21f83ef11260ea46858a231511224e44880b30dba458408d894b001e45340fd9333083637e2436c61517b9156636e870522ce431c55c8559129506b69ae81ac90c716bc4a445a78d76169a42fc01b11ed214e1b2919e909f0d8c8cf439780320e5a36dc027218517062e086da908f170c790484189d230aa3fdc6e90dce40ec0b947d1809637420d6c6e7035902b635f80ac872f030c8a1438d8b6a455a081c397071a040a2b1c0e3178515660ff8ee08a9f2f04663823f18f1128e15b895908f1124671a8fc088330fcc1f78ad687bf0fcc2e9437399fa28921b5c07500f2158a0c3c56719cd02ce0c380b286870d0c88040b3826a2104059426586ea0dcc43641f580960f7a059c6dd07261b7487880b30ab2186c1b58265234d02ce36e90f10946156405981f508322bb437088430ff61b7424891a10e0a414c7ab8a930a9e28aa248c4051a02337a0fac559083207d489f44198ca217843598d0683eb02cc2ac856f0d7a1e8c2518aed0dc2210c3e883eb03ea468487b849083eb0c840598559080a424420c86510dd6342c2b7836b1aae211c64981f50055211e0c089a883eb0c0c2b784e713523bfc8be839103ea08840ec8ed68947156430d836b0dba0994878429f89ca293a132c56f10f502ce36e83930dba43c42ac82650166101420c935d21c2096c14f88470346337a132c5590642099436e864b0945211e2db864b0c8a433c95e42658ab202cc202841921e64d74870826509ee4af22acc55910830c847df481b8e0a24f214fd2bd0d0e0a7a2acc6dd0726156436e861b1f6d156619085588f4f33dc4d145598dba431c87e85591ead1dc606690708e7f10642028a26825715dc00c812b241d1b6e1828d388d1f2e0c2648b068cfb139436c8147238118f60a38f0e8c7308846bd45f5843a2cb22acc10b0d1e3cc4370445d857a117228cc6fd05510dae0c3836a8a0b1a2c27bc1d103b21d52251c6e7075e42ea1e1c1410db50dae1c583670166186c32585b7204105360b181bd02990d2e0729078868734ac1108ece864304d40c1c1830f560e2c1a186b50c360d2c80485050642100c792432186860bec0c187ab0d6a0d2c804838b0c360d9c35886bd0c1a1adc35592c50cb20ea41b5832124a63bec416868709ed0dae36e90f103060ea419a8361071643e41c5860d0dba0d0c17d91a50dc2210c3f281830f561ad41a590090cb20ea4449836b20a50d0e0c183a9065a128c0c1838b07520ccc30d83c306861416449853b17b90d0e0c183a9065a0d0c251c37706cd0f7e7b689bf017e09ba1a1c6dd068643c21e1c0b300a619643d583a9195e478c82b4343871602cc2db86e703060ea419683330c1a196435e90f91a161e0445192531a5620b40af868718110c9e1bb84c486033df44ec41838dba48cc0c1426d844634e47098a67028643220c1c183030f18341c54183830e060c1bb8aba83071b7453e81870d7a0f0c0c1826d06024d32136c377098a1bc417d91b30685060e36e8327030e0ddc455860b022a0f0c13686270306131418083df094643c21efc6dd21e22bb41f586fd0b5615ec3828a890a322a4a193c18706ee131436e83c30c4e09b4455860b022a060c6ed86fd0df61b7419390f08307061c26286f106020bec35e8e7d1d2a363492983df030647448d0870521ee45e470643e9a3ee1a2a1eec7ef12c90f0e2dd85b906ee22ac305811512de27948c9438982ce0d521a1c60b06ee051c304873f21510c9e2d5907b03b212dc25243019b62061a13fc76521e109b62f086510c4d061e0c3826d001e0bf41b385b7016637bc66483d912dd09b636e8187023632bc1b380b307d610243829167072643f45ee91771fa61b1c306853b0dc22ae44218847108208743f2881f0f3a0d0c27f86931b822d820c3d35d06cd046e08d81870e0a0d9c82e912122ce43dc1c990f114f2252c32481fb231e2a241f98de9101e205c40c880b0fae1e3c239827f08a609243218eaf0cbe17a455c41878e0a046c1e0836722ce43dc1c9885f0c1a186c6f78ab914d208746ff81871efa381a0c3c1270786371a097caf50106256a08dc12f02361adc4938b0f12f6020c0c38b7b07d209b459a83f3078248f46fb8e951e3d09b60938ac521a643b20c3c12f02360bfc35a8927161e25ec0418a19078248f45628709171a194430685e104562e1474a821d1bfd04be097818714c645dc82e90fd0e0a24f41c4418782361adc0938186825f046c097830105fe0d9c0598e9f22ee0fac531934d0dc2210c3f28bdd21fa1c148228a9283e7494478a412f92420d9a08dc12f003202940f983c1247a1414097801903e6046c1c98027004a31442db826d0c3648f41e080a5083a2c3c4bd8b3515e20fb471041f3823604bc08a836706620d840f983dd023604bc00c80a5004a08ac8b3870521ee2ae410e893d1c0d0a060db8dd883e704bc08a83330df6)))) (q (q (ReplayFast.packedGroup 6 0x1e2c37e83a30656497430a82a31dca333c28985c9110625ec8908b0f0106488470542a38c2a232437e904d16162cfc0268bda84c30b241c94221921a0d840a182fb0d82131455d8cb50c161bc408a88bb13060f8c0154143921a46b47d1818b06c208841518c47020e049c0a1839721f22cdc130892f0aaa2c3a130c65504020ea43c582fb0d8215c450d8c030712180c36f915d06ae09841699138828717240a18392854708848d68fa30b92413488882a287131e042d586530dd2119a151cc4d0b92188415186f90fde1a2a151cbd90b55098617d927d112508868d68fa3121a17241b084c5157632d437d83a904c2188415180c90442053c1c4422184422482151c6fd0fde415486e867e84c324341b08cb5098a0ea437e86fb15761e2c8d68fa30b9225444a482a304c22b3480a42618dfa256c01482610c4225744ba866d12b125d637d901320aa47dc23c495d8dfa11ac2d590cb229e0b9c82a495b971e4052151c361121a182c65a81150546131437d92ef0c89256686585aa929324343058361196a045415184c50df625248d64951996a0454262860b05f6327c15186fb129334ac8688d69044213dc006492f965e2df48df8b088aab43f42aa8b469243486411482c320a924760f186de844b0894854490d9f46468a164c6150591224e17d889306b124261b78aaa91ef3a9c36488f691f7243c7b88ea691ef263c3f448f591ea2a346628d5c91eb08f411982411ad523b6183928888d71934060846b0f411d764088db683e307c423a47018b8623d220ccb0f07e62cd2208c41923290e5e7d1839284cb3d7428542279a2e3db2109cca3110e089c9738fef038e22b20c5c18b002e008420885c904260e5c132807900e61e2c19380a50df640721cbc8c503171b742e4818b1f7e18242ad90f1059e11fc2c390808317104436e85c906c2062c7df86c10f161c1487883931526252c3298c0303f6232487e839714c22f7430a870115720fac68c43978e0a28ac4a581fb0dba0e4c32990f10eba3ca484d91791cae18c416b83969193300c32985710f1636c469a8a2d0fea398427b90be917b43d43d048bb930616fc13648478ae2075497785ab094224bc42e42c994aa3aba0c5c6dd03163efc3c580a503ee1c1487e8a7915260fcc8e182c8831710442e483610d7e43cc2b7884705f636c45cb81271a6a28b43fa90d30a261bc4354818b13de0d5c1e280cd1a29211e87984110b92075410880a4828707640a1462f8dce3002237c84708de18ba455c6e913ed21b603b8073054904ae1a58162812b025409546dfa43234a43454411a1e617242088fbf08fe49c43048aa90b0d10467df83a9064e07dc1b08c47024e041c879838b21f21b7c4368c4b082121b61c586df21e63efc87c83a9064e07dc1b08c47024e041c422841107cf1b9c1f38eae8dbf3efc1d4832704020d8462386df018a2aa411490148dbf43cc7df838b0b9207641d4832706c2311c0a190f903ee049c08384118dbe21b436e87e9102a385484d4143a1f219541d483270402311c08a81230f1610441518ddb21a222ac1aa814322d6033c1418ef0915707440b34893a1060d6a436d18906ea2a223ebc3f107de29aa3e4c13502f91cd6884895c8ce715646e946038d4a3baa2acc02920c105f68bb817c88230e8c30142858386058a0bec6dd07261b740be86c106ce1b9c208870522ce43c450d8781050a252c0fd8ab9051a16bc10e880f0e6a091440582d70bd20e5e32f9054851b2ae46a6894a850b16f4335864d072d05f61c586dd21e2156420883670dba1724142817d080e18920bec41106ce1564142817d0dba414c87e90c70e0a459c26d8f9715710a1632686e70cd6499c345816d050a1e020bece510ae2193423887d7208e12940278093052e0a343458c6315e605f43aa455988220d9c32685590cd616f41cbc68b1bb61fba001c5bd0c9a15ac43687c908e237b4001822704b600ac1cb912f0ce521b62b58e2f02051f5e32d856b08e23794350869f0abe303444381c7225e1d52203c40706e51f2604c840b1179040e23882b7187e1acc081475d8ae21934238903f0d8f03843d044118b9210422b1c25d256e19d41e344118dba43c489f86dd07260d9c37386dd0ac602940fb864908220ea487c8d0b0e0a459c82990fd22ee47141f9853b0ba629a440788190c2a202c3bc87c9157110461b386490dce158c0528ee5209a43dc3638d0b064a0cac71884108d8f459c36391770e0a1b7487e8c7107e625d429d8a690c2a224c871875c8f9308743e485e88ebb08747004603a4b64d5417e906c8ac744fc382897f014a07dc4d1821106ce1b748b3839310da0bd43ae8ced1571071646481c502da34ca0e2c1c512a21ad400e84a2814b02cc052905c83eb00141d7411b83ea4262052c0a502360dd453c411ba1e6029408d85631b623efa2b1c705014a0d8408d86dd1f7e131423f90fd15260ea41f982c92542252a23fc6090c060b3c2ad447587e6140a052c0a5227d071623f89511952316c4648563003207140c2932b12b2162c23a900688e7020c74e40a588e6046c3828377064e182c1d480a521ee252c0fd8df488e722ac36e88bb0d7e42ac382839321e23d5c2b787a3129643dc47690191f82474c083881704921f5c8698cdf08e61acc82984530efa116484d48ed8dba) (ReplayFast.packedGroup 6 0x2de2d586f9016e02bc21f85b8816f04bc21f80d50b5615cc377916921f6155c3bb8209041a13bc0cc8b210d0e10942eb860d08fa320405b831f1b1e20a205bc43f0ace3ffc260868719de31540cc86fd09ee02dc5e783cf247a08e468f8ad31a36255206ac12f0b5615cc37790fb0dba02942c185ab01aa16622e8c4f7262d03562d5857321f60294097842501aa45a42ad881a8b3315cc0be8bdd0c3641722cbc2fd078d161e17e859881ab1a1c2d5857321f6029436e812f0dde03542c1c43f033208a42eb847d190213dc1b34229887e263206acbdd0c3616ac2b990fb014a109411480d50b0d08a62d5857321f6029409786fd01ca011c0b0815b0b0641a40e88d510eaa0d9a06ac5ab0ae643ec05284250aae159c34085a101aa165c2e882391c2e08a47d645d1a1f616ac2b980a50aae1684340856701aa165c7b48e07045312bc11440d59b2234846de8d7701aa0abc02d806b095e13543ed8913101a35640db81c31a8d161e7b28fa9047236e2212c5f905a24202114c4d50fbe083e38a8eca825f43ec2d586f90dfa15cc097886f014a06648538029003a17dc2608687041e25fc23341998046429a097c86f09de22940fb886f0b5615cc8b490fb025e172444190c70332225c4818af5228213dc5844199a18e45a487d886f025e172444188a503ee16ac2b982290332109423a8693104e1742212cad5084a20643cd831d0636050c17a89f2884b07b42538b2f0cd62caa0ccc7e90fda20543cd8424825f431c8b488a503ee21bc2d585670ae643ec48c812f033243f4085890307da24020ccc12f07d622940fb886f0b56159c2b9916921f621cc4838af50b0e0c743cc8769033201ec8538fff11de0c4a439c86f15e243ec09783ed161d04be2d5856716be45a4452886f0b5615cc87d812f0453448c87e412f83ee159c2b986fd0df225643f6927b120e2b5457a8587252a0c7451a87990ed2064c0cc816500f604bc0f387770d0e177c306822910e633bc9188c5504722b4a4acc1f70f36468c18e4919910624645a78b2709b6042c28187ed0f360c7418d814305ea2822452c86f114a25644c6c5f70c49256643784ef88fa429c69786d109de4d2a452c60d10de2ffc2d586f910de16e62f085b9214d21be05781d10b5615cc87d898d0ace1bf437c916903b20294260886f09a22f8406782cd08cd21be7ff84c103b210fc5f28c730c3e113c8d1886f016e033c1668b0f0912057418991a315a612242cb815706fe2564510833722aa1c9407690ad21261cec874486f802e007c42b889710de2294098810b0625263634385ab0ae61bf437c90fb0c364dac108861508ce13044bfc4f7079d25ee2ae92d68eb701bc3ad496b8a8a1652495c92b261e25aa495c1fd125525de81f901d206d25d637590b9128118be375876700ce03048448a848ac73cfc53442b79e7208ec6c441298b6e384435e83a50206097463682b7150604a48ce89b9195226342b18b570c5d0d8e10e83631dde0b6c912496f8c16019a4a2c2df043a4894777467f8cfe251246dc8df09ce45a40e888da928b2abc16f894492d34c1c2d5495d8182033432882e70d1516961d2825d0b49256e30d860d19e121ce1d2865110e6097434382a48417082c101802a92b32a2c0304951a33a0e824a4c61b0ca225242f087310d152526528868a8aaf03842ab45fda1de17f477a492fa0ca266c0fc894491eb1ac43788332918323d4460492180aa013c84c490d8aee337c8578bf309d63de2478c315218d23b65f48baf1c49235e5a9821d13fd19be7d78f5104763682133c26724650e5628d902e84cf1864108839503ca0ae4831826724ba19bc4784395817e418c1ca48cf881a3c22464ce8902d122f652a91d5093d22ee0ff8c589157473c99f8e328a43148428d9026912719f48bd88a088fb17dc23e486ba69a4a0a31ccd2b0c72434233ec4ad090a20f2064c0c9017a0bba14ac29505d118862b38bb124e5182606691de8b330f1c1628854898b0064745438993de0e242d5414382863e8c69b88d684db049c65c424b8496233a112c0c31aae19f20a1c361121a0bec0a186d90c42089435786ad2632156c111843112dd08963108143121a0bec360836115b6089430685b51b0248446408cb50c22183c262805304da00aa112c143121a0bec360862115b60d84304855b108a16641d182248c43050c4868397a4e211fc1bacc5321e1050e31083970c1a050c31083970c260dd2136c5b505f6081455d826c898b131437d8ff88cff0b6c4b446218c4219fc30d83968dbf19441f4467f921a0d843108fa30726194433f83e9887611f41f4467f87520824262437586ea2dea310c1431f463e521bac3751565180e5c9812a8b0f489c8fd42298cb234ac11492ed017e41ca2aac6590b76080c2f04467a29641ca20bc4271e550f9e36c88ec8713453c45e42c99c9a4bbc21c83e30abd09862b78820844316dc6bd41f1809a21720c5c403082e484a0a1c14303163e8c46b4143921a17248d6814308fe161c9384143921a1e2c8d68fa30d82062c1b081430442311c1d48845020e04540918127098a00a40fb88ab166e0e5c1f3826121fa426c0f88b0e84c315c43c0838922ba17dc89c4221828646b448682fb1f46062c2e48361044209848348599029e384a151c61510d509861c985c904c2)) (q (ReplayFast.packedGroup 6 0x10dc9208bff1cc63d1c28a80cd09563d340d085470e9e42f463e817508c60e041378e9284f309e40298bcb07b2107432b808926fa486c7fe807f0e360cb48b786fd26c2183c30688e705d23cda13cc05307b210745e5802100ee007c063935d1e4e3cbc9be84350c1e1c6c66a855b06ce092a0d5c19100a60f6420e8bcb0af24d940c8805317960f6420e808900ce044c0ac83d9023206ac77e8f4b01120b9c0668c410c1e14e40fc89a4835735b477e823f1e6d066e044819b1935064608384f91e923d2c0d5814f1d220ab41598d6d01b609e41ec82c7024e04844d388ff05b214fc3f887bd21261cac0d08ecb261a35540c842d98a2a145c21a84bf1e990b1e13c83d90a12141c7a482b31ada036c7a581ab029e3a441568c891916168c7a684bf248210d481a8515058e3b340d090330e563b2c9868dfd1dfa01cc2909144858f014c03a819b01ea42c485a4279856635b47a48f4b0356053c74882ad09f23d1467e934f0e4a424c10782510a2a09e2107d34f0e5a1f8439587bd0a7e19f428a820e856706ac158c08916910ab60448441088e3d146b6805300cd09e60d08bb11d9906ae7a58f490356112c7a28cfd089e35b49a7872d0fc2094433e8f4725de3ffc2fb84831e9e12c441e42518b4616547a641ab988a10fc7a484f90112113c2258d6d1e8a33f46a78035269e3ffc4df87271e8e122438981aa841f29547a341cfa69e12141ea8f870e4d06ae1ea83f482f30b1c25e873c81f74dac33940e581ae457c04340df896212bc7a792931e9900ee245803a81732ec42a2855d11423d1a044c35d01be3d1405c80bb0182022405f87591e6e03946b68f4b039e3d247658c610e4a1cb4138827904ea1ee43f08efd1e5e2eac4038f4f0c5618ec60c8f4681bf02e405d80c1011202fc3ac8f3701ca35b40e78c6104e209e413a8efd1e5e015486240d1895a3d1a05cc0bb0182022405f87591e6e03946b681cf1e92120c243848b1e8e3d14975862b01723d3c25882b30d0a3b2c39287c50cc902e624180891e92121c7a3848b1e8a0f6c4bd8ecd25d618ac9838af7092a02ec06080bf0eb23cdc0728d6d039e02e479782ad04ea037c068825081bf0e041c18d831e8502267a48f4d0112168c7a540d1841e1dfa05cc483091624541ed8f4481133d3404480d11e8e0f8405c8dfd01be038c79b82b3055a3d3c79789150126373446040b99e9a3d2425781cf01f61ccc39b87150fc202e479b80e702f103ee7a68089035603447a380fb01d23cda07dc3e105660ab47a78f2f122a120c16c882e81a33d2425781cf01a21f7c3ee87150f7e31f488380fb1e6e038c07381791bf903ee7a482b105660ab47a18f4f1e5e03ec6fe835511421fe42a28547031a149c76640fb81be35b47a781cf1e9202bc7a28035090a0f5460c83f7047e18c2068c1cf1e9203442678487090a37f47a280e31e6e0acc07d408981120d760708dfc8173073c7a480d109aa27ec3408f4f0bee2f7a044cf491e9a12bc0e780d100d602247488059036e20343a187db1012133c24184871e8e3ffc2a285810a2e3d2a044c06b1e923d3425780d1018202fc05d80e5186635b479b80570806244c05c8ecd01123d0a07dc0af1e9d022607d8d6d005e3cdc0e78f4901a23b2c393872d220e1f841ae80888807073c7a480d10fb6133c1aec9fb09163d3c1aac0af1e89073e7a48f4b088e06ae0728d6c833f4304797418398c2231c13882751dfa373479741799d9635b2044c089010e09d40c68b871e5d05de8758d4c816f28ec90a802a80ff3ff40c140398dde196403f80390bbe0a2425440398dd61b9c03f8cb302261bc437486b10d5a1a9435784830cb209c405b8409080614049808935126e016c0bb82a9126628bc01c8f6700d228f452181b308b905de37586e7196624dc1438231130101fe3568e110de21ba437381130cb205dc1538e770d3a01fc0b941778cb21ba437386ef0bbe40ec24f41138af20eb435e87a5013615e41d68659039e31dc44a8e5f1c46100c08981ab033e080c105817702f20d5484b80cd1d420d74802419f833e344a089c11306bb186491941138cb2225420185791c46044c1058d1286ab1cd467d894682531ebc0944229a53a1e44828910f189e0d7462b4199a4be41ca0c0c181228d03563f5871e816f1af42f086ed0d71011e02384ef01aa011c05b8af0808f011c1b080d5025e16ac37e865f0c36187c30a8377045206645bd422985fa335427b8228833348f45c285af14321c8452d41898d962862023c04701aa04bc2d585670ae61bf437c916921f61a1c0c4832f1762185430d819920724d54114c4c1179d0666196832f029e10940cc835505a642a20ccc32d084a187c30d81991aa208041144199878248f4196832f00a2155c82684231ffe119a0c4c5ab0c2a011c06a812f0ace15cc37e90fb05fa0bec30f8189078248f40cc801d14e63ffc260843d25aa053c19a855708cf2c3c476866e833304bc17d85ab0df21a1c0c486ab0c3e0bf435b861b008e03542b986fd0dde2c441e0923d0332308c679419985fa0bfc87d8466808f04bc2d585730dfa1bbc37c90fb02b60f3c0cc804702c20cbc92d86b70d560bfc343861b13ae119e6a882298ba2119a0ccc5ab0dfa066409740b7816e08a21e7c777033108a621f84ef045106660ad81610669) (q (ReplayFast.packedGroup 6 0x1d143a5877b0f823ffc5e2848307ea004c042819d1385021631582ab0702098c1298f2e809300ec7a680371bfa067495f403b806e37f40ce803b006e37f42298f4900223d2c2d1857b000e391c428849709323d1498a84fd0b56241201dc0371bfa114c7a4801100863d2c2d184af00f2001c7238089031a214424184971e8a00fc27e84410076133c3ef90e50f7e1fcc96083f507f2150c74883d302fa12e43a682e524261dba01dcf491e9600dc6fe818d08a6004442884971e8a11040038e47007e120c89385a3095e059405480a701ba3cdc0aa828722ba3a447978efd0a2e077c14084e1104500466b680db002100de229803b006e3d346b68f4b000e01247668009031a4afc0b1404987c2034c0038e47031e2f4c04281831e8900ee04384b900f63d2c0038e471e9200240c78ecd03760554748803b1e9a3b7c5e2855d1ebe166a01dc0d7095e145c0ba40379ada034c008cf4b1e8e01e40038e471ada00c40448f49088e168c25780611d521c94395872d21261f143de87e12582133c7488483006e00447a284fd0a7e14543c392ef0c56178c2fb81bd1e9e033c15592e8806f3d1c25e86831e9d00467a58f490b4635b422384af000e391c01880610e5a1f8426784830e561ef475486811dee337c22581aa8013002479b819b1ada004408780550bbe0ab441b827104ea067a004c19b055a066c08682711ada00440878055000e391c01d80ef1d9a01d40768e91001203ac0248f4901ae00dc04480f71d96120c24387151e8e0f6c92b897b03ca3d3479784af02f20bb47a78f4303721d6a087c011010e01240d9810d9ada0ab441b403b800e391c01b80110076060c0cd8d6d1d961c9c850810d061e043c27c883704e203dc24180490f0e06cc02a87170bb2083c79b827522da3cba107c64b01124a420d9c27100f6022446091e70ccd06ae2418aef01ca106c52a84cb00aa145405985408337021c00840e587b641247ff403b8022001c72380371e923d2c7a38487007635b4043c0890e2100ee22380f680233d247a2801108823d2a008cf491e8a001c7238f4b0ff21ccc3a480d709fa2f44008803a80933d2406b80071c8e00dc7a580491e8a110427e87f900761ccc00882ea80933d2c3408f4901ae001c723803701120f640cd8f47090e12b404380e50e6e10fc22387e11ada134c024824d0b4649047a6419b87b23d2c3408f49000e391c01b818303363d342d184af01ca3aa42418d6d1ffe012422690488337060c1ec8089010a1c446b6408580f2001c72380371d9603dc2418fff12f615140428ecc830710fc0449079055905d603580071c8e022407681b71d920aac58f4085800e391c0c780ef0e4a1c9c058910702e2001c723818f011206cc0d88f4d1e8612ec75d88b3010904de04486810d0a06aa098c483090e10740278dfc81bf0f642258435095629547a38f491ada036c0038e47006216840448f4b088e018439687e1099e120c24381d517ce37f2068d34f235619f205ccf451e923d2c22080071c8e13f42d080891ada4d3c107872d0fc219f47a3807907c212e4977873d0bee18547a784b113f620f479b848305820ba49a1847a800f001c0a78e90800f3d240ad8d6d017203d476680071e8a322464582b3269e12c43928f4f21260a7428a81a08173001c7a28f4b011202e421f8445169235b205cc0071e8a0ac405c80891912322c06f8f4d038216a47a4817502b635b406882b31bfa12c48b789bf1e9e286c43a88ad12be09943e840df82623b347a580b90b42145c488875720661fdc395853f09f2066c15880b90112322c7658dfd22de037c4df4131800e3d140988f4d02b635b47a484af056504c615881c7113a2ee47a38545000e3d1405c85a102b63d244498d6c81bf286c9c340078172001c2b8850907b2112c94b40539ffa04c2003c19b1e92001c6fe813707b2014c15880b901a2120c2438f4700f212e492b8fff0896310413c8c25086a2d2c2c440d19e96111c765872d0fc21c9c88380d30172168426784b1095a3d3c7a380790306037c79b40079e960ac4044916f137e125c2418f491e8e12b40ad8d6d01b6111c06887df0fba1c5463e930d00c23bf4003915d05121184057852e826f0f647a5808901d603cc07a8e911d9a06bc1638dfd08960b6409b87570fc2034483c8d6c81a30ac47a48089137e3d2c05c85a101b6111c06842c787b2112c0798e9101ea3b340d780eb1e960b6409b90330e56056c6b68ecb088e3d22159c2b1017216840ba934f235620f2068c483092e034426740859e5e021479b42b183aa02e2156cf491ada09be2238f4a81ef3b2c069870c817302e47a2844b01ed06ae1778f3681733d2405c8f4d095e3d2c2d1814f1d22145c0d581b71d9a2ec42a2858102b620146b68715269d06ae05c8f4d1e963d240a78e91122240cc395934f0337056c6b640b982b6053c7488f491ada4d3c39290930f7202e476681a10a2a06420bac0890906122c4df8dfc81ef03dc7a28f4b056235b4222897301ee3d1404481751a5e3d245a481918b2a15146b6934f0e4a1ee44508f47097640920bacf4d1a5e3d2c07b8f4502b6053c6b68e91088a145c56e40f780a606446448c8b17960f6420e848303363b340d58279004a03ac07b80f31d2205d42da8f0123f21b3c5678f4a82eb06bc1ec8cf10872) (ReplayFast.packedGroup 6 0x2e637483910aba1bfc360838e81670e3c3508f828153194c81f856b0126194c0548ae70d8d02ae4958705125d02a6329903f0d42475c049856b0ca61b1a049c6530ad61ba41d280ab0152461437f816d01660aa41508093115a1a2a059c0a90ca615ac1d286e90dfe39ac1dc80ab01660a2481f40b382da1a8c1d2899f0ca60a9454c80931da502c61a98148815302ac1d286530ad61ba42ae846901621bfc1d286a302da49947a090391a46024c05440b1815611b4234855d00f20e94329802500320c2c4ab92652072348c5f08093055215ac3748e6b0772439a055c56b06d602ac2b586e9074a194c882855e8157040c1dc838e81530e9432982a505522cfc12c92ce814f050c50c40a38286278a02cd1f7236e343202bc02100ee005c03c82170c9e1912022c0a700b20d84022814f180e278a022c05906c2028c02b80450e71015e05480a700b202ac08a814f023e4b240748057046608ec6b38d5922ba10ac0588d2080af03a41b48f651aee3b5474b80db00ae01b40d88ba321ca10ac6748f6a816306c40368369057608ec6df8d471b7212c407880d70e3102ae7aa823b1b4902a6053836110aa2aec92d90db19aa079402880f5005602a415c8acb050602f49a082e904ce06143439236815301641b080a324b5029e1b083c12596496c02c8c291576021c051c15b182902863848a16813f285c50786611425026650c808986d22b12043c3a30572161a040cd2f029901661b08059130e020480591510586006c01080291c7a0ea43f74081a5e20d8402c89870092215404090e30112090411e808681034bc41b08059130e012442a8081010e08f40449085027202641688da50c2a364c7964089930e0d847918089247a0c844ee4099a5e20d8402c898700922154842813905a2369491e836723164d0c16f893a811347f4791817d2479021e09c8d9081034bc41b08059130e012442a82431f3245dc91e405986c2021c0408243048201647894087983e43ba040c13906c2364411e8d6700b3307c87140498782421c55d403f8a3a4bf201dc44b23a900de0278bca806315c42b980a4801317d44fa40078012001c2258f44800f3d2c004843f000e391c01f8d6d006200447a384fd039e3d22004c03f1ada00247a28beb00123d140088f47007600dc00380091c8e3d147a584fd007e058c0a0814500223d1c0248f4d09660f546b6803107ea1eec3e087b90e5a117c0408ecb0a8a3b348468dfc809300dc01f8086806f3d240088f4700123d1401f8d6d08864d3c06887250e4e16843dc8037114215f47a64009800e391c01f8d6d00620f640048515086a460c7a480cd095612fc7a78f4d1e96168c09b8ea88013022402c80091e9200447a380af1e9e12d41ec803f1ada3d2c22380991e9a168c564804920be04c204cc03f00b2021e00380868113016401f8d6d1e92036c0088f47015e3d3c25a80071c8e00c42418f4b088e018439687e1099e168c7a680878a46058a02ccf49007e35b41378adc801300fc06f80590022001c72386071c62021c6fe901d0012176c0c6818f098a2e647664087800e38c402c85711912322c027849d17962edc645885d000a119202cc5a1007e35b47a480111e8e02bc7a784b5000e391c01880590d023aa47a5405980b202bc7a78007010e0f647188d2f0866056420d8e6301663412043c03f01bd01667a483d900223d1c00384351c6234bc0988159083602cc587403f810e113c0038e471e8a00447a38f49090a3d2c27e8441007e2b1c3b384a0807f3d140088f471e923d2c22080071c8e00fc27e88d10a8a121465e93151d0a0944564404980223d1c0038e470062036c06880611e8a1cb43f084cf0906121c6ea8dfc8087130c921403b890a3d2201bcc7d12d62282009cfab0b29004600380371bfa004402180131e8a125c22680e4802701640c6801100263b3401d8f4d000e391c0778f4b17a201243a24059806e37f4008804300763d347a580071c8e022404f84971e923d1422085a309fa026429f851700b102660038e470fe2012684992c100b1004601d8f4d08a600447a4403b800e00dc6fe803b092e3d247a2804902c6148c05c819080b305547484049807600dc6fe80490132125c0098ecd07c23d147a58f490882120c03681551d2201640d7844f0e72429c79b88e11e9d01260038e47006e37f401d84971e8a3d2424d848300263b3407780891912322c4d880071c8e3d2c27e803f0882010c0268d6d1dfa4d3c393871321420fe40fe8110807712ec0038e4700263b3407780371bfa3d2c04480a71e8a00ec05180a1250a063400e8d6d17a22f4c23c87450156151461a403b814e3d1401b8dfd011209c401d801d008601348d48d6d1dfa18ac25b82ab04ae3cbc0ef824f0efe1c54024403b814e3d1425d80071c8e004c76680ef006e37f47a58089013e06345e88745016206a40548ce10a8a05c405581af0e8e00ea054c3ad191247d2053c0371bfa02246448d25092a4bac5f38085875a47d2024d34f1e9100ee74881551ad9004e01b8dfd00f2001c044803b1e9a12ec2ae81c7019e004c0c6889d215a009400c80270202496c04f809d1b9e316c24d8255074a30ec16288891e35004e7a48f4b006e37f401d8f4d0976157477c8f450882001c72384fd007e071c0448079019e012474880ed17a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c02d80d703a20dfc19b815d02ae4bb456585570eee037c82590ad15e2327474d873b18aa295421d82b509562c3c06dcad30626288402f845a81af2b2c2ab877704120c7c3a991f7073233841bb8367247a2c3c57890fd15a638a41f684471f99016e328860d0062177c01f85a9008e1a2c97680a90ae6155c2b386fd0c32016c104875323ee338406b8367202a41a206bc0db01d5016e328860d0062177c01f85a9008e1a2c97680a9159615cc2ab861b0eee18648d181d100b6035c08180df247a47fc52a80ea81bf1bf41cc839d06164caa06bc167161e0e3c244405b815200c430d8777007e15cc2b386510b52011c34581d101d22b2c37e836700b6059c38787d306060a141cf405b81520d9c30c80310bbe186c3bb803f0ade19442d480470d16183497691a323fe016443584dc80b3186c30c8e72807f00c430d860d0c3202a432886bd007e1a2c02c87a304064c5c4b2923320e6001423e40598ca200fc34580310c36016483b90a680b300c430c923303e200fc306861b0eee01646788c5e80b3194434580310c361af4735832308fa429c1a085aa807f16ac02d80310b421a0405485df0c361ddc56586870ca2183497682f100b239ac14891f7236e175c30c86bd2466167c06b83af064a0c8c195927102c600fc29286b881af39ac14891f70c1a186c32880df20ee10da02dc05b0c36183430382c880b702a43c340598dd205cc85b91b913fa28f443e897d126624dc8da848b19620edc03780d700b61c72018c61900620c8402c80db8286026202cc03103a2036c07186fd0b520c9c02c86510c360f3c190860d02ce040c0ab815d06664b5407b40e38ca218342d5861b097e038a06dc0310642183432880db01ca48f423f83270c362fba072c6eb01bd036e37e8327247a016617e8621001d00c60e881d903aa183405486510d02168406d80e50d160b5c30d91a30b5645a487d86fd0ace00c48f58b85218e016426882e322022f8425580f501ee10bc0808147028200ac0e1867902ae0624016800711ae040c91e8cff05e604146cf8fc91d523f2a082cb350bca136c34c8791070e0c5a081cfb31b2a3ed42238af082034404863925523464b5480d85e107d62f9c5c99041025642640c2837f1e8232741d884d7161e040459a8103213604144938b5f0216116472141058b660c4456287b507a1040e2f38b8b124e2d7c08584591c9104065c58927166a2d7c08584591cd903de8ea8dc90bc103d630d80f680b3194430d868b0c1a016407a80f79292055480d8dc881eb1fbc16191f70ea62f9432892550c1a03d41bf920d07d103d68d180f503860e7490b81f307d2483418040f5a346180c075c489161d039609780db8ca2186c30680db0b1a038e9208c4107ca178206dc60d0c363932067c6c9168d02c60b582288153256c416935d09ed024e49f8d94811f44fc58740118126194c2b586e901be023c1088e6b035a00441c780a8802315ac374808f0126194c06f82111cd60044054c5df181d0046058856b0dd2023c049865301be084435e81ad20ee01e42348dcf0bae183430c8011060637747f7859d220602a2008d1a306ce438c1bf8b850d9a087400840b98d7a33aa058c6530126023c374856b01be08440d69077016202e46e7838e8173024c04786530dd215ac06f82110c3606b483b8e1b24da162c21a40b38ca6177c3068b3f009a46f2058c5df007902a61de9152811f023c0d6856b011e460430680930172256c047c6e90ad6194c06f80a901ca03ac236838f1b9e2f54059808f019e0c0c8a98353077602c42f986b8819f02cc1c78bd50ca617f4715408f8126023c374856b0ca6037c04bc8f312da07e44e2408f8ad6023c59f844b0ad61ba432980df0152039404980eb08da0e3c6e78bd50166025c8a98fa30606189414c87530d15025e047856b167e02bc329868b0126025c614870e812f194c2b5808f167e1ba405480e501d6037c1c7846d1b9e024c04b80f50742254420586ab0ca615ac59f868b0e62120406783610dca468a067c653019e23e47628f191e2a3c1478e8e871ac203c406d84b10e5d033e1bf861326c1023e07b86530ad61ba405480e501d6037c1c7846d1b9e02cc049808f019e040434580e316b6006460b410190620e841858c16811f03ac329856b0dd202a407280df071e11b46e780b308d2024c04b80f50606454c1de924d011e038c2e086d7148a17bc34540cf8126194c05480e5012e03ac07b856b0dd2037c1c780cf01c645d4082912708da373c0ed926d029a0dfc30f8a54819f024c32980a901ca025c075849701ee15ac37480df071e11b46e7846901ea1a2c4188951011e033c33881db24da211a07bc56b0ca602a407280eb0dd2037c0e0838e81eb194c2b5915a81d7194c2b584a5093e02a404980e5012e1e8407180af0d150396329856b08e2444c63188390ebe190c0c0817f0d661d542af808f12ed02e632984a5249a1e8204bc17b012e02ce37b86a3207102a62b5865301ca1bdc0548471017202cc5ea809308d237c407540ef8daa1b4431240eb80ee1ba41348d171db2194c3ac868a81cb1ba46e1856b0ca602a4238809301721bfc351917304be02cc93281d708d20e6c691846d0d4645cc00d865301ca2cfc07191bd0bee1a2a072c4210c2a0f7206fc6c11f0502ce37480b30ac1) (ReplayFast.packedGroup 6 0x2b6002905f0eca38c474680ad0852101405a811726ba196410591e3005502d62b780ad000a005c2148765003e212c8bf80b908c902b605a8899017640ec05d8079016a210444c8e8d1c621d9400b800509ca1afc37380c30daa16f475880ad23f22fc453d830c818702ec00f8cf08177005c05a8005121602e63758940816b02d400f827f0a12458c8788393002e001435f8943207902d671890f0815b409c2e280f4809f0014485801f08ca321a00fc01f188a001427286bf20be34f42258765230e32f467e92d90df2013c056886d084e0a7c2aa88dd016a0aa405c89bf0da21b549268b68816b155c6eb40ad89ca34f4622905f26ae112c8c386f9002e00140f5842d084e32f467e804f1ffe045c96c801f0d7e0d9c05686d10c3a187c69780fb016a1dcc01c80b8815b468c1bf8b85091226b40d589ea809f139422592d919fa31140028057009e186c4cf80ba80af00a402b404f809e112c8c386f909ca34f482f8c45000a1dcc0568f6d04b602ee213829e815b112c65e811709ca4b6400f80170d7e0dfc368861d01f5015e32785c500ad01a603b80f880af096c07c404f973e0e4a01cc02b233a4cd200fcc45002e001427286e70dda1a9435686b10dd21bbc7e8918722fe01f4845905f007226fc00f82a880731b9c374917f01ee007e2268a2e802f007c01c8017000a4c8c88a84bf009e015c21880690dda1ba492490d9241207347bd83cb13a901a621886d909ca1afc813936b21ce2f8c14f4057a64612fc35f887b086e1bbc7b0404fa64612fc00f8039002e015c36c84e50d7e3114216842703961ab43fd924902ea3f4200fc01f0896013a00fc01f20be005c36c800509ca1afc65e850b024a1be437784d11eda054468b8f2a809f007c99184bf0072005c00284e5184a4bdc2a683d910423cac01592410df202b4027903111660aa200fc147002e1b642728c450cb620943c18415003e057c09c835a803f00142688039002e139429983d90af612fc920841f003e1ba43fd924900d20a8416590d9039a275200fc4e50d7e007c4c140b98176046a01cc017007222d431e80b9002e00e445a85bb09ca1b64660840d1a0e20ec0a991c10186105a05cc017007222d42dd84e5017100e637786ad00721ba400b805709ca41ac285917f00fa1fec0bac1a32145044683f89d08177006c113401798a609fc18282fb0d62001400b8261017603149b390a51a15005e00b8305060e08940ba4017860a0c0c02b801d002e00142728fa50df2248414f405780ae001435f81110a1247d2088c76506e9015e3278005265a044402b86b509ca18dc3278fff0c7e02bc65e40f98c821d8c322405782220c1418380050c9e015c268802b07b232f202bc1110d6a03e40c5935d00ad062e65e8111060a0c1c07c86e70e7e0852088c18b0dce22d40a38cbd089604420c5c6d901f21b9c45a81170b8616dc2e2864f0dce001427286bf01f6134479540f9800a445200fc0270032007c01286d9022a3cac0ef844b208213140c581f102be070c07c41f189e20c1c012814318d602e20c5c019003e00940c58039184d077e012801f004e3cac00c86d903ee077c0af80f90896070e36c84bf09e20c1c0138019003e009426286db269243541c68d8117e2070a05cc0b92489077e1f380270032009400f86d901f212fc961418b8d7a062c2ec8a5883b71b145a341d183a221da0ebd2f121de0a820e8c61717b1073e24891c8838704043fd8adf249102d60a980b50a5106f62728cbd10b614a20dcc5f70bfe3ab20d9c5bd0bee3ffc31f41b18d9617aa0d6c937194a18ba0bbc36502ed06ae10e8365000d06a621c843b005208ba0cfc3f3238611d20cec6290c4a19ac6c9419b83361c14549419b86ce206c87986dd0a6a066c51681270f160ddc6d890d31d0a496c0fb84d707d62f74136834f0e0a426c829912120ba29e4515816b0e81066e29a83670286206c87986dd17ba101c382909b0726431c4518a79006207548b483eb20ba02942bd8ec303ee203c8ac9051020e381466f905283331bec1d4838883230ea43fa4189831208dc11d8d3e831334ec1218e8e830b0efc9aa8aca8307060c11b9170830731ec0034181a006366a0bfc3a904120cb20bdc21d02e105e62db8d4904422f7c0cc417785ea2e9a0bac3d9005505ce2d7885303fa38e20b8c2db03f605da0a2c939000d05062ac8438826f042c06ac1fd063a212406a8798802711c40098ca2826307f494f412f8ae644f2029c0531c7904ae1b28944812b0eb404a41118b7a1c02087c57108d504360a192ca819f1b0c0674105828645da081c02110bd04061f084b92412213207bc6e91cf103d63278a1081d7114428040e38ca626d206fc1f9111a463206dc1fd0ba638d418c40d783fa0b841238b1d0ee902ce0fe82db18ce292a054c3ef03fa403c429405b83fa1d7202cc571191900fe84d8b0f08b2414a018c0a90ca21af401886190bbe00fc2b88ddf05361bfc9198039016500fe328860d0062177c01f85a9008e1a2c97680a9159615cc2ab856f0ace1bf4377861b0eee175c30c805b02ae057406b837f066e074407580df2096038c8568c9d1d361cec02c8c5514aa10ec15a84ab01b644fa075c6510d7a059c1a3834d129e40e2071c0a90c3200fc2b3856f0062186c30685df0dfa15cc32885a9008e)) (q (ReplayFast.packedGroup 6 0x88c2ad402799aa0e8c1ec8cf907b2009400d8cd507460ddc3c58b9724b6014c21040238d8201fc1f2801d05f6008c01483e1010e01f452c802707c6260c0a886d306ee0194312817f0dbd021e03f83e507c60074013802300520bec360814306ee04440a88a5913061b4c21d877115760194312817f0bba0fa203fc37700fd02062b890f080ff01fc03680c1086a04e42ad407f85f61b040a189d100fe020481685ff14ce372c0e4851f05460f140a7925a81030de485382fb0c4a10dc0bf895c80ff0de40a189d1219a0bec36086270c5216d46c085ff02fe3a0c53382e915521ffc08c807f11cd019636985fb0c4d012687181d6808b01141b68369158a050c1b08019021a012460f893880930d84022836d06d2012435586e5158901261b0801902860124115804506d20db408b8ac50c1e185c64b4049821a0ea40a1801925e20d84024885500ca01141b6802903c60cc4040833b247a24ec043814f1195021e08683a9075600640a1916f017e0304044822c810300640f1815b021a0ea401483ab06c2050c0248065022e01141b68081010e23348b780bf018208b404488e717ed02261b08d2f0c2e10d2043c10d075201141b4894a810301940a1801925e23dbc11e8f0680cb043400c811702860d8480591510036008401480db1c790066032810d00322aa41b0814307822aec92d8051022a16fc68483a305fa1bac7e786c10112185c36786b917da13b4063406586c2043400c81430782045c6848393021a00640a18fcf06c20f0492d8c2907460bf407486e50d4e045475d9029207241b46f080650aba16aa032c10d0032050c7e781170ea2019461483c106c22aec0438647010103a6086801902860f041d1812880cb0d84086801902860f040ad925a8033045c0518dfb06c20194044801902c6113c04c40658112011400c811706d20d840ad821901e60ba430482bf01d210ac1d4811f10661b9450d86a7195a068c6a48065052a222c5d9805b232e115a079c019008a062419e833b01e503f607e83a91c7a080496e40fd8752081c5df40f39ade090c79c4019829e0062040c52f00cb01141b48abe8033022400c815506c2050c0404019808a028c079836101fa00641988064803303cc07e83610032287c086406586d2268a00cc0250032274c07980ff01fa009c1b08c270fea496c19785d70de21ae403281250c1e18743688438824b045c174804506da050c91e88e7056d019607f80fd06c203cc613832f0de2009400c89d30fea175c35c8143024a030407f80fd004e01948174125879a187430883c2822f01141b4811706da2b12044c04506da022208dc3c11852021a08bc11b06c2187c8a486d1022e03dc309804506d2050c0928145013210ec726803b03523f3c87d8c550fae0ce4337415f879a030421d4145822e452435586130da2187c44080cb819610ea094c143078230a47e78ebb1a3a165a092c61f0aa2046c1b0861f0c2601141b48a650b5e45243688add022e03dc52f84d90d562204352810501320494083866314ba194c50d8fe7180615c431981991bda350a092c14306c20cc40a681911c59046e0228369020a2aca08bc1170c3e468a08bc045014604141b6836906c2266c4d089910c2634bc4ce89971b8a218c40e892910221f9432a84a713263a9c4ca85751179041630c80a7806243c2022c0a70286011430f8105142d0116022814313cd04160a1870913c503ee55d818510a9036e1d482e881331b94355877702b60cc2022c0db087e050c1b080fb020a026469786e501ee27e435586cf13ea14b40228bef1c5903ee0a180a31311036e0a180a31312029c06d8143142e18640a180a7140e03dc4fa853706c2036c50b8613141e282c69783f111ee27e2053c105014d03de67281270d521aac28686fd1c59036e0a187072321028e1b2836f0145031e36086eb05fa2aec83681e51d8d016e54f84e316be016c570861f167902a610f8fea80b7414c02d86132239016e02d8fa31401016e0638b5116aa036c4de805b103a02a206dcb55043a031c5a880db153e258c1b4817081b72d5410e833706fa0ea454f8369028902a66e280a91671031e063861916b9031e3848a9e81532a7c0638b1b06d21b4467289bd01520bd457d8ff5104a041c1f580da818f414c59e80c70c260de45aa8a01043a0da40b8896301eb0ea41be8144818f26f4829861f15c20fc40638a010c26314c5aa88fb1671031e4298797102a184c4878b54818b382456c82771e15030e14590c081771acc3be40718a7a233c0388d5719aa104c433885726ba22dc44b824b10fd01c6093840d00e208141068f3280e316b4288406f87e6338c827406d879a25ba027c04f0e0a223a035c25d025205e2027c88f009e21a4035806f05b609f4036878d0ed222c2036c0c510b1013e06188d5018a01b4038806b1172216402788a7189e200c3b58c83032e21c408383a906fa32ac716404fa21a230c0628859018622e405d806d00e201ac2b7804f115e137c41140c38186031c43890f9091d031e06180c7110a0e9418788d5018a02ec147888a818f031442c806d00d6031c3d687690329031e46a888f00da2f247d18878818b0754061d10d118502ee4308864812b1acc27584e709d2015c2518095005502e60a186e10d221a3471c40b580ee01e406280c70cf5) (q (ReplayFast.packedGroup 6 0x102c0d583a90dce0e2c0aa81110f92070c0a480110ad611c40e08e2f016e000c00941c3913621120a4c7c907d6005c42187e500b641bc8558091071606ac08883a90dce055459140138ad61b9c4c58a3b25ce328c10980130e9a419c35380cd02920d7a0e0c25b107106ae09a81aa834b15cc373864902660dcc8b489ef034a337c8698cb712d21acc50e863e825b466c09641ab838219740d590aa838306ac0be801710861e4c40881430dba173434a88f0835702440be801710862044382838b0c2a0a3209fc559027e15fa0d4c023085a0e5a0d1c3ed01fd06662b9814b0725065e29680fe827b11c444386430d1204f2081c029020504b61d5812d1a4e356c857890d1cf60ff476d4195806643c20c8c4b5067e2a6a0c5c1ff0639062637c85188123008c0484015802a2b8a0bdc01519a5040600a8100810b00540424179802a0e520a4c015029105d600a89b282e30054794416f802a1e920b6c0151dd9058e00a83a682ab00543c04153802a1d82045c0150115054600a8ffa829f0054935414b802a1e8a0a3c0151a2d051600a8340827f00548134133802a1bfa092c0150d7104462038ff30221045e4e682f714b5044620390f0815f1ea470e40ab8ad6016a048c091020a0e2a04dc41101fd02463e4905c8113029c1c9407987d60dca02cc0151381010e26480fe80830fc407f403380b2005676080330082058400a40418222335c66d8015015e113c6688035888203fa019c1170de61a2a00ac1451d82045c35e86f70d761bcc36080150c2a1a2c01984251a5602ac5ce40339d82045c37981450d161854099869f0d7607040198043113e04943aa4033827e4dfc00ac041028a045c760844b0de61a2c09986bd0dee1afc36089bb0296005401680350066310c605821121ce01e486b4015829601044dd8145022e3b0430a93470de61a2c09986bd0dee1afc360814f0e4a424c00a821121ce247404490d700f20144621407980f2026c0488fff0f0e164c3aa4089822e301411c8bfc802b052c0a28ec1022e1bcc34586150d7a1bdc35d86c1002a0224055c2a1015500560a580410a2a26ec0a28ec10896051c09986f517f630740d08c3d1dbe071c2ae8015167d053e0a28061887e01820a5c1450896052c08b8145268e10fc0a787df0e2a018476081530065052e0a281171d821854379868b026612fc34f8d2b05a219140a58f171dad053e08b81451d824d1c21f868102a2053c0a2843f1d821a0408b8cc325be32fa0a8c11702a1054e37986f5093e26ec08b86bd0dee1b0401680351886068c6054151997608e4647414f8472324496f8c948083045c76086f30d161af43608040828f04cc76081170d7a1bcc36085230d1601060a7852b0ab201020a2cec101fe05140a381170de61a2c0579350828f051407f8ec1022e1bcc3458bbd088202bc5da4145978204cc35e86bf097e051c67a83d917f22c2c0a24147a68a03fa0a2c5ff008104ce0a28151028e04cc83a41518d3605ba0a2cec1022e1bcc34586bd0d8205142ac814f898230c20a2c133022e153a099cec1022e1bcc345869b0d4205140998529029e14ac020414f8d361a840a281330a521afc37a85ab0d763b0408b8acf0c2a1b0435e86f30d1615646264145822e053c0a2934701ba2ea20a7cc2f029e26ec608414f8d761b040a991a319ad051635d86c1028a30dc8d1815719b9051636086f50b56168c35d8999028a2e540ab8bac828b1afc37a85ab0b462c8c35d86c113323b0468784af0d02111c26a87df0e2a1af435d934f245a03545c84041808205145ce823918b9051611f8ba08083045c5d48c65046a3212019c033176a01045ce412981ce36640334033806a00cc637412583b243c208bc11102520b1416186a30dee1aec360813f024a0dfc0b68ccd057e40141cc8117247904fe34d86a30f6104a63f7816d2009049636086bb06fe468c35e8211012e31a208bc69f0d361a8c37982c5022d047e5bb866116f104665b78f0316e1045e92f835706cd044635d86c1234503fe08880ff15d5044673981110c32158a088cae90222011401185e31ce629a44f3817b043a03d44a9411193562ba473981731f46279a05ac0b5074a1ebc03540ff9ce6405c3098aee81e70fac72e40e98d1e2baa06dc5711c45031e3848a88818b382406282731c1d02e60fd8b7a80cb06dc0324089859a3b4463f40878eda3b7203fc61f004501b6018838a802f1c143818aab0716050c00b80310e0a34dc54985c70dc2066c49e853503aa1b9c32486bf0ade2f7437f8373080e13dc20780a50d160a446be4017871600c43828ab300da005c544853b17ba10b455c85af00fe49c423f401780622acc0a180170ade38c43b2894b020e0fac80c8dc7134501b638281430dc21b0c55c838b00622acc36e806c80ff1b74878839303aa1c140188ab3218e1e9c45f406d80da431c0fe80b880db10b4011404f809e1c62032c04f1d91014e55182df05c2252a011c37900462bc40118bdc804f1894018862680470bec01183d9219a009c029837706b20d6c16790a880a7014c011806507b2433417d86c102860ddc0a3813f13a22a3c02a860a80a7008c029802707b2433417d8377028e46648ea8771222d019601383d9219a0bec036813920fa0ed2029c3d900a6009c1ec90cd0ee20d62029c437086a) (ReplayFast.packedGroup 6 0x33e05b908f02fa061c0c284db0b5e1bf4331800f020e033c88582f305f20cbc1bb8068830f43c42b8808e830b43c42b790fc82fb037c8784163a1e2058c1c940f381e6042408f4179833243c20b8c4d90a05059e0188f9482ab448c86340e18b622f5c0fd808f12c24482023c0471f290086083802101c214320a7c18b1c6a22ea07fc44901fd052622180fe80bf017c07f4147888a03fa0a2c4cd01fd04f622380fe825b14c407f41258a6e03fa02dc56100b5047e2b2805a822f11c402d410988ee016a079c4f300b503be27a805a81c715b402d40e18ad2016a06fc56700b5035e374805a816b05140bc407180e204b2059c0450aa502b632580b48147011406f4093808a408a040c04501ad01c630e807080fb0114455407b874649ca01fc0a3016500f60228092803300641b8402787de03fa00fc15d02ae06f2007c39321e2007c2e48027213601f402d803d011e00fc0078ba521f9003e03d800f03da205c2d8912d0fd643c493d8117031e2eea01ec027213601f402d807b001e07b4407905121e2007c2e486530ae216ac071857b010243f43948453007a0f646884081815a41ec718407d830e43c2013c07b21e2061c013407ba1e2007c07f83eb07e243fa013c00f004e43f42e990f11c62041c37386491a1602b43b284e500b6003c00f85c9101e2064828878f0f3601ec72890fb080215ec720901d08a6152434b831b218e3dd40778147033901ee87880ad17ae1b9c3248d0b1d1a15bc3b2801f0b92023c4b48f7b25ee15347d08af30746053c12490c71c4e4482013c00f21e2007c2e485d3101e4144312805b1d5e114c394857b21f63ffa007d0f1003e003c37383930c9207ec5eb800502e205540d98026801f0e4c0fb81fb17ae003c023c1fd218d003e32a90f1000a05c402d80ad21fa136c00f80ff07e2426c8e5810711ea0ccc007815505fe023c01f8de300f644aa00fd0f1023e0e4c09e90fd003e061c02d812500fa023c1f980f3008a10fc28a8fa710321de4040857b008e16ac37c868b05ae091410e81a900d102061f98fa710321de44079051238a136c02285a10d021c8c394854b21361154373864920564484084818f0102124c3f98ea90fbe091c06e84d480fb194c2b8861521f6300c4f780b70af6059c6db880f20a21ca422984a500fa03848158a1b0f4103ce87e84db0292185487d80b70af636dc407881720a21fac39480f324f5052687e819f011d04f68c781258726007c8638125026b185405b8db7234644a2092c1071c6243f40858bba824318542d780b6803f0e4c09a807721e219540fb8615016e07f48638045030e016c00f90fd09b6048440c87b7102e1fac407880b024a1a2c32f85e908fe01a2092c655000a134416b812521f6023c23a83d1020e003c19a8377012104962c7858d17c1048609088d91f4e047a090d0fd0726048421680b71f4e0fac878808f0ae204940b78005026b07ec5eb4125807a061c81d41219932047e21680b68233131c07f411789b6477207cc1bf01f23a6408b83a501f2195408c90f10062053c0b890c7074a0c9c1bb92a7030a1f4a08cc1bf01f20b8c08b90b721e20c3c1d28655006200cc0a7903d1f2a047c0fe8118823f19541d28171029e00cc01885a521ce071208cd09b224243f489d808e81f343c407c8117837e19540b340f98caa052c2d480470d15000e00181168173000c05c4071800601c201fc003007d036e00181da816f000c5c240a980061062052c003168d025600188ea8123000c91e408580062c52040c0030a8101de0018ac480db000c5b640698006286202bc11f02310086273805a802f1bac181812480271b9c0aa83a91806193406d857106ee076487d89ef0eaa06a43e781670279004632785bd04ae497c33a82d480071b74878806d20ba06ac00181430041000e0d580030022020435986b709d2139c3e48017108620443c98069014a07dc2e985cd07d61a54009864f00ae03e403b80a91fd6014418a8e851a1d004e3e48017108620440018069014a07dc00940698122020400881ab010a19540018069226d02463e48017108620440088b671d8502160d580810d5e069c008406989ce13a4359864f00d20252040c1ab004202040088017108620440488085000602940fb85d307d6341c87940858aee0d241948e3e8103004400180b7014a048404280810022000c05b80a5002e210c408931d07d63b0c0fe89c8810b004400180b7014a15dc04281aa816f005c42188110022000c0d585c903ee15649b585d307d6020402b8a4e8103005c42188110ba60fac0088d071c2a359202bccfd00ad01ce665805a802306ac008802186ce43cc00a817c80231b7487e80171086204400881f707be1c140018a788023000c09a80a480070e2c00181ab002201cc32d80210a0a43ca010c6e7052e0554879400380061f2400b88431022004e70a87d8800707f400140118716004436e80808023000c3e4801710862cfc1f58130800742ac0d587c90cb6000c42280db1189000e3e48017108620440d590ab07520c9c0fb8e15000644dc04892a7020e0ea4193820106ee044417d801710861f9432d88a900b61854922819b20b22cc2001c1ab21560ea43e4800314da0c9c2378844800742ac04881ab0f92000c216801100422532008c3fb1089000e855809107f6)))) (q (q (ReplayFast.packedGroup 6 0xb8450b406f80060084023c61f16d600f6001804700d200f41d8806f0c3a1b94355807710aa496c1d18051018618840724077800601bc03480470c2e438c30f803d16c201140038073843a01c605089e280df000c01e8069004201146978a39004a03dc3728ae50d9e065c6ce91d51f7a05247e2403d800601a469786e50d9e00f4010802507820114037403d889e00f400186e50d9e34bc977403d800601c430e861f00d2011c37286cf21c61aac3528045000e3ec401e829505d203ec1a88a1f0c0216a477180de80e3000c30e861f00d2011c37286cf21c61aac35386a51a5e046c1e08fcf0ea22e6c1d1805100e204cc061815b00f616ac8e686470a5e39fa038c00300d20f045cd83a30dca1aac310406f9b2a3ed40a391d51f5d01a61bc8002808f000c0348cad075218747c28abb0782187c03782e90dca1aac198815b008d01be1748abb156a24ec02281fb1e1601b616f8aa080d3000c69786e5195a1b3c5f7404b8dca000a023c0451b2a3c5411f8f88804b00941be8002804b026400140238006184c697843a8043000c1d182fd19aa1bac011837d1c5a418c08a832d004208247fe85dd0bae169c0128d1d015e410a012c00307460bf471686eb00461884610402180060e8c17e8e2d0046008431080030dd60e8c1be8c971a5e0bf41968c1b008d0086001837d0dca000c1d182fd1c5a0df4196802320c634741e38123018600940108ca0808f16ac82681d0804b0bf41d1832d0046046c07d40218d16000c368847c801f000c007861f0331003e0018575003e1bf437c8fa301ee00940cc8619008e1b94354800f0042107c28492f70ab203ac0a640478006007c0cc86130dc6011c01d8020808f000c309801f0dde1adc0ba40318232051453a40258ade2dac001801f0df2184c1f440218006008479e8d07003e009436780ca804b000c287815d0dc900866838ff30005004e4c489c713961e7c4d7400f8006007c00e8fa5001e185c207850f00a2012c0c4861f0c1210f2007c0031f4a1bf437c801d003e003c287805100960624153843508720b04060861305dd003e0018fa50ade237c00f91d480070e4c053800322423e5404a808f00ee003c878807900260084847808517ae061c04180308043004c1c980032242025404780771f2a011401090c70f9601bc5eb40138726004c0908f948043003c8788079061e01a2001c09500263e540078163004201b403891a3218e000c1c981fd014900863858076802743c401080730122050c0098025012a3e54023908f226a023c3cb8027236101ce010802500ee3e54863908f02d2024c3c8909b221e0e14124819c804b00948b4800e804b003c00f802509d221da012d29b001d00861c9800f0ade0254042816300420e8c8a68153199e1fd4012812700e5008686391a31f2a02a40428163012a44840478083004e008412491d2815302145eb40a5812a3e5400781a500f205f2010c00f1f2a0e4c03c81ff012a029484d80e100424562052c00f00f207fc93380b70b5e053c896810708a602ec8694095a1e2003c088801f108221dc87d406f8752003c878903d0d5e4a6a034cf95008e30b2018c2db0239004e0488023218d003e1c980770026003c86390f121fa01a401891a30fda3e543cd806f1d6602140b18bd702aa062a037d0f1006205a47ca4069a1e2059c05280ab1775004e91990fd001e431c0c290f100623e540208f95008e04d2007c013010a011487890fd0152023c03b8eb3012a426c00780d701be306a007d0f10152023c1d48655001e0d440ea912110c205ac03488e2801f116487880311f2a0fcc0b380a509b219543778573224205ac0078741124601ba04ad0f100623e540b383a9010a054c0588015019e448430a8eaf02d6025471b40a9a1e2021450d81d5224201dc43080d71d6605ac980806982c23122009c0a900ee2f5c87890fd05b615c40188c031f2a02e47598e572136399c890803101723e5408780bd016e3a040098068817b3abc229811702d6313c3fe8615102601042e940a9817a2f5c890808f010643f403b82db0e1601b40188f95017202a4239811d0f121a4c2d78167014a1f9c27f80b70c2a065a05ed20b02c6023c03b8bd721fa423c16d80a71f2a02e4733827b213502c606f81528157042c0b8408d811a02c4055408d8b6e384494e80b10f22045c88786450492096c62b816501e6047c077802a80b7047c8d4805a810b0e4c04290f10113037c0a5408581b60594046909b072603e40448f95074a1bac05e885504920654047800f8b6237ac878800f105640f40428800817b036c0b280891f2a023484d839302f202f40c2819502ce021487e808f08ea1f8c7f840bd87260e9437580bc81b70e4c07c83a5073a09241cd82f31ea602247ca808d213616c437590f1001e065481e80db010a023c22c8634811b0e4c07c8179074a09741ce81bb1ee619b49b1875517c2023449240bda07a43c2046c25d15320c2c1d2839d187e02f40469303021246720c2c15521f900961d182fd106a009482d930282cf003c0b390f0803f007c0cf8184831f387c773818f1cb5067e082819e804b009418481e703ca40a4981419f8726007e6818cbd08962e7c0cf86d1003d067e6818e3111bd066e788813d1abd06662b78b6a830f02e45eb4185801e3e520bec2dd2135) (q (ReplayFast.packedGroup 6 0x2dcc02586a70056283c99e8b7f1de2008a014c0091572009400cc709170500260048a7f003600a400c80cd089e23042ac808a801300a400c80cd017e006c0868009007e0182014c019019a02541158029011500fe02d800c803301d400d810d000e087403b803f00ba002453f8095142e2624505808113c5002600d810d000e0874033801900da02544fc8197011e002201fc05d00360414012806d009600ac4c48a0b13c600fc498865508fa1a2a03bcc151182006c0868007043a01e403b8d8700ae29fc2258559001a3e2c03d808b80da10f203dc4bf09723e4c7c685a301a101e600d8105004a01b40a04077812a01da03ac0950459015602a8b13024a2cea031c01f009500ee094803a80c330541e68018804f009c0928b32807700ec0308035027a365a030cfbd0292367202dc035027a2fe46cb4057801a04f46c3404f836a03b419f804e80ab065c591405380f2009a026cd45028e3af201cc09b165100be5448041034629c2001c8df000500b646d800280571b4c001401f8d9e000a00ec60f000500163098002800300040ae800c8003000c00e861d0c2e007c01780531caa0004734802b00aa34c402d8559042a013497784b9000a08e47258d2b1e362f1c6a9402b803a00ac01781e31c96014c01c400180a6395401780551a6200040f180568003000c00e861d005e0154698805b21ce4dac0298e5501b2114c00f8271001a1b8c6098215011600b40268e650002074c417807b0e65016e00180531caa007c00e861700d2040c11580578472392a02ac44f0039014e00e802b005e007c1498001003a2a2c06980610006007430e802f0106156430f8617200239c46948e4b003e0a0c72781e10526000430482710e4a1c9c3bd9107125a329c417862b152e39a2017c0831c8a00bc0018e55003a187c02981fd1bf5014e001801d0c3e185c8008e71003e187402b864f2452392c11a802a80a30dec001402f9c8a007411f802b889e34c200fc003003a187c17480531ca90076001802b069634c400f801d011e03340ac8e45047e08d472a8e4b0c12437c30c936e803f000c015834b1a62184c2ff8e4b005e007c8cc8609007308e472a402f800617fc725860f00560d2c69883d9161608d4722402b9cca0034737814702c234c200ece6f028e31047324013835e06840789094801b0114001801d0c3a185c009800d1e32006c04b802b1f9200e40fe8b791566015c170802e8073000c0158fc90036007430e800d1e32025c30b8013138e272c4d1866105c22724017cf8f0c9e48a4017402b8006007430b8013001a3c6400d900100563e3c0fe91f28057000c00e861d0c2e004c0068f190cee40047c782310cfe001c32792ab25ca07bc31c40138006187c00e400d8006007430f809900da000c009800d1f0a394a006c003003a187401590e3003615641088fc50b0a08540f281e9001a2f647e3400d9eee001c7558271036e145c01c86770c56193c496800d0efe0b4c8728d75027500e65a28fc91a92087404f402b8006004c03a8cd900361b4c2c2813f042a078c6e540138006007400d861d00563c6404b802b003a004c017c007089e0602009c0030056007430b861f002600bc00286e50da608ac11680292221004e001802b1e32007430e86170c3e006c37c864f0cb61b9433b86a90da63f241158057005207f402d8013139100be1a180488057000c00e861d00364dac2ac90e70422014401c802b03ba07940f18f77005e113c00e402f800609c400e861f1dce366c0c18f8f01920a4c8598e1f1f66034c017883f23b20182028c01d1f8a3b9c0318055009a01446cd8fbb1c3e063c72d80d317a502660018617003902567c28002803b000c60f80031f8a00746cd81471f7634bc8ea401d8272001c033801d1e31019e0018d2f02bd007600e80e7012900760018067003a34bc21c409584623e3a049c211012e014c174819b00b3084404b805305d23c4a013c00316d618645b180831a1e016404983eb004e2bf42ba8fa30c26142c5038b6509ae3e5a049c00300b2007c0418d0f16d618645b18fa30c26281c5b2813112ce0874048c81d04d5016600180831a1e24245b5861916c62c8c020809103fa04dc48b805915fa0f7c40c879b22623e8c503409180062dac30c8b63164601040418d0f148e000c30c8b63155623243098b64811f003c00f91d51efd021630b8002808f000c03f89f5010626dc0638b330c32184c0238b288107000c1be801a80ff3e8c001404782e62cb201ec04500820352012c61f0005006e001803d008e011401e8b6b0006187c00d806f004a36547d9813d1f6901ee38a806080df00841e0406d9a5e000a00dc003003600f4023c07f16d5006e00180470c1e000c0238619003635e417480fd07b23d8a00dc00300de011c03d8a7f00da0114041821b25e224e4871822d045603d41d580bf003624ec04e80c48107011400388c10472177c7c581491f1d01ee00180470c3a0092036c04700da3d8c1ff817f0f563fb403d406d8006011c30c806f008a0ba449d806d1b0d01ee00180470c3201bc022803d1f7201e46cd4047800601bc01e804711be2d8203cc119028a2c32023c0031a5e000c023806f156a00f407b8a390d923ee409685af15ca010426c84ff0fd220543e1881f0b9e03fc11a826a808f011c001407793c6) (ReplayFast.packedGroup 5 0x1b2c27d8017012100d66f98035020a272a01ac9c51bf6000c00289c70b5e00944db80410b9600144e3807f13121b2c10e85af1b4500c65618b8306c625e2017d1f1158500b6001804680571c1c4ed4029806229bc0218aa6801f3cd45594003800600b400785130896023a008c6050021008e022808c804301140e7401f808a36d200dc0451b75005e0228ff680230114898400d808a4b82005c0450639001e02283448007001c0ae8003001e008a001c007000602140b0801d000a178c20d85f70bfe006c014800d0016005c17490051af2182445982c104e20aac0088787003e36846bf8a81010e0cfc0ab8d40803f04f47ee8f811fae0784653862d096a008200bcd8b027a3e72006cf59027a35c2005c0070052006c0428161003a000c20d85f1000a17dc00f82af047236a46d780dd0d0a08c46b1802d1a5a00346d0802b0016439c2ac84bf08663f3c3b88055162e005a006c007010a058400e80030836006c6d485f71b5e12c40ab804f1a81002e0038085003a000c20d8161003600b46968da9000a002c006402d82ba001a015c06900dd0036003808300a227a44c289f10232042c50181d511c9002e003808502c20074001841b003636a42fb8daf0962003419b806f0ab2055c21a815d1a8214540058d2d01da019405a8dac8053001c00d808502c20074001841b0bfe36ac7ad802904723e7a014c005010a000c00e841b0bee006c7ef85ff1eb60af47ed84b10bc60b5c17490051af2182445983d704e200440f087871fb2329c31680218f0a1ecc334401b800e02140b0801d000617fc00285f70036008401481491b2235dc6df82e9200a35e430488b3058209c40088d850f0e07846d98a950f9a329a014c0070042001400e80850006006c0b085ff0bee00047d48db91eca3f8c17490051af21824459805f00220f247ea878702ae3f840c8804c804300740428003006a000427e8038801b28fc51e803513f9000e003808502c2007401480030d5e1ac451f8a3d006a04044fe803718bd000e0418007001a00840148085003e000c2b887c70b5627bc02881d9078205ec25f843503ea146c0b78133258e196c0b681b88043000c00380850042058400e80050066024a006c005001900a6003800f02ba008e016850c803700bc170859115fe068c592400d83aa2daa004c0451dde1e5c89282db03f20bd404180a31fca2e0c00e805916f2051c0e74007801a009400480850036043404a90ef000e01cc00c8ab8801b003403680630012006c086803a8013018c00d810d00122ae40148023020a2e0c1708f9119e2015c3b3834b094203a400640238052006c00489c70c46))) (q (ReplayFast.packedGroup 4 0x4bc014801f154d000603f8011001a00044ba913c8003001c008800d000215cc015400180060414089865914fe0eb454485e3066e087402481ad025e44f401480e300023d9427e81251eb229bc2ea879f20422a92006c00300360414008865914fe004c10e86cb000e2a242f1803511fa22443d38ac3001a01f43cb8abf0faa207c05685ed1456197c011882d14f2114c0d180430919006e00580071565004e01b80078036001c00981050f29006e001801100fe004c082865914fe178c1d681130092006c10e81ad025e1c2402980271ec9007e0928f6480371c24009807f020a285a009c013000e002c0ea891a8027002c75f4007800e00d4008807f00261c2450b80030cb20634023810b0bc61b2c10e800d02ee1e44469802f074a01ac5c485b30361004e003800b001d001e0018047006a042c008800b020a01fc50582f50d96087400681770f221e641d98ab50f3a1fac003801316c600cc0448b0324f600940d140138006011c00687990ed2042c00f819300260094092801a802301fc00891e1006a004403885e3025600c2008c00b006a04144b68ab306c6282a005c02d00fe00d4005810b002223a400889e30e160754503403780fe278a00bc07f142d002e01a911b006a07f440c879b0015004601a85af03fa00447cb821d03fa) (q (ReplayFast.packedGroup 3 0x2002ca7f0007020c0008003020a00745c18003003a00043848ab88007000c002800f001600d4003800d0e122dac00a91e10012005a006c7091cfe4cf400b40038002000c0058035000e000403f8b73141e010417a884f03fa02cc3cb802116fe20544b886e707be0544583400b806a002c0168011001a000448f400380062cb2008c00b000e00440028794802300d4006c10b0079002e0078001000a2dca003c003000e2a240058041006a07f42e988190f36214c01b400b8002021455c400780022ab4002800e8003001c0058ab30006004400683ad000e2a242f1810514fe1964089800100fe01244ef821d035a) (ReplayFast.packedGroup 0 0x180850002020c00280070032009400140018106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35533 : (runProg 6 (evenMask 217) (s35533,get4 s35533 0) p35533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h99 h104 h108 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35533 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R (R Z5487 u63 63) u127 127),Z895,Z895⟩,⟨Z1743,Z6122,Z1743,Z1743⟩,⟨(R u99 Z2651 99),Z6963,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z266,Z4411,Z266,Z266⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5611 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1923,Z6400,Z1923,Z1923⟩,⟨Z2878,Z7202,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z5000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5741,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6664,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7495,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z644,Z5319,Z644,Z644⟩,⟨Z1447,Z5866,Z1447,Z1447⟩,⟨Z2423,Z6823,Z2423,Z2423⟩,⟨Z3522,(R Z7662 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5514 u96 96),Z954,Z954⟩,⟨Z1762,Z6184,Z1762,Z1762⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7001,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z296,Z4575,Z296,Z296⟩,⟨Z1124,(R Z5632 u96 96),Z1124,Z1124⟩,⟨(R Z1972 u104 104),Z6454,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2952 121),Z7237,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z479 76),Z5052,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1317,Z5772,Z1317,Z1317⟩,⟨(R u99 Z2232 99),(R Z6727 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨Z685,(R Z5350 u96 96),Z685,Z685⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨Z2454,Z6848,Z2454,Z2454⟩,⟨Z3575,(R Z7718 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z984 20),Z5564,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1829,Z6244,Z1829,Z1829⟩,⟨Z2767,(R Z7064 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z322 71),Z4663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5650 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6512,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7308,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5238 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1361,Z5805,Z1361,Z1361⟩,⟨(R Z2267 u12 12),Z6756,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3388,Z7587,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5402 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6014 u108 108),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7756,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4231,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1062,(R Z5589 u96 96),Z1062,Z1062⟩,⟨Z1894,Z6354,Z1894,Z1894⟩,⟨Z2826,(R Z7141 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4959,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u20 Z1200 20),(R (R Z5686 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2100 57),Z6572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7349 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5290,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1394,Z5841,Z1394,Z1394⟩,⟨Z2344,Z6796,Z2344,Z2344⟩,⟨Z3447,Z7620,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R Z5441 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6068,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2611,Z6905,Z2611,Z2611⟩,⟨Z3696,(R (R Z7833 u104 104) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z5497,Z908,Z908⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨(R u99 Z2658 99),Z6972,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z270,(R Z4427 u96 96),Z270,Z270⟩,⟨Z1108,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1108,Z1108⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,⟨(R u116 Z2917 116),Z7206,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z458,Z5027,Z458,Z458⟩,⟨(R u121 Z1279 121),Z5748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z6686 u104 104),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7506,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z650,(R (R Z5326 u63 63) u127 127),Z650,Z650⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5870 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z6830,Z2428,Z2428⟩,⟨Z3530,Z7688,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5519 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1796 99),Z6200,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z7012 u108 108),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4588 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1128,(R Z5636 u96 96),Z1128,Z1128⟩,⟨(R Z1976 u104 104),Z6470,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),Z7251,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,(R Z5195 u96 96),Z483,Z483⟩,⟨Z1328,(R (R Z5778 u63 63) u127 127),Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6736,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,Z7554,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z693 80),Z5361,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1544 126),Z5986,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u80 Z2484 80),(R Z6858 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3593,(R (R Z7723 u104 104) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5575,Z1023,Z1023⟩,⟨(R (R Z1842 u35 35) u52 52),Z6256,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u126 Z2800 126),Z7101,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4683,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5656,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z6524,Z2042,Z2042⟩,⟨(R u57 Z3032 57),(R Z7316 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z5245 u96 96),Z535,Z535⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z6763,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z7592 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5414 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z6026,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,⟨Z3665,(R Z7762 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4251 u63 63) u127 127),Z194,Z194⟩,⟨Z1072,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1072,Z1072⟩,⟨Z1899,Z6362,Z1899,Z1899⟩,⟨(R Z2851 u63 63),(R Z7158 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4965 u63 63) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5697 u63 63) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),(R Z6586 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7358 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,Z5300,Z606,Z606⟩,⟨(R u20 Z1399 20),Z5850,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2380 126),Z6806,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R Z7627 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),Z5461,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z6082 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z6912 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),Z5504,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,(R Z6150 u104 104),Z1754,Z1754⟩,⟨(R u116 Z2695 116),Z6983,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z287,(R (R (R Z4468 u63 63) u96 96) u127 127),Z287,Z287⟩,⟨Z1113,(R Z5623 u96 96),Z1113,Z1113⟩,⟨(R (R Z1949 u46 46) u54 54),Z6426,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7217,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u12 12),Z5037,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1296,Z5754,Z1296,Z1296⟩,⟨Z2187,Z6708,Z2187,Z2187⟩,⟨Z3320,(R Z7517 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5340 u96 96),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1481,Z5958,Z1481,Z1481⟩,⟨Z2438,(R Z6835 u108 108),Z2438,Z2438⟩,⟨Z3563,(R Z7693 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),Z5540,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 Z1805 99),(R Z6216 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7041,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4623,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5641 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z6480 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z7261 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z491,(R (R Z5221 u63 63) u127 127),Z491,Z491⟩,⟨Z1338,(R (R Z5785 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2247,(R Z6743 u104 104),Z2247,Z2247⟩,⟨Z3373,Z7572,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z5373,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6869 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7735,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,Z5581,Z1047,Z1047⟩,⟨(R u116 Z1860 116),Z6272,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2809 126),(R Z7114 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R (R Z4727 u63 63) u127 127),Z334,Z334⟩,⟨(R u71 Z1174 71),Z5665,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,Z6538,Z2053,Z2053⟩,⟨(R u121 Z3047 121),Z7326,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5256,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,(R (R Z5827 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2323,Z6768,Z2323,Z2323⟩,⟨Z3425,Z7597,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5423,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6036,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6893,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,(R Z7782 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5602 u96 96),Z1076,Z1076⟩,⟨Z1905,Z6378,Z1905,Z1905⟩,⟨Z2858,(R Z7166 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R Z4979 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5707 u63 63) u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2125 121),Z6608,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),Z7371,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,(R (R Z5306 u63 63) u127 127),Z621,Z621⟩,⟨Z1407,Z5854,Z1407,Z1407⟩,⟨(R u126 Z2388 126),Z6810,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z7637,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),Z5470,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6100,Z1726,Z1726⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6926,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R (R Z5508 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z6168,Z1758,Z1758⟩,⟨(R u116 Z2703 116),Z6992,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z292,(R (R Z4551 u63 63) u127 127),Z292,Z292⟩,⟨Z1118,(R Z5627 u96 96),Z1118,Z1118⟩,⟨Z1959,(R Z6434 u108 108),Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7226,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨(R Z1312 u58 58),Z5766,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2210 u35 35),Z6720,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3324,(R Z7526 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5345 u96 96),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1495,Z5966,Z1495,Z1495⟩,⟨(R Z2450 u127 127),Z6842,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3569,(R Z7701 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),(R (R Z5558 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6224,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2758,Z7052,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4647 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6500,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2964 121),(R Z7278 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z517 u12 12),Z5233,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1346,(R (R Z5795 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2254,Z6750,Z2254,Z2254⟩,⟨Z3382,Z7579,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z5383,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z6006,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5585 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1879,Z6284,Z1879,Z1879⟩,⟨(R u126 Z2816 126),Z7131,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1183 20),Z5673,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2086 57),(R Z6552 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z7339 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z580 76),Z5273,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,Z5833,Z1390,Z1390⟩,⟨Z2332,(R Z6775 u108 108),Z2332,Z2332⟩,⟨Z3441,(R Z7607 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5431 u96 96),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6052,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2596,Z6898,Z2596,Z2596⟩,⟨Z3679,(R Z7804 u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4367 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1088,Z1088⟩,⟨Z1919,(R Z6386 u108 108),Z1919,Z1919⟩,⟨(R Z2873 u127 127),Z7182,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4988 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z7387,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R (R Z5311 u63 63) u127 127),Z632,Z632⟩,⟨Z1424,(R (R Z5861 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u126 Z2394 126),Z6817,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3515,Z7652,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5480 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1738,Z6108,Z1738,Z1738⟩,⟨(R u116 Z2646 116),Z6951,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z5491,Z897,Z897⟩,⟨Z1744,Z6124,Z1744,Z1744⟩,⟨Z2652,Z6965,Z2652,Z2652⟩⟩,⟨⟨Z267,Z4416,Z267,Z267⟩,⟨Z1103,(R Z5612 u96 96),Z1103,Z1103⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,⟨(R u64 Z2886 64),Z7203,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z5742 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6672,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7497 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z646,Z5320,Z646,Z646⟩,⟨Z1461,(R (R Z5867 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2425 u63 63),(R Z6824 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3524,(R Z7663 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5515 u96 96),Z958,Z958⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7003,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z297,Z4579,Z297,Z297⟩,⟨Z1125,(R Z5633 u96 96),Z1125,Z1125⟩,⟨(R Z1973 u104 104),Z6456,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2953 121),Z7242,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5053 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1319,(R (R Z5773 u63 63) u127 127),Z1319,Z1319⟩,⟨(R u99 Z2233 99),Z6730,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3341,(R Z7535 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5351 u63 63) u96 96) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1533 126),Z5980,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2459,Z6850,Z2459,Z2459⟩,⟨Z3579,(R Z7719 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z987 20),(R (R Z5565 u63 63) u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1831,Z6248,Z1831,Z1831⟩,⟨Z2769,Z7089,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4671 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5651 u63 63) u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z6514 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z7309,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5240 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1363,Z5809,Z1363,Z1363⟩,⟨(R Z2268 u12 12),Z6758,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3390,Z7588,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z5406,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6016 u108 108),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6885,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,Z7758,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4239,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1064,(R Z5591 u96 96),Z1064,Z1064⟩,⟨Z1895,Z6356,Z1895,Z1895⟩,⟨Z2848,Z7146,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),Z4962,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z5691,Z1212,Z1212⟩,⟨(R u57 Z2102 57),Z6578,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z3106 116),Z7353,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5291 u63 63) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1395,(R (R Z5842 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2345,Z6798,Z2345,Z2345⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6070,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2613,Z6906,Z2613,Z2613⟩,⟨Z3707,(R (R Z7845 u104 104) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R (R Z5498 u63 63) u127 127),Z909,Z909⟩,⟨Z1751,Z6138,Z1751,Z1751⟩,⟨(R u99 Z2659 99),Z6974,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z272,(R Z4455 u96 96),Z272,Z272⟩,⟨Z1109,(R Z5617 u96 96),Z1109,Z1109⟩,⟨Z1937,Z6412,Z1937,Z1937⟩,⟨(R (R Z2928 u104 104) u128 128),Z7209,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z459,Z5029,Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),(R Z6688 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7512,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z651,(R Z5327 u96 96),Z651,Z651⟩,⟨Z1474,(R (R Z5871 u63 63) u127 127),Z1474,Z1474⟩,⟨Z2429,Z6831,Z2429,Z2429⟩,⟨Z3531,Z7689,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3808,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5520 u63 63) u96 96) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1797 99),Z6210,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2719,(R Z7022 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),Z4596,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1129,Z1129⟩,⟨Z1977,Z6472,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7252 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z5206,Z484,Z484⟩,⟨Z1331,Z5781,Z1331,Z1331⟩,⟨Z2243,Z6737,Z2243,Z2243⟩,⟨Z3355,Z7556,Z3355,Z3355⟩⟩,⟨⟨Z703,(R (R Z5362 u63 63) u127 127),Z703,Z703⟩,⟨(R u126 Z1545 126),Z5988,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6859 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3594,(R Z7726 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5576 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6260,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u126 Z2803 126),(R Z7102 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4691 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z5660,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z6532,Z2044,Z2044⟩,⟨(R u57 Z3033 57),Z7321,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,(R (R (R Z5246 u63 63) u96 96) u127 127),Z538,Z538⟩,⟨Z1373,Z5821,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6765,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,(R Z7593 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5416 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1611,Z6028,Z1611,Z1611⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3666,(R Z7765 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z5598 u96 96),Z1073,Z1073⟩,⟨Z1900,Z6364,Z1900,Z1900⟩,⟨Z2852,(R Z7159 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z387,(R Z4966 u96 96),Z387,Z387⟩,⟨(R Z1231 u84 84),(R (R Z5701 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2119 121),Z6592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7364,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1401,(R (R Z5851 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u126 Z2382 126),Z6807,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7629 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z6084 u104 104),Z1712,Z1712⟩,⟨(R (R Z2637 u35 35) u52 52),Z6919,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5505 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z6152 u104 104),Z1755,Z1755⟩,⟨(R u116 Z2697 116),Z6986,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z289,Z4539,Z289,Z289⟩,⟨Z1114,(R (R (R Z5624 u63 63) u96 96) u127 127),Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z6428,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7221,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),Z5039,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1302,Z5758,Z1302,Z1302⟩,⟨(R Z2188 u108 108),Z6713,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z7518 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5341 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1484,Z5960,Z1484,Z1484⟩,⟨Z2440,Z6838,Z2440,Z2440⟩,⟨Z3564,Z7694,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z972 20),(R (R Z5541 u63 63) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u99 Z1808 99),(R Z6218 u108 108),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7047,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6484,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z5224,Z493,Z493⟩,⟨Z1339,(R (R Z5787 u63 63) u127 127),Z1339,Z1339⟩,⟨Z2248,(R Z6744 u108 108),Z2248,Z2248⟩,⟨Z3375,(R Z7573 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z5375,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5996,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z6870 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7736 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5582,Z1049,Z1049⟩,⟨Z1871,(R Z6274 u104 104),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7122,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4728 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5669,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z6546,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R Z7327 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5257 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1385,Z5830,Z1385,Z1385⟩,⟨Z2325,Z6771,Z2325,Z2325⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5427,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6895,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3674,Z7786,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5603 u96 96),Z1077,Z1077⟩,⟨Z1908,Z6380,Z1908,Z1908⟩,⟨Z2863,(R Z7169 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R Z4983 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5714,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z6610 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7383 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,Z5307,Z623,Z623⟩,⟨(R u20 Z1409 20),(R (R Z5856 u63 63) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2390 126),Z6812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7639 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),Z5471,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z6102,Z1729,Z1729⟩,⟨(R u116 Z2643 116),Z6947,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5509 u96 96),Z917,Z917⟩,⟨Z1759,Z6172,Z1759,Z1759⟩,⟨(R u116 Z2704 116),Z6993,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z293,Z4556,Z293,Z293⟩,⟨Z1119,(R Z5629 u96 96),Z1119,Z1119⟩,⟨Z1960,Z6440,Z1960,Z1960⟩,⟨(R u121 Z2949 121),Z7227,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z476,(R (R Z5046 u63 63) u127 127),Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5767 u63 63) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2226 99),Z6723,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,(R Z7527 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z679 80),(R Z5346 u96 96),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1496,Z5968,Z1496,Z1496⟩,⟨(R Z2451 u127 127),(R Z6843 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,Z7704,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),Z5559,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6232,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2761,Z7055,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4648 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5647 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7279 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5234 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1347,Z5799,Z1347,Z1347⟩,⟨Z2256,Z6751,Z2256,Z2256⟩,⟨Z3384,Z7582,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5388,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1590,Z6008,Z1590,Z1590⟩,⟨(R u121 Z2542 121),(R Z6877 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7743 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4120 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R Z5586 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z7132 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4936 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1193 20),Z5678,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R Z6554 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),Z7345,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5275,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1391,(R (R Z5834 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2334,Z6778,Z2334,Z2334⟩,⟨Z3443,(R Z7608 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z5436 u96 96),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u65 Z1692 65),Z6056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6900,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R (R Z7808 u104 104) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z247,(R Z4372 u96 96),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5608 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1920,Z6390,Z1920,Z1920⟩,⟨(R Z2875 u127 127),(R Z7184 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4989 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R Z5731 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R Z6654 u104 104),Z2145,Z2145⟩,⟨(R u126 Z3208 126),Z7490,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,(R (R Z5312 u63 63) u127 127),Z635,Z635⟩,⟨(R u76 Z1430 76),(R (R Z5862 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨Z3517,Z7654,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z877 20),Z5481,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1739,Z6114,Z1739,Z1739⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6953,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,Z5492,Z899,Z899⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R u99 Z2655 99),(R Z6966 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z268,(R (R Z4419 u63 63) u127 127),Z268,Z268⟩,⟨Z1104,(R Z5614 u96 96),Z1104,Z1104⟩,⟨Z1925,Z6406,Z1925,Z1925⟩,⟨Z2888,Z7204,Z2888,Z2888⟩⟩,⟨⟨Z436,Z5014,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5745,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6674 u104 104) u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7502,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z647,Z5324,Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5868 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),(R Z6825 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3525,(R Z7673 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5516 u96 96),Z961,Z961⟩,⟨Z1764,Z6192,Z1764,Z1764⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7004 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z298,Z4584,Z298,Z298⟩,⟨Z1126,(R Z5634 u96 96),Z1126,Z1126⟩,⟨(R Z1974 u104 104),Z6460,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2954 121),(R Z7243 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5055 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1325,Z5776,Z1325,Z1325⟩,⟨Z2234,Z6731,Z2234,Z2234⟩,⟨Z3351,Z7540,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z690 80),Z5353,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1535 126),Z5982,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 Z2462 64),(R Z6852 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3589,Z7720,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z992 20) u52 52),Z5570,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1833,Z6252,Z1833,Z1833⟩,⟨Z2770,(R Z7090 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4672 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5652 u63 63) u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,(R Z6516 u104 104),Z2031,Z2031⟩,⟨(R u57 Z3021 57),Z7310,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5241 u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1365,(R (R Z5810 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2295,(R Z6759 u104 104),Z2295,Z2295⟩,⟨Z3412,Z7589,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5407 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6018,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6887,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R (R Z7759 u104 104) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4243,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1067,(R Z5593 u96 96),Z1067,Z1067⟩,⟨Z1897,Z6358,Z1897,Z1897⟩,⟨(R Z2849 u63 63),(R Z7147 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4963,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,(R (R Z5692 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2112 121),Z6580,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7356,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z599,Z5296,Z599,Z599⟩,⟨(R u20 Z1396 20),(R (R Z5846 u63 63) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2346,Z6800,Z2346,Z2346⟩,⟨Z3454,(R (R Z7623 u104 104) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z5452,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6078,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2626,Z6909,Z2626,Z2626⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z5501,Z910,Z910⟩,⟨Z1752,Z6146,Z1752,Z1752⟩,⟨(R u116 Z2693 116),Z6976,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z285,(R Z4464 u96 96),Z285,Z285⟩,⟨Z1110,(R Z5619 u96 96),Z1110,Z1110⟩,⟨(R (R Z1945 u46 46) u54 54),Z6416,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7215,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u12 12),Z5034,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1282,(R (R Z5751 u63 63) u127 127),Z1282,Z1282⟩,⟨(R Z2185 u108 108),(R Z6692 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨Z652,Z5336,Z652,Z652⟩,⟨Z1478,(R (R Z5872 u63 63) u127 127),Z1478,Z1478⟩,⟨Z2432,Z6833,Z2432,Z2432⟩,⟨Z3533,Z7691,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z35,Z35⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5531 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1799 99),Z6212,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z7026,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z4607,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5638 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z6474 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z7253 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z485,(R (R Z5207 u63 63) u127 127),Z485,Z485⟩,⟨Z1336,(R (R Z5782 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2244,Z6740,Z2244,Z2244⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨Z705,Z5371,Z705,Z705⟩,⟨(R u126 Z1546 126),Z5990,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6860,Z2507,Z2507⟩,⟨Z3595,(R Z7727 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5579,Z1044,Z1044⟩,⟨(R u99 Z1848 99),Z6262,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 Z2806 126),Z7112,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4711,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z6534,Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z7322,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u67 67),Z5248,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1374,(R (R Z5822 u63 63) u127 127),Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),Z6766,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7594,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5417 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1613 64),Z6030,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6891,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3668,(R Z7771 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4264 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R Z5599 u96 96),Z1074,Z1074⟩,⟨Z1902,Z6368,Z1902,Z1902⟩,⟨Z2854,Z7162,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),Z4977,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R (R Z5704 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),Z6600,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),(R Z7366 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z615,(R (R Z5302 u63 63) u127 127),Z615,Z615⟩,⟨(R u20 Z1403 20),(R (R Z5852 u63 63) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2384 126),Z6808,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7633,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5463 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6090,Z1723,Z1723⟩,⟨(R (R Z2638 u35 35) u52 52),Z6920,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),Z5506,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,(R Z6154 u108 108),Z1756,Z1756⟩,⟨(R u116 Z2698 116),(R Z6987 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z290,Z4543,Z290,Z290⟩,⟨Z1115,(R Z5625 u96 96),Z1115,Z1115⟩,⟨Z1955,(R Z6430 u104 104),Z1955,Z1955⟩,⟨(R u57 Z2946 57),(R Z7222 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z469 76),Z5040,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5759,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,Z6714,Z2189,Z2189⟩,⟨Z3322,Z7522,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5342 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1485,Z5962,Z1485,Z1485⟩,⟨(R Z2448 u127 127),Z6839,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3566,Z7696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),Z5549,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6220 u108 108),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7048 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4639,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5643 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),Z5227,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1340,(R (R Z5788 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2250,Z6747,Z2250,Z2250⟩,⟨Z3378,(R Z7574 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5998,Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z6871,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7737 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4111,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z5583 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1873,(R Z6276 u104 104),Z1873,Z1873⟩,⟨(R u126 Z2813 126),(R Z7123 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4731 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5670,Z1177,Z1177⟩,⟨Z2055,Z6548,Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R Z7328 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5266,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1388,(R (R Z5831 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2326,Z6773,Z2326,Z2326⟩,⟨Z3428,(R Z7601 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5429,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),(R Z6896 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,(R (R Z7787 u104 104) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4313,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5605 u96 96),Z1079,Z1079⟩,⟨Z1911,(R Z6382 u104 104),Z1911,Z1911⟩,⟨Z2864,Z7177,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R Z4984 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5715,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6614 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7384 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,(R (R Z5309 u63 63) u127 127),Z625,Z625⟩,⟨(R u20 Z1412 20),Z5858,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2391 126),(R Z6813 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,Z7646,Z3509,Z3509⟩⟩,⟨⟨Z859,(R (R Z5472 u63 63) u127 127),Z859,Z859⟩,⟨Z1734,Z6104,Z1734,Z1734⟩,⟨(R u116 Z2644 116),Z6949,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z5511 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1760,Z6178,Z1760,Z1760⟩,⟨(R u116 Z2706 116),Z6995,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z294,Z4563,Z294,Z294⟩,⟨Z1121,(R Z5630 u96 96),Z1121,Z1121⟩,⟨Z1969,Z6448,Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z7232,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z477 76),Z5049,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5768,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨Z3328,Z7530,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z680 80),(R Z5347 u96 96),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1497,Z5974,Z1497,Z1497⟩,⟨(R Z2452 u127 127),(R Z6844 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3572,(R Z7707 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z981 20),Z5562,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6238,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2764,Z7057,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5648 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6504,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7283 u104 104) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R Z5236 u96 96),Z519,Z519⟩,⟨Z1349,Z5800,Z1349,Z1349⟩,⟨Z2259,Z6752,Z2259,Z2259⟩,⟨Z3385,(R Z7583 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5396 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1591,(R Z6010 u104 104),Z1591,Z1591⟩,⟨(R u121 Z2544 121),(R Z6878 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R Z7744 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨Z1058,(R Z5587 u96 96),Z1058,Z1058⟩,⟨Z1888,Z6350,Z1888,Z1888⟩,⟨Z2821,(R Z7133 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z344 7),(R Z4939 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1194 20),(R (R Z5679 u63 63) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2091 57),Z6558,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7347,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5276 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1392,(R (R Z5836 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,⟨Z3445,(R Z7618 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z5437 u96 96),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2599 116),Z6903,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3690,(R Z7811 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z259,Z4392,Z259,Z259⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5609 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1921,Z6392,Z1921,Z1921⟩,⟨(R Z2876 u127 127),Z7185,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z6656 u104 104),Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7491,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z638,Z5313,Z638,Z638⟩,⟨(R u76 Z1436 76),Z5864,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2402,Z6819,Z2402,Z2402⟩,⟨Z3519,Z7659,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z879 20),Z5484,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1740,Z6118,Z1740,Z1740⟩,⟨(R u116 Z2648 116),Z6961,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5493 u63 63) u127 127),Z907,Z907⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R u99 Z2656 99),(R Z6967 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z269,(R (R Z4420 u63 63) u127 127),Z269,Z269⟩,⟨Z1105,(R Z5615 u96 96),Z1105,Z1105⟩,⟨Z1928,Z6408,Z1928,Z1928⟩,⟨(R u116 Z2911 116),Z7205,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6680 u104 104),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7503,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z649,Z5325,Z649,Z649⟩,⟨(R (R Z1470 u30 30) u61 61),Z5869,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),Z6829,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3527,(R (R Z7678 u104 104) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5518 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1793 99),Z6196,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7005 u108 108),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4587 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,(R Z5635 u96 96),Z1127,Z1127⟩,⟨Z1975,Z6462,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7244 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5056 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1326,Z5777,Z1326,Z1326⟩,⟨(R u99 Z2235 99),Z6732,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3352,(R Z7552 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z692 80),Z5356,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1536 126),Z5984,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2471 64),Z6857,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3591,Z7722,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R (R Z5571 u63 63) u127 127),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1836,Z6254,Z1836,Z1836⟩,⟨Z2771,Z7097,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z326 71),Z4679,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5653,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z6518 u108 108),Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z7314,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5242 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1368,(R (R Z5816 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2310,(R Z6760 u108 108),Z2310,Z2310⟩,⟨Z3413,Z7591,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5411 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6020,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2556,Z6888,Z2556,Z2556⟩,⟨Z3663,(R Z7760 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4248,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1070,(R Z5596 u96 96),Z1070,Z1070⟩,⟨Z1898,Z6360,Z1898,Z1898⟩,⟨(R Z2850 u63 63),(R Z7148 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4964,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5696,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),(R Z6584 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7357 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z603,(R (R Z5297 u63 63) u127 127),Z603,Z603⟩,⟨Z1398,(R (R Z5849 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u126 Z2377 126),(R Z6802 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7626 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5453 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6080,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,Z6911,Z2631,Z2631⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R (R Z5502 u63 63) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,Z6148,Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z6982,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z286,(R (R (R Z4467 u63 63) u96 96) u127 127),Z286,Z286⟩,⟨Z1112,(R Z5622 u96 96),Z1112,Z1112⟩,⟨(R (R Z1948 u46 46) u54 54),Z6418,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7216,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z462 u12 12),Z5036,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,(R (R Z5752 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z6700 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨Z657,(R (R Z5339 u63 63) u127 127),Z657,Z657⟩,⟨Z1479,Z5956,Z1479,Z1479⟩,⟨Z2434,(R Z6834 u104 104),Z2434,Z2434⟩,⟨Z3534,(R Z7692 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u67 67),Z5534,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1802 99),(R Z6214 u104 104),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7040,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4619 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5640 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z6476 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z7259,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,Z5220,Z486,Z486⟩,⟨Z1337,Z5784,Z1337,Z1337⟩,⟨Z2245,Z6742,Z2245,Z2245⟩,⟨Z3372,Z7568,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5372 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u96 96),Z5992,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2509 57),Z6862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z7733,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5580 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6270,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u126 Z2807 126),(R Z7113 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4716,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1172 71),Z5663,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6536,Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z7324,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5251,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z6767,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7596,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5418 u96 96),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u64 Z1615 64),Z6032,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6892,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3670,(R Z7772 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4308,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R Z5601 u96 96),Z1075,Z1075⟩,⟨Z1903,Z6370,Z1903,Z1903⟩,⟨Z2855,(R (R Z7163 u104 104) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4978 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5706 u63 63) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2123 121),Z6606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),Z7367,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨(R u20 Z1405 20),Z5853,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2386 126),Z6809,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z7634,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),Z5466,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z6092,Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z6921,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,(R (R Z5507 u63 63) u127 127),Z915,Z915⟩,⟨Z1757,Z6160,Z1757,Z1757⟩,⟨(R u116 Z2700 116),(R Z6988 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z291,Z4548,Z291,Z291⟩,⟨Z1116,(R Z5626 u96 96),Z1116,Z1116⟩,⟨Z1957,(R Z6432 u104 104),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7223 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5041 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5761,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z6715,Z2196,Z2196⟩,⟨Z3323,Z7525,Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5343 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,Z5964,Z1487,Z1487⟩,⟨Z2449,Z6840,Z2449,Z2449⟩,⟨Z3568,Z7699,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z975 20),(R (R Z5550 u63 63) u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6222,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2757,(R Z7049 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5645 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7267 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u12 12),Z5231,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,Z5794,Z1341,Z1341⟩,⟨Z2253,Z6748,Z2253,Z2253⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5381 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u63 63),Z6000,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2538 121),Z6873,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,Z7738,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z5584,Z1053,Z1053⟩,⟨Z1876,(R Z6280 u108 108),Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R Z7124 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4732 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5671 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2083,(R Z6550 u104 104),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7337,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5270,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1389,Z5832,Z1389,Z1389⟩,⟨Z2330,(R Z6774 u104 104),Z2330,Z2330⟩,⟨Z3430,Z7606,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5430 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1678 1),Z6048,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2590 116),(R Z6897 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3677,(R Z7803 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5606 u96 96),Z1082,Z1082⟩,⟨Z1914,(R Z6384 u104 104),Z1914,Z1914⟩,⟨(R Z2872 u127 127),Z7179,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4985 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5716 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6626,Z2131,Z2131⟩,⟨(R u126 Z3206 126),Z7385,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z631,Z5310,Z631,Z631⟩,⟨(R u76 Z1423 76),(R (R Z5859 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2393 126),(R Z6814 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R Z7647 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z864,Z5479,Z864,Z864⟩,⟨Z1735,Z6106,Z1735,Z1735⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6950,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5513 u96 96),Z943,Z943⟩,⟨Z1761,Z6180,Z1761,Z1761⟩,⟨(R u116 Z2709 116),(R Z6996 u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z295,Z4564,Z295,Z295⟩,⟨Z1123,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1123,Z1123⟩,⟨(R Z1971 u104 104),Z6452,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7234 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5050 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1316,Z5769,Z1316,Z1316⟩,⟨(R u99 Z2230 99),(R Z6726 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3337,Z7531,Z3337,Z3337⟩⟩,⟨⟨Z683,(R Z5349 u96 96),Z683,Z683⟩,⟨Z1498,Z5976,Z1498,Z1498⟩,⟨(R Z2453 u127 127),Z6847,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3574,(R Z7708 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),Z5563,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨Z2766,Z7062,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6510,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7307,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5237 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R (R Z5801 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z6753,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,(R Z7584 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5401,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1600 u96 96),(R Z6012 u104 104),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2547 121),(R Z6880 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7754 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4227,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1060,(R Z5588 u96 96),Z1060,Z1060⟩,⟨Z1893,Z6352,Z1893,Z1893⟩,⟨Z2825,Z7139,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4951 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1195 20),Z5683,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2095 57),Z6568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3090 64),(R Z7348 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5284 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1393,(R (R Z5837 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2342,Z6795,Z2342,Z2342⟩,⟨Z3446,(R Z7619 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z5440 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6062,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z6904,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R Z7814 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z263,Z4408,Z263,Z263⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5610 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1922,Z6398,Z1922,Z1922⟩,⟨(R Z2877 u127 127),Z7187,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5740,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6660 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7492,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z641,(R Z5314 u96 96),Z641,Z641⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5865 u63 63) u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2412,Z6821,Z2412,Z2412⟩,⟨Z3521,Z7661,Z3521,Z3521⟩⟩,⟨⟨Z882,Z5486,Z882,Z882⟩,⟨Z1741,Z6120,Z1741,Z1741⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6962,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35533 ok35533)
