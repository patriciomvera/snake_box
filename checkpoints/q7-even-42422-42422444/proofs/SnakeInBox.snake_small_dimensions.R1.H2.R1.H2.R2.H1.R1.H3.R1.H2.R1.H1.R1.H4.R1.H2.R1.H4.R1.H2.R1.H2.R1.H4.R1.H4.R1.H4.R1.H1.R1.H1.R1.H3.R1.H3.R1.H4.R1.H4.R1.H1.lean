import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s40353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424537) (lf 7674593213570546450452) (lf 90117)) (node (lf 18143888220177) (lf 9060679752) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953526453) (lf 131952938975276) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 1080983765390327898) (lf 15772442787) (lf 15772442787))) (node (node (lf 79174032212100) (lf 3293511) (lf 882806692101259286) (lf 79174032212100)) (node (lf 30239724199971) (lf 1053936877918584856) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557171361) (lf 1035926877187522612) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407546245347) (lf 1044917586049024008) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879456905) (lf 3449251) (lf 1044928583044513828) (lf 11879456905)) (node (lf 1351106279510409228) (lf 1144042956669141016) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175256455500754599946) (lf 9371999931821271629878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9372022478413690945710) (lf 7305793433487435923464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029725442067) (lf 11543830572) (lf 1044946176036126768) (lf 50029725442067)) (node (lf 8855301943827497320592) (lf 1053928081825906716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672278) (lf 1053967664244621384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640414) (lf 7305676342096147333132) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1138823) (lf 3309861) (lf 7305793440084505690132) (lf 1138823)) (node (lf 864779649745649808) (lf 983047) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1548469) (lf 8486529189186280128556) (lf 1548469) (lf 1548469)) (node (lf 1062977070778040516) (lf 1080992561483350122) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 86321394720901) (lf 3424599) (lf 1044943975268007958) (lf 86321394720901)) (node (lf 8486322024707295297670) (lf 981884780365135896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5570617411) (lf 9372026952319524274228) (lf 5570617411) (lf 5570617411)) (node (lf 15906726117) (lf 7231844327605877866504) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 105562176487435) (lf 8191291207615796346916) (lf 10403094675)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 1044957168468213768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214830107) (lf 12080701492) (lf 1071965575314260038) (lf 2214830107)) (node (lf 1482805) (lf 9371981903129110954012) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 15435874390) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105599) (lf 7305793435686459179020) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 8191048005539336503318) (lf 1409392645)) (node (lf 12013887651) (lf 1026940568519524359) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672799) (lf 8412535051706494795828) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608643239) (lf 7674476113383164837896) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 828759099197227040) (lf 81605370723245044590002182)) (node (lf 15637717129) (lf 119852807815192) (lf 15637717129) (lf 15637717129)) (node (lf 1459205866317692932) (lf 1035927976699035702) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 69826438324327) (lf 7231871349203642138632) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10537312403) (lf 9060401176) (lf 1044943976341749798) (lf 10537312403)) (node (lf 12819226795) (lf 8633895967397272535068) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8486529200181396406336) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 103914386137229) (lf 100064618528822) (lf 7453376426261984362564) (lf 103914386137229)) (node (lf 846777897163456660) (lf 9371756731943835041836) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 17114587343) (lf 128658296356966) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 7010438369321756573716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 3277119) (lf 7305649325995941199894) (lf 73735)) (node (lf 15369281699) (lf 774704900767711256) (lf 15369281699) (lf 15369281699)) (node (lf 140200551833775) (lf 981883680853655604) (lf 140200551833775) (lf 140200551833775)) (node (lf 8781695141208057757862) (lf 8191020976244990836744) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3342703) (lf 7674728328156437577760) (lf 1187857)) (node (lf 11745468587) (lf 128649974693912) (lf 11745468587) (lf 11745468587)) (node (lf 113263053914246) (lf 100063611895862) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192058063) (lf 8191147077034557440008) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 85771235688476) (lf 1044946175633473578) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 1035913683047874588) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151123) (lf 15301640264) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 1026926274868150283) (lf 1044957172628963398) (lf 6375858207)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913040483) (lf 1144039658134208598) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 1044928581970771988) (lf 155659)) (node (lf 87045020344130017658339344) (lf 14630871130) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685041835) (lf 1026915279752052780) (lf 12685041835) (lf 12685041835)) (node (lf 195719848542276) (lf 1035953266674679908) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 3490121) (lf 127555698081814) (lf 352267)) (node (lf 10847144907794593103878) (lf 819754091852234776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197630113) (lf 8412697181293080428596) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307900334251) (lf 6125012661583527231496) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14027202705) (lf 3187075) (lf 855785095276511268) (lf 14027202705)) (node (lf 95119232770189) (lf 6641602571436743295004) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 12885491776) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723713584) (lf 1044942874816839688) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 87421711769747) (lf 94563771711499) (lf 909831590682116158) (lf 87421711769747)) (node (lf 3557187603) (lf 8486484144393913319452) (lf 3557187603) (lf 3557187603)) (node (lf 6376087635) (lf 1053968763756265544) (lf 6376087635) (lf 6376087635)) (node (lf 141304358953199) (lf 828759097855049740) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3260711) (lf 7674737328758622568468) (lf 1204363)) (node (lf 3422855203) (lf 17046683655) (lf 3422855203) (lf 3422855203)) (node (lf 12953559213) (lf 8634112148975479734316) (lf 12953559213) (lf 12953559213)) (node (lf 1062977070777794724) (lf 5460866824533992112136) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 702640716170477700) (lf 3178845) (lf 1071984264730230806) (lf 702640716170477700)) (node (lf 15637733541) (lf 1080963973643681816) (lf 15637733541) (lf 15637733541)) (node (lf 13624713411) (lf 864791189785149494) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 8191075019440519381000) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 9060401163) (lf 8191147093527231856678) (lf 12013723795)) (node (lf 7449485359) (lf 8043591149838238384156) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 139650862661696) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107210014928) (lf 5682263784414951669772) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214830093) (lf 981883684142137396) (lf 999913478834339920) (lf 2214830093)) (node (lf 1387137825643986964) (lf 1080949680529866780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 17046683734) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 8781541968785162420236) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630814725) (lf 3260721) (lf 6493974572352735019030) (lf 4630814725)) (node (lf 29140078338083) (lf 1080983766665396314) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575607) (lf 9371765743541136310324) (lf 12953575607) (lf 12953575607)) (node (lf 135805324288199) (lf 5534689829625983565832) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 3359079) (lf 1044931881311010848) (lf 1433745)) (node (lf 15637880969) (lf 131948912115736) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 1144014369366540342) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 1044926382142177288) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990677) (lf 128649974185991) (lf 7305703380186586021930) (lf 12147990677)) (node (lf 16040583343) (lf 864776895194464284) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 9371972915721065496640) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 6051207673089068548108) (lf 1859763) (lf 1859763))) (node (node (lf 846763051944411276) (lf 1053942377691824182) (lf 8781541999571487998020) (lf 846763051944411276)) (node (lf 34638307581975) (lf 819749695953223724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144036915530023070) (lf 131957099724906) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211529) (lf 8191029990041315360788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3408193) (lf 6272640665065582018582) (lf 1122439)) (node (lf 12148121765) (lf 85767678558232) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 98964100153396) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789404901) (lf 5903633718300100444168) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3457393) (lf 7674737335355692335136) (lf 5435957261)) (node (lf 11745452195) (lf 1053962166686400536) (lf 11745452195) (lf 11745452195)) (node (lf 1035941177349128326) (lf 8855419040162426601526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773485287) (lf 882806691161735176) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 100065692762246) (lf 1026906483658555403) (lf 909828291610361904) (lf 100065692762246)) (node (lf 16174686383) (lf 1144000075715379228) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 983112) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 828752500785184780) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595743) (lf 105562176946240) (lf 1044949476315889738) (lf 14966595743)) (node (lf 135802505322663) (lf 94563771940908) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181492323) (lf 1080992560946430038) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 1044923084412551188) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 882806691967041556) (lf 548883)) (node (lf 10625612834976674545680) (lf 15435874311) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12819194011) (lf 94566053756972) (lf 12819194011) (lf 12819194011)) (node (lf 195719848296484) (lf 9371999957110039068772) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 3260747) (lf 8191210135125922136086) (lf 1400971)) (node (lf 11745419427) (lf 1026919677798285336) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 981883682867068980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411765419) (lf 7453178234893030866952) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 3383707) (lf 936849888569327652) (lf 1812111379)) (node (lf 130304007577741) (lf 94568469331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982089117834) (lf 1035933474257174592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107185) (lf 8191246156226359771144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407060603027) (lf 1026915279751708683) (lf 936856486981271620) (lf 120407060603027)) (node (lf 1482931) (lf 8486529180390187106332) (lf 1482931) (lf 1482931)) (node (lf 12765570287405265141786) (lf 1080992560946430024) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310257855) (lf 7674638245168773726220) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597587) (lf 3195179) (lf 8191291198819703324692) (lf 1597587)) (node (lf 3422904355) (lf 125351037157387) (lf 3422904355) (lf 3422904355)) (node (lf 12684992669) (lf 9371999926323713490988) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3162463) (lf 891813891624452122) (lf 253969)) (node (lf 12416508041) (lf 12885426200) (lf 12416508041) (lf 12416508041)) (node (lf 14161600707) (lf 8633941017687197483062) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574827) (lf 6493992579054663139336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7748434236364146507923) (lf 139647037456395) (lf 909828290939273254) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 810733702887145500) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1080969471202082880) (lf 14027448523) (lf 14027448523)) (node (lf 9445818464106941382832) (lf 6272559594774731063308) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88521223397517) (lf 98965375615028) (lf 130857454469230) (lf 88521223397517)) (node (lf 99517816152213) (lf 7084360466799689891884) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418591) (lf 131956025983066) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 1044949472155140108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7305631311597431685142) (lf 13221568645)) (node (lf 55528894341157) (lf 1080989262411497483) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200686117047) (lf 8043645206227906461748) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3359083) (lf 909828290536620064) (lf 1695883)) (node (lf 1044936279761125512) (lf 14630469656) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630151028807) (lf 126456051843126) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 7305676339897124077576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 30238247673875) (lf 9060679704) (lf 909828291207708714) (lf 30238247673875)) (node (lf 62125695688749) (lf 8486367050803601473564) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884099088) (lf 8855491103254022799424) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8523817079) (lf 7231799293808627335180) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846487) (lf 1144014369970962486) (lf 1044957172494745668) (lf 2214846487)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966988961) (lf 139654083887216) (lf 14966988961) (lf 14966988961)) (node (lf 3326217) (lf 828747003763834900) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1044926383081701398) (lf 1122313)) (node (lf 15369412773) (lf 1080949679992307736) (lf 15369412773) (lf 15369412773)) (node (lf 175926222913568) (lf 125356405981236) (lf 175926222913568) (lf 175926222913568)) (node (lf 131957033582820) (lf 6493929528659879837704) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288604689) (lf 3424627) (lf 1044946174962384928) (lf 3288604689)) (node (lf 1417261) (lf 125352379449368) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8855464076158700388406) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 999900281473581064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 85770967646236) (lf 7305766433879904206896) (lf 13745439023113)) (node (lf 16174686381) (lf 126454307012636) (lf 16174686381) (lf 16174686381)) (node (lf 14161584277) (lf 131948912230472) (lf 14161584277) (lf 14161584277)) (node (lf 25233924214) (lf 1044925282898968588) (lf 25233924214) (lf 25233924214))) (node (node (lf 12819095703) (lf 1105992) (lf 1071984269562069086) (lf 12819095703)) (node (lf 9076653869361651925158) (lf 1053936877918814252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 1144046255204073558) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 828752501322055700) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 1071957876316946452) (lf 1138821)) (node (lf 106113677893777) (lf 15704612970) (lf 106113677893777) (lf 106113677893777)) (node (lf 104466222497946) (lf 8634058105779951190060) (lf 104466222497946) (lf 104466222497946)) (node (lf 130307766132933) (lf 1053968764695822438) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 1044942875756363798) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 1144013269854748696) (lf 15503581351) (lf 15503581351)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458493610) (lf 6125039683181291503624) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422740499) (lf 3506559) (lf 7674728330355460833316) (lf 3422740499)) (node (lf 8707655931444491223180) (lf 8633850931400998748188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 1144019866924679232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363505) (lf 1044946173351772168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043492070650799079562) (lf 1144008871808172043) (lf 909835988728627270) (lf 8043492070650799079562)) (node (lf 12282388643) (lf 9371972895929856196636) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 1144046255204073544) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708849987774) (lf 936849886958714892) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 872488965) (lf 3375405) (lf 1071984264596013076) (lf 872488965)) (node (lf 12013838499) (lf 131948912230411) (lf 12013838499) (lf 12013838499)) (node (lf 69823350956087) (lf 819754093060210740) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 828739306377019400) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 3342687) (lf 7305658338692754096160) (lf 385031)) (node (lf 11879620745) (lf 1080969471201902616) (lf 11879620745) (lf 11879620745)) (node (lf 8338874188302428700867) (lf 12214403126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856897103) (lf 7674584199774221926408) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29139004497941) (lf 105562176487448) (lf 7305793449980110340134) (lf 29139004497941)) (node (lf 11879702695) (lf 819740899860201500) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8486484164185122619456) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 12214255623) (lf 7674737351848366751806) (lf 103914386186381)) (node (lf 103915996881045) (lf 8043591158634331406380) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 128658162139236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326211) (lf 6051207677487115059220) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 8781370837496880168982) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1144040758250029158) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 8855301945472603127860) (lf 12819292319) (lf 12819292319)) (node (lf 131407143297191) (lf 7231790284410349322248) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3539307) (lf 1071957877122252832) (lf 1433759)) (node (lf 10994466657705893576714) (lf 16107044888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98530627489893313900199942) (lf 139650191573046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735787) (lf 7010555456314998652936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447000599) (lf 819740903416971292) (lf 7305793452179133595690) (lf 47832447000599)) (node (lf 62125695672337) (lf 10469572636) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422773392) (lf 9372026958916594040896) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800679) (lf 828747003226963980) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 12885426187) (lf 1044946177512521798) (lf 4228112411)) (node (lf 105015777091751) (lf 864785691287486508) (lf 105015777091751) (lf 105015777091751)) (node (lf 2105505) (lf 119854821228630) (lf 2105505) (lf 2105505)) (node (lf 3260685) (lf 8191048004439824875540) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 7305703369191469744150) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 94562832187416) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389089) (lf 12080578612) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545429098538) (lf 7305586267904576503816) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715085) (lf 3252619) (lf 7305658340891777351716) (lf 10805715085)) (node (lf 26941055082509) (lf 126451891093528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142137864) (lf 1035927977907241014) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762366017710) (lf 7305766411889671651336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261021641035644936) (lf 819749693805658119) (lf 8191237171017337569328) (lf 1261021641035644936)) (node (lf 12953460881) (lf 139648446742556) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 1053962166686400584) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 7305658327697637818380) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 126453166161992) (lf 1318945) (lf 1318945)) (node (lf 9076653868811560468630) (lf 119858310889516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 8855464095949909688410) (lf 15772475619) (lf 15772475619)) (node (lf 3227927) (lf 8781388850795878055956) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 1044926382947483668) (lf 155653)) (node (lf 35736342732825) (lf 139647305891912) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565532897460) (lf 11543707692) (lf 105565532897460) (lf 105565532897460)) (node (lf 8634112179769926238370) (lf 1144034160576233562) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1138699) (lf 3342663) (lf 891813891356016662) (lf 1138699)) (node (lf 56628540137507) (lf 1080958476085461016) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557105825) (lf 1080962874132316212) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407546245323) (lf 8781325793804024987656) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940553) (lf 3473785) (lf 828759099465662500) (lf 14026940553)) (node (lf 97318390292645) (lf 131949449314328) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328513094792527882) (lf 1080963974181027894) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 10404098780955983101962) (lf 11543085067) (lf 8191291214212866113584) (lf 10404098780955983101962)) (node (lf 1466419) (lf 1080949679992782876) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1080989262411497544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563640382) (lf 7453250294686092181516) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1204359) (lf 3162407) (lf 7674728321559367811092) (lf 1204359)) (node (lf 1335331) (lf 1106040) (lf 1335331) (lf 1335331)) (node (lf 1548461) (lf 8634103141776224976940) (lf 1548461) (lf 1548461)) (node (lf 1062977070778040484) (lf 9372026982006338224234) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 95118293082253) (lf 3490135) (lf 8781541974282720559126) (lf 95118293082253)) (node (lf 11879637157) (lf 1026920777309929496) (lf 11879637157) (lf 11879637157)) (node (lf 6644359235) (lf 1144013269855305780) (lf 6644359235) (lf 6644359235)) (node (lf 15906726061) (lf 7305631303900850290696) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 9060286475) (lf 1071984265669754916) (lf 12013707411)) (node (lf 3288719403) (lf 7084360458003596869660) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 128655746220096) (lf 7449747535) (lf 7449747535)) (node (lf 141303419314385) (lf 8781650052977196253192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944730714125) (lf 12080021515) (lf 936859785516154954) (lf 15944730714125)) (node (lf 29140480991253) (lf 8855491083462813499420) (lf 29140480991253) (lf 29140480991253)) (node (lf 999919527894007962) (lf 15704342614) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249067201) (lf 1044942875085275148) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1044919786011836438) (lf 2483134469)) (node (lf 15235113123) (lf 1026940568519524363) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893667069982) (lf 8486322028001467220020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726957799) (lf 8190984947447971807240) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187979) (lf 3457381) (lf 7231916398394055458848) (lf 1187979)) (node (lf 12416589961) (lf 125351037042712) (lf 12416589961) (lf 12416589961)) (node (lf 15369543875) (lf 1053942375476953142) (lf 15369543875) (lf 15369543875)) (node (lf 61030076833871) (lf 7305658325498614562824) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147925139) (lf 119855827861528) (lf 8191291208715307974694) (lf 12147925139)) (node (lf 16040452267) (lf 8855256896282189807644) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 8634103152771341254720) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1044916486805815308) (lf 2023635) (lf 2023635))) (node (node (lf 720662262378037388) (lf 100061329932299) (lf 7674737355146901635140) (lf 720662262378037388)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 131956831289446) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3309887) (lf 7674584207470803320854) (lf 188423)) (node (lf 99517413499043) (lf 864776894657298456) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551833759) (lf 1026919677798449204) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076843046387410583718) (lf 1044916486537379848) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3375473) (lf 8191237162221244547104) (lf 1140957193)) (node (lf 11611234467) (lf 8053768216) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177349128326) (lf 1144014369366655030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058031) (lf 1044931879700398088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488019) (lf 10469212167) (lf 1044957170749915178) (lf 100615985488019)) (node (lf 11879702701) (lf 1053928081825792028) (lf 11879702701) (lf 11879702701)) (node (lf 1794259) (lf 15435874376) (lf 1794259) (lf 1794259)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 1053947873035026439) (lf 8781650087062056714310) (lf 10805829787)) (node (lf 105015642841255) (lf 864785694508711980) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 1053968763756265558) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 7231916391796985692180) (lf 286731)) (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12684976283) (lf 1035922479141011500) (lf 12684976283) (lf 12684976283)) (node (lf 195719848542244) (lf 9371981942711529554020) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 3162443) (lf 1071957876451164182) (lf 614411)) (node (lf 10847144912192639614982) (lf 864790088797028376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7121298999747529801888) (lf 8486484157588052852788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307900137643) (lf 828747002958528520) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 882806693040783396) (lf 7674638256168252833928)) (node (lf 130303739125925) (lf 6715389547731715719196) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509461699) (lf 105558888218688) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317723467824) (lf 8781532959386884407304) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10671595675) (lf 981879282806915079) (lf 127556101013566) (lf 10671595675)) (node (lf 3691405347) (lf 8634058096983858167836) (lf 3691405347) (lf 3691405347)) (node (lf 6376087627) (lf 1080990361923141704) (lf 6376087627) (lf 6376087627)) (node (lf 141304358887615) (lf 7231916387398939181068) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3309863) (lf 8191246162823429537812) (lf 1335435)) (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (node (lf 12953559197) (lf 1035922480349102124) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3195229) (lf 828750302701420570) (lf 774698310208405636)) (node (lf 12416589991) (lf 100063611633688) (lf 12416589991) (lf 12416589991)) (node (lf 14161584323) (lf 8043645207327418089526) (lf 14161584323) (lf 14161584323)) (node (lf 1080994218402152620) (lf 1044923083607244808) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 126452897726475) (lf 1044931881713664038) (lf 14161207443)) (node (lf 3154468903) (lf 8412526031313100505116) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1026926274868330560) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107210014896) (lf 5903624713299868942348) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1946329101) (lf 1026919680415924276) (lf 127557308973136) (lf 1946329101)) (node (lf 169328347742228) (lf 9372026939125384740892) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 125358956118106) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 7674755338759085572108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 828750302432985110) (lf 9463472261)) (node (lf 55528357404707) (lf 119856096542810) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575599) (lf 864790089333997620) (lf 12953575599) (lf 12953575599)) (node (lf 135805324288167) (lf 5682263782215928414216) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695889) (lf 3408231) (lf 855785095008075808) (lf 1695889)) (node (lf 828759099600830600) (lf 8053653528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47833655337027) (lf 12214517814) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438291535) (lf 6494019600652427411464) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147925125) (lf 128649974185995) (lf 1044931881982099498) (lf 12147925125)) (node (lf 8781505959783715651750) (lf 105563585773596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 8634112159970596012096) (lf 62127843385361) (lf 62127843385361)) (node (lf 1728691) (lf 6272568601973985820684) (lf 1728691) (lf 1728691))) (node (node (lf 846764701413179532) (lf 1080963973643681803) (lf 1044946177378304068) (lf 846764701413179532)) (node (lf 65424633159703) (lf 8043600165833586163756) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827025) (lf 15704457322) (lf 1827025) (lf 1827025)) (node (lf 3227913) (lf 1044917586854330388) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3440961) (lf 7231871356900223533078) (lf 1237127)) (node (lf 11611185285) (lf 1026906483658555416) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 1144013269854912564) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257893) (lf 6051207670890045292552) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 3482023) (lf 8191246169420499304480) (lf 2214731785)) (node (lf 15772016811) (lf 1080983764853276696) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 981884782378696758) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994831) (lf 891813890416492552) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100066162565254) (lf 1053928081825431559) (lf 936849889374634032) (lf 100066162565254)) (node (lf 132504104607919) (lf 10469687324) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 17046683720) (lf 14698569875) (lf 14698569875)) (node (lf 139654554501302) (lf 7305649320498383061004) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 10671579287) (lf 1144019866924613639) (lf 1044957172897398858) (lf 10671579287)) (node (lf 135802505322647) (lf 981879282807144492) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913024067) (lf 128650914381910) (lf 6913024067) (lf 6913024067)) (node (lf 3358995) (lf 6125057704176870785044) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 891813891221798932) (lf 548899)) (node (lf 106113677910173) (lf 15436144742) (lf 106113677910173) (lf 106113677910173)) (node (lf 12013887643) (lf 1144008871808516140) (lf 12013887643) (lf 12013887643)) (node (lf 128108474425541) (lf 9372026978707803340900) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 3293515) (lf 7305793441184017317910) (lf 1663115)) (node (lf 12282290339) (lf 1035926877187244056) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933327044768) (lf 9371927873127721943092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129207851638955) (lf 7674539163777948139528) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422724115) (lf 3408255) (lf 127555698196516) (lf 3422724115)) (node (lf 130303739076749) (lf 774704903586414620) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053955576127045770) (lf 1053947873035092032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419363561) (lf 1044943974328483848) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14698127515) (lf 1053936877918584843) (lf 999906881764573252) (lf 14698127515)) (node (lf 12148170915) (lf 8634103132980131954716) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 128650914381896) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 1044931879968833548) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3244331) (lf 1044949472692011028) (lf 1597603)) (node (lf 6644129827) (lf 126452897726550) (lf 6644129827) (lf 6644129827)) (node (lf 1564735) (lf 1080958476622889004) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 6124949611188743929864) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 3211615) (lf 7674737332057157451802) (lf 385041)) (node (lf 15637880999) (lf 1026926274868150296) (lf 15637880999) (lf 15637880999)) (node (lf 15235342531) (lf 8855301946572114755638) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 828752500516749320) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220629) (lf 94567060045848) (lf 936849888703545382) (lf 1220629)) (node (lf 7449468967) (lf 9371756723147742019612) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 105561170034752) (lf 14027448519) (lf 14027448519)) (node (lf 9445818463007429755056) (lf 6493920523659648335884) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103914654638235) (lf 1144013270459334708) (lf 7305793463174249873470) (lf 103914654638235)) (node (lf 103916265447589) (lf 810742495758942252) (lf 103916265447589) (lf 103916265447589)) (node (lf 12913148743045081579550) (lf 14630715482) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260675) (lf 8781587004781436207116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 7674566193072293806102) (lf 10000375941)) (node (lf 55528357404677) (lf 125353386246244) (lf 55528357404677) (lf 55528357404677)) (node (lf 140200686117039) (lf 8412580087702768582708) (lf 140200686117039) (lf 140200686117039)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3391851) (lf 936849888300892192) (lf 1302663)) (node (lf 1044936280432230536) (lf 15301640216) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687899719) (lf 128655075131446) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332299202606) (lf 7674611221371986198536) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47830433718291) (lf 139647037456408) (lf 936849888971980842) (lf 47830433718291)) (node (lf 62126769446959) (lf 8633941003393546321948) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540187664) (lf 1053947873974894656) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147495) (lf 7305586270103599759372) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 1144014369366392843) (lf 1071984267817238596) (lf 4228128799)) (node (lf 11437512780695877238806) (lf 8855256905078282829868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248805025) (lf 17046683768) (lf 17248805025) (lf 17248805025)) (node (lf 3178765) (lf 7010456383720266088468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209157) (lf 3457347) (lf 8781397859094644441110) (lf 40133852209157)) (node (lf 15369281669) (lf 85769960259608) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421881) (lf 126455917625396) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925227) (lf 828744803935240200) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 3473779) (lf 1044949473497317408) (lf 5436088337)) (node (lf 26941055131685) (lf 1144039658134208536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477224663142154308) (lf 1026920778652483638) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203773452495) (lf 127555697967112) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143619768329) (lf 85771236081692) (lf 1044939578966261808) (lf 18143619768329)) (node (lf 106114751766673) (lf 128653330300956) (lf 106114751766673) (lf 106114751766673)) (node (lf 1613973) (lf 8053768264) (lf 1613973) (lf 1613973)) (node (lf 3080313) (lf 8781388846397831544844) (lf 3080313) (lf 3080313))) (node (node (lf 14966579351) (lf 1138760) (lf 14966579351) (lf 14966579351)) (node (lf 9076653869361651925142) (lf 94566053642284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 139646433427542) (lf 15772459235) (lf 15772459235)) (node (lf 3293461) (lf 7305649324896429572116) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 7305766418486741418004) (lf 1204357)) (node (lf 10805813393) (lf 16107233392) (lf 10805813393) (lf 10805813393)) (node (lf 103366039781530) (lf 8855419034664868462636) (lf 103366039781530) (lf 103366039781530)) (node (lf 130307766132901) (lf 9371999958209550696550) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9887580933094851559428) (lf 3342673) (lf 8781532967083465801750) (lf 9887580933094851559428)) (node (lf 15503646887) (lf 100060390408216) (lf 15503646887) (lf 15503646887)) (node (lf 5033730115) (lf 9371981916323250487348) (lf 5033730115) (lf 5033730115)) (node (lf 1062978719843958954) (lf 6493974564656153624584) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 3539327) (lf 7674737337554715590692) (lf 5570224147)) (node (lf 8707709976289488486540) (lf 8855211860285916020764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 12885606464) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 8191291192222633558024) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286173) (lf 98960878764039) (lf 936857586492899398) (lf 1286173)) (node (lf 12282388627) (lf 8634112140179386712092) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 139646433427528) (lf 122060489244874) (lf 122060489244874)) (node (lf 1153061708313116862) (lf 127555697999884) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 5903651740395191353366) (lf 1409359877)) (node (lf 15235063971) (lf 9060679766) (lf 15235063971) (lf 15235063971)) (node (lf 69823350956079) (lf 100067638165556) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 385055) (lf 3514795) (lf 7674593220167616217120) (lf 385055)) (node (lf 15637815461) (lf 105561169854488) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 100061330079798) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 1044925282630533128) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029701) (lf 9060286488) (lf 7674728331454972461094) (lf 29138736029701)) (node (lf 12819243183) (lf 8043600157037493141532) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8634058116775067467840) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 88521223348365) (lf 12214919222) (lf 1044943977952362558) (lf 88521223348365)) (node (lf 846777897163571364) (lf 8412526040109193527340) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070927) (lf 131956697071716) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 6272568606372032331796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 6272631657866327261206) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 1080992560946429963) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 864790092555223092) (lf 17114325175) (lf 17114325175)) (node (lf 135805189808295) (lf 7305577260705321746440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3260783) (lf 7305766425083811184672) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 983064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 1026920777310191670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090831) (lf 7231916385199915925512) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832446984211) (lf 864776894657298439) (lf 1044942877098541098) (lf 47832446984211)) (node (lf 62126769446929) (lf 85767678918684) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1144019866925072448) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596059) (lf 12886040640) (lf 8191291226307494019142) (lf 6375596059)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 17248690337) (lf 1053967664244621398) (lf 17248690337) (lf 17248690337)) (node (lf 3293453) (lf 1044919785877618708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 7674638250666331865110) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 11543085080) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744825) (lf 139650057355316) (lf 141300197744825) (lf 141300197744825)) (node (lf 1630363545428901930) (lf 7453160220494521352200) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 3375481) (lf 7674593222366639472676) (lf 11879456909)) (node (lf 1351106279510458404) (lf 1144040757645852696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 9371981917422762115126) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 7674701293364533772296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261025489527685128) (lf 94562832187399) (lf 7674737344151785357360) (lf 1261025489527685128)) (node (lf 16174817457) (lf 981870486714236956) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 1080983764853276744) (lf 52232641372183) (lf 52232641372183)) (node (lf 17181802684) (lf 1044926382410612748) (lf 17181802684) (lf 17181802684))) (node (node (lf 18144022470681) (lf 131948912115719) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288719541) (lf 125355869110316) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 9371972930014716657754) (lf 15504007363) (lf 15504007363)) (node (lf 3277079) (lf 828753600833699860) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 8781397857995132813332) (lf 286725)) (node (lf 35736342732817) (lf 1106006) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819341483) (lf 139649520484396) (lf 12819341483) (lf 12819341483)) (node (lf 1876069) (lf 8634112179761805312100) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 3408201) (lf 936849887629803542) (lf 106507)) (node (lf 56628540203047) (lf 94566053412888) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115288670369) (lf 98964100268084) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245291) (lf 5903651732698609958920) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879587985) (lf 3506553) (lf 7305703376888051138596) (lf 11879587985)) (node (lf 97318390292621) (lf 1144046255204073496) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328519692063694858) (lf 9372026953419035902006) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 11543863340) (lf 1071984266475061296) (lf 85232590831888008332066826)) (node (lf 3691421747) (lf 85769960734748) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 125352379449416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1720444884563509310) (lf 7674611223571009454092) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335431) (lf 3211559) (lf 8191237155624174780436) (lf 1335431)) (node (lf 2617548835) (lf 983051) (lf 2617548835) (lf 2617548835)) (node (lf 1548445) (lf 8855464070661142249516) (lf 1548445) (lf 1548445)) (node (lf 1044961022799544484) (lf 1144042956669255786) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 95118293049477) (lf 3391835) (lf 1044946174291296278) (lf 95118293049477)) (node (lf 12416508069) (lf 1035927976698888216) (lf 12416508069) (lf 12416508069)) (node (lf 97322144410151951708749891) (lf 864791188845625398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175177957) (lf 7453205256490795139080) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 1138695) (lf 1044928583178731558) (lf 14161191059)) (node (lf 3288719399) (lf 810733699665920028) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 131954281152576) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 1071984263790706696) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888187405) (lf 12080734260) (lf 127556906319946) (lf 18143888187405)) (node (lf 169328347856932) (lf 1053928082765594652) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 16107044950) (lf 745501) (lf 745501)) (node (lf 2105585) (lf 7674737324360576057356) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 6051252714582900473878) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1026940571136852058) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 96114251527134608588390430) (lf 8855256909476329340980) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777095) (lf 1044912088490803208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 3506533) (lf 7305703374689027883040) (lf 1187975)) (node (lf 15637881009) (lf 126450682888216) (lf 15637881009) (lf 15637881009)) (node (lf 15369543813) (lf 1080963973643829302) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 7674593206973476683784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626117) (lf 125353386082328) (lf 1071984265803972646) (lf 99516339626117)) (node (lf 12819226791) (lf 819740902141902876) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 8855464081656258527296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413228692) (lf 981884783385329718) (lf 8191246189211708604484) (lf 846764701413228692)) (node (lf 34638307680295) (lf 819749695013699628) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202699612367) (lf 15436021862) (lf 140202699612367) (lf 140202699612367)) (node (lf 3383707) (lf 7305586274501646270484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3350935) (lf 1044925283570057238) (lf 319495)) (node (lf 125905692565667) (lf 85766739034136) (lf 125905692565667) (lf 125905692565667)) (node (lf 9371810785588483047582) (lf 1035926877187407924) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266164902) (lf 8781316786604770230280) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3408241) (lf 1044942876427452448) (lf 2214731789)) (node (lf 129204227498147) (lf 1026940568519524376) (lf 129204227498147) (lf 129204227498147)) (node (lf 126457193447558) (lf 8412697182392592056374) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203907735759) (lf 8781442887394336833544) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 819742003734659206) (lf 10470121500) (lf 882806693846089776) (lf 819742003734659206)) (node (lf 132503030849709) (lf 1080949679992668188) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 15704342600) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 6272631652368769122316) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829783) (lf 1053947873035026443) (lf 1071984267951456326) (lf 10805829783)) (node (lf 105015642841239) (lf 9371810775139363586092) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778806339) (lf 1080990361923141718) (lf 6778806339) (lf 6778806339)) (node (lf 3260687) (lf 7674566191972782178324) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3293467) (lf 7305703368091958116372) (lf 548875)) (node (lf 10625612834976808796176) (lf 15301640203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819259563) (lf 1053936877918928940) (lf 12819259563) (lf 12819259563)) (node (lf 1603336999258325028) (lf 8855491123045232099428) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3195211) (lf 7231979443291280621590) (lf 1155211)) (node (lf 10847144912193109417990) (lf 12080021528) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933595545776) (lf 8634058110177997701172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962059) (lf 7010456377123196321800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 3416479) (lf 891813892295540772) (lf 1204243)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314800843) (lf 981890277923422272) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 7453376393276635529224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407194837147) (lf 981879282806915083) (lf 891820490707484740) (lf 120407194837147)) (node (lf 3691405331) (lf 8855419025868775440412) (lf 3691405331) (lf 3691405331)) (node (lf 6107521051) (lf 126451891093576) (lf 6107521051) (lf 6107521051)) (node (lf 140204310388959) (lf 7305703363693911605260) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1044943975133790228) (lf 1597579)) (node (lf 3422871587) (lf 119855827861590) (lf 3422871587) (lf 3422871587)) (node (lf 12685058221) (lf 8855491092258906521644) (lf 12685058221) (lf 12685058221)) (node (lf 61029808365607) (lf 5682227753418909384712) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 774704907479523466) (lf 3277149) (lf 7305631313796454940698) (lf 774704907479523466)) (node (lf 11879637129) (lf 1144014369366392856) (lf 11879637129) (lf 11879637129)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 8781370829800298774536) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 131950455947275) (lf 882806693175001126) (lf 12013756563)) (node (lf 4228243499) (lf 8486313007608072929308) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1035933474257289280) (lf 7449731143) (lf 7449731143)) (node (lf 8892402629997261095088) (lf 6051198665889813790732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10477894764999764770828) (lf 1080962874132037639) (lf 1071971072872398928) (lf 10477894764999764770828)) (node (lf 101716973740197) (lf 1144000075715772444) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451359) (lf 126458467762266) (lf 69825364451359) (lf 69825364451359)) (node (lf 3187075) (lf 1044946173620207628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 7010483406417541988374) (lf 10000343173)) (node (lf 55528894275619) (lf 1053967664244621323) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 5903624711100845686792) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302667) (lf 3424615) (lf 882806692772347936) (lf 1302667)) (node (lf 1044936280432230564) (lf 139646433034264) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56629748359235) (lf 119858981978166) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438291503) (lf 828755799051681800) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 810733704834072708) (lf 131950455947288) (lf 882806693443436586) (lf 810733704834072708)) (node (lf 1450033) (lf 864776896133988380) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 1035933475465379904) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 135255098540210) (lf 6493929530858903093260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302559) (lf 100064618807350) (lf 8191291225207982391364) (lf 1302559)) (node (lf 11437260579116744491030) (lf 8412535047308448284716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2105567) (lf 139653681234026) (lf 2105567) (lf 2105567)) (node (lf 3260681) (lf 8781325800401094754324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3473729) (lf 7305658333195195957270) (lf 1368199)) (node (lf 15369347237) (lf 1035913683047514136) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028256) (lf 12080300084) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175145191) (lf 6124994647185017716744) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473609) (lf 3359091) (lf 1044943975939096608) (lf 3288473609)) (node (lf 15771984035) (lf 1053967664244621336) (lf 15771984035) (lf 15771984035)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 909828288926007304) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819742003734659206) (lf 1053928081825431563) (lf 127555698294832) (lf 819742003734659206)) (node (lf 12953460909) (lf 119857237147676) (lf 12953460909) (lf 12953460909)) (node (lf 1728709) (lf 126450683002952) (lf 1728709) (lf 1728709)) (node (lf 25233924214) (lf 7453223273088327909388) (lf 25233924214) (lf 25233924214))) (node (node (lf 12819095707) (lf 1144019867529101376) (lf 1044957173300052048) (lf 12819095707)) (node (lf 135801968320663) (lf 1026915279751938092) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913024035) (lf 1144042956669141078) (lf 6913024035) (lf 6913024035)) (node (lf 3522835) (lf 6272631656766815633428) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 936849887495585812) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 15435874315) (lf 10805829789) (lf 10805829789)) (node (lf 104466222563498) (lf 8412697176895033917484) (lf 104466222563498) (lf 104466222563498)) (node (lf 128108474425509) (lf 1144039658134372452) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3342667) (lf 7674728322658879438870) (lf 1155085)) (node (lf 15503515811) (lf 1080962874132037656) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 8855464075059188760628) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071986469458690250) (lf 8191047997842755108872) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570207763) (lf 3441023) (lf 1071957877390688292) (lf 5570207763)) (node (lf 6936768500368374268044) (lf 8043555121041219354652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173398212746) (lf 1080969471201968192) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192074449) (lf 8781541966586139164680) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698143899) (lf 94567060668460) (lf 127556503666756) (lf 14698143899)) (node (lf 12148170899) (lf 8855464061865049227292) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 1144042956669141064) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708850118878) (lf 891813890684928012) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 8781587009179482718228) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 131948912230407) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 1144008871808794668) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 6272523563778688778248) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 3277151) (lf 7674584212968361459744) (lf 647185)) (node (lf 15637733513) (lf 1035933474257109016) (lf 15637733513) (lf 15637733513)) (node (lf 14161633475) (lf 864791192066850870) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 7231862342004387381256) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 29138736029715) (lf 98965106622488) (lf 999900283486847014) (lf 29138736029715)) (node (lf 7449600047) (lf 819740898920677404) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1144019866924793920) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 100060390408199) (lf 7674728344649111994430) (lf 86322065875085)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357382577569822) (lf 139652607492186) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293443) (lf 1071984264059142156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 8191075027137100775446) (lf 11074117765)) (node (lf 55528894275589) (lf 1144039658134208523) (lf 55528894275589) (lf 55528894275589)) (node (lf 140200686117023) (lf 8486367063997741006900) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3441003) (lf 999900283084193824) (lf 1433735)) (node (lf 1044936280432214152) (lf 15435874328) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687883331) (lf 131953610063926) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361574202983892762670) (lf 1044928581165465608) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 30238650343447) (lf 774704900767711239) (lf 127555698245674) (lf 30238650343447)) (node (lf 35737416605713) (lf 8855301932278463594524) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948559) (lf 9371999937318829768768) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 7674521151578461880332) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 12885426183) (lf 7674755370644922777670) (lf 6375612447)) (node (lf 11437512784544503480342) (lf 819749698234925100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2105553) (lf 1026940568519524438) (lf 2105553) (lf 2105553)) (node (lf 3195149) (lf 7305604288900155785236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 6494019608349008805910) (lf 40133852274697)) (node (lf 99517413499013) (lf 810742494416699416) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 128654940913716) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 3506547) (lf 1071984265401319456) (lf 5436219409)) (node (lf 26941055131661) (lf 1053968763756265496) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477220814650114056) (lf 9371972910223507357750) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203773452463) (lf 1071957875511640072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 1144000076319801372) (lf 7305793455477668479024) (lf 18143619751945)) (node (lf 132504104607917) (lf 131951865233436) (lf 132504104607917) (lf 132504104607917)) (node (lf 14094467220) (lf 1026940568519524424) (lf 14094467220) (lf 14094467220)) (node (lf 2105581) (lf 6272640659568023879692) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 119856096297032) (lf 14966841503) (lf 14966841503)) (node (lf 9076626847213796245654) (lf 1144008871808401452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 8486529214475047567450) (lf 15369789635) (lf 15369789635)) (node (lf 3162391) (lf 7453223277486374420500) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 7674701299961603538964) (lf 1335429)) (node (lf 12953329821) (lf 16107044875) (lf 12953329821) (lf 12953329821)) (node (lf 104465551409306) (lf 981879284820557868) (lf 104465551409306) (lf 104465551409306)) (node (lf 128108474179749) (lf 1080990362460094566) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887652990688889487364) (lf 3359063) (lf 7674737329858134196246) (lf 9887652990688889487364)) (node (lf 127005875298467) (lf 12214255640) (lf 127005875298467) (lf 127005875298467)) (node (lf 5570601027) (lf 1053941276905127988) (lf 5570601027) (lf 5570601027)) (node (lf 1071985919098699946) (lf 828750301493461000) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 82814444134824463330082835) (lf 9059893259) (lf 1044943976207532068) (lf 82814444134824463330082835)) (node (lf 8707709974640019669132) (lf 774704905868115996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 119859653066816) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 1044949471886704648) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236565) (lf 98965106786356) (lf 999907981276201030) (lf 18143888236565)) (node (lf 1466531) (lf 8855473069064303984668) (lf 1466531) (lf 1466531)) (node (lf 122060489244826) (lf 14630469718) (lf 122060489244826) (lf 122060489244826)) (node (lf 1148553160883421374) (lf 1071957875780075532) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 828747003898052630) (lf 2483101701)) (node (lf 11476983971) (lf 139647037456470) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956063) (lf 819754093999734836) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407277777123) (lf 7305541231908302716936) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647199) (lf 3375461) (lf 1044926383752790048) (lf 647199)) (node (lf 12416491657) (lf 1144019866924613656) (lf 12416491657) (lf 12416491657)) (node (lf 55530236715075) (lf 981884780365283382) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574799) (lf 8781388844198808289288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182728842672787832836) (lf 196615) (lf 8191237165519779430438) (lf 10182728842672787832836)) (node (lf 16040468655) (lf 8412535038512355262492) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 103914654638229) (lf 12214255627) (lf 1044949475510583358) (lf 103914654638229)) (node (lf 846777897163571348) (lf 8855247897879028072492) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 17114587355) (lf 15301804132) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 11611185315) (lf 1144042956669141003) (lf 11611185315) (lf 11611185315)) (node (lf 17114325167) (lf 9371810779537410097204) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 7453151213295266594824) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 3285391) (lf 1044939577892519968) (lf 1695919)) (node (lf 10994736873683535806474) (lf 17046683672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 98531217821735768159698950) (lf 1035927976699150390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090799) (lf 7305703361494888349704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 864776894657298443) (lf 7674737340853250474026) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 981870486714122268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 704584) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 828750301761896460) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112407) (lf 105562176667712) (lf 1044949476047454278) (lf 4228112407)) (node (lf 135802505339063) (lf 8043645201829859950636) (lf 135802505339063) (lf 135802505339063)) (node (lf 140752388227232) (lf 1080989262411497558) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326221) (lf 6493974571253223391252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277830) (lf 3227975) (lf 1044931880639922198) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 1026915279751708696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 981883680853770292) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 7674521149379438624776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 3408249) (lf 828755800930730020) (lf 14026940557)) (node (lf 1351106279510458380) (lf 1080992560946429976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829174300739) (lf 8855491097756464660534) (lf 58829174300739) (lf 58829174300739)) (node (lf 9372026984762365821102) (lf 1044939576281907208) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1261025489527668744) (lf 94567060275244) (lf 1044943977012838448) (lf 1261025489527668744)) (node (lf 16174686353) (lf 1026906483659030556) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 119854821228616) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 6494019602851450667020) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 131948912115723) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416639157) (lf 126455380754476) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 8855473103149164445786) (lf 15504007331) (lf 15504007331)) (node (lf 3293463) (lf 7231871355800711905300) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 6494019607249497178132) (lf 548869)) (node (lf 35736342700049) (lf 14630469639) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819341467) (lf 981879282807259180) (lf 12819341467) (lf 12819341467)) (node (lf 55531981545509) (lf 8855473108646722584676) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 221195) (lf 3457353) (lf 999900282413105174) (lf 221195)) (node (lf 10846928735012479320070) (lf 1144008871808172056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 1144013269855027252) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307900334283) (lf 6051225685288554807304) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14027071633) (lf 3539321) (lf 1044931881579446308) (lf 14027071633)) (node (lf 130304007577771) (lf 139646433427480) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291233317385788735498) (lf 1144014369366933558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713616) (lf 8191237149027105013768) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10404368998033136959498) (lf 94567060389932) (lf 891817192172601406) (lf 10404368998033136959498)) (node (lf 3557187619) (lf 8412697168098940895260) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 1144039658134208584) (lf 1794139) (lf 1794139)) (node (lf 1720444884026638398) (lf 1044928581433901068) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597575) (lf 3227943) (lf 7453376399873705295892) (lf 1597575)) (node (lf 2885984291) (lf 1138808) (lf 2885984291) (lf 2885984291)) (node (lf 12953559221) (lf 9371972904725949218860) (lf 12953559221) (lf 12953559221)) (node (lf 1062975421309026468) (lf 1144046255204139120) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 1044949472826228758) (lf 6346382602072256233604)) (node (lf 11208532105) (lf 1053942375476805656) (lf 11208532105) (lf 11208532105)) (node (lf 13356277955) (lf 105565330604086) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 7674566185375712411656) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1105931) (lf 7305703377987562766374) (lf 10403111059)) (node (lf 4228259887) (lf 98966515908636) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 12885884992) (lf 6375989323) (lf 6375989323)) (node (lf 141303419117745) (lf 5534689831825006821388) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214830101) (lf 98965106901044) (lf 1071967774337515594) (lf 2214830101)) (node (lf 169328347856916) (lf 9371999917527620468764) (lf 169328347856916) (lf 169328347856916)) (node (lf 23354621980) (lf 983126) (lf 23354621980) (lf 23354621980)) (node (lf 17248952513) (lf 1044943974596919308) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 6125039690877872898070) (lf 2483200005)) (node (lf 1351717) (lf 1080983764853276683) (lf 1351717) (lf 1351717)) (node (lf 11732696719070564040734) (lf 819754096281436212) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407277777063) (lf 8781280757807751200776) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 3539301) (lf 7674638256163890004000) (lf 1302673)) (node (lf 15637815433) (lf 128649974579224) (lf 15637815433) (lf 15637815433)) (node (lf 125357547602052) (lf 100063611781174) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324303) (lf 8191102041038283653128) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312389) (lf 126452897726488) (lf 828759099868315690) (lf 10537312389)) (node (lf 16040452263) (lf 9371765730346996776988) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1026926276210622528) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228684) (lf 1026920777309929483) (lf 1044943978355015748) (lf 846764701413228684)) (node (lf 30239992635415) (lf 100067101294636) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612319) (lf 139653412798566) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3375425) (lf 8781388851895389683734) (lf 581639)) (node (lf 125906229436579) (lf 10469212184) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1080962874132201524) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3441009) (lf 8781532972581023940640) (lf 3288473613)) (node (lf 15772000427) (lf 1035947767908483096) (lf 15772000427) (lf 15772000427)) (node (lf 126457663250566) (lf 8634058111277509328950) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203907735727) (lf 855785093397463048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86871553228934) (lf 85770967367708) (lf 891813893100847152) (lf 86871553228934)) (node (lf 12953460911) (lf 85769960620060) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 16107044936) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 6493992581253686394892) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819112095) (lf 1080969471201902599) (lf 8191291228506517274698) (lf 12819112095)) (node (lf 105015642742935) (lf 11543314476) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806307) (lf 1144040757645852758) (lf 6778806307) (lf 6778806307)) (node (lf 3293455) (lf 8191075026037589147668) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 1044931880505704468) (lf 286739)) (node (lf 10625612834976808763408) (lf 15301959780) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819259547) (lf 1080958476085805100) (lf 12819259547) (lf 12819259547)) (node (lf 1603336999258325028) (lf 1053967665184194660) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3244363) (lf 7305766419586253045782) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 98961818288152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545760) (lf 8855419039062914973748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962027) (lf 7305604282303086018568) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 3359103) (lf 909828290805055524) (lf 1543675923)) (node (lf 97318390243469) (lf 774704902646890524) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 1026926274868215872) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107217) (lf 7674737322161552801800) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537361555) (lf 981879286095626284) (lf 909834889216999492) (lf 10537361555)) (node (lf 12282405043) (lf 981870488727535644) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1144040757645852744) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 7453277316283856453644) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335443) (lf 3162411) (lf 8781541973183208931348) (lf 1335443)) (node (lf 6644097059) (lf 125353386082390) (lf 6644097059) (lf 6644097059)) (node (lf 12685058205) (lf 1053936878858616876) (lf 12685058205) (lf 12685058205)) (node (lf 56631493189671) (lf 5903588682303826657288) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 774704907278172292) (lf 3342685) (lf 1044931880908357658) (lf 774704907278172292)) (node (lf 15637815463) (lf 105557948629016) (lf 15637815463) (lf 15637815463)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 9060679691) (lf 891813892429758502) (lf 14161240211)) (node (lf 7449468971) (lf 8855247889082935050268) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1053947873035206720) (lf 7449862223) (lf 7449862223)) (node (lf 9445818464107209818288) (lf 6124985642184786214924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88521223397525) (lf 1080962874132037643) (lf 127558248497246) (lf 88521223397525)) (node (lf 101716973740181) (lf 6715425585324827770924) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 128657491050586) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 7231844335302459260950) (lf 11074084997)) (node (lf 29140078338053) (lf 1080989262411497479) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 864790090273521716) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3457383) (lf 891813892027105312) (lf 1433739)) (node (lf 1044931881714614408) (lf 704536) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47834058006599) (lf 125356540198966) (lf 47834058006599) (lf 47834058006599)) (node (lf 110621361578709332567834670) (lf 7231889363602151653384) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 131948911722507) (lf 891813892698193962) (lf 1237015)) (node (lf 35737416622125) (lf 8412580074508629049372) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540187664) (lf 9371981922920320254016) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 828744804203675660) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 1144014369366392839) (lf 1044949475913236548) (lf 2214846491)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826977) (lf 16107110512) (lf 1826977) (lf 1826977)) (node (lf 3293449) (lf 6493947549655459119124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7674593214670058078230) (lf 1630343)) (node (lf 12148056197) (lf 1053928081825431576) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047604256) (lf 119858847760436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175145189) (lf 6272568599774962565128) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957257) (lf 3391859) (lf 8781541979780278698016) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 1080989262411497496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 8634103147273783115830) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 936849886690279432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619768341) (lf 1080949679992307723) (lf 1071957878195994672) (lf 18143619768341)) (node (lf 11879686289) (lf 125354795368476) (lf 11879686289) (lf 11879686289)) (node (lf 1728661) (lf 128649974693960) (lf 1728661) (lf 1728661)) (node (lf 25233924214) (lf 7674584201973245181964) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966579355) (lf 589831) (lf 1071984268622544976) (lf 14966579355)) (node (lf 7010591510958326464662) (lf 1035922479140896812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 131949449314390) (lf 7181459523) (lf 7181459523)) (node (lf 3195157) (lf 6493992585651732906004) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 127555698065428) (lf 1106053)) (node (lf 12953329823) (lf 15704342539) (lf 12953329823) (lf 12953329823)) (node (lf 104466222563482) (lf 8486484153190006341676) (lf 104466222563482) (lf 104466222563482)) (node (lf 125909316706469) (lf 8855491124144743727206) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 24740957921293) (lf 3178833) (lf 8191237156723686408214) (lf 24740957921293)) (node (lf 12282355879) (lf 98964099989528) (lf 12282355879) (lf 12282355879)) (node (lf 1597507) (lf 9371972909123995729972) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690218) (lf 6051252706886319079432) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 3473791) (lf 7305793448880598712356) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 8486276978811053899804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173196812426) (lf 105561169920064) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192074417) (lf 7674755336560062316552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698111123) (lf 94567329103916) (lf 1071964475802632260) (lf 14698111123)) (node (lf 1499315) (lf 1026906485001322524) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 131949449314376) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708850118846) (lf 909828289194442764) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1044957169273520148) (lf 1089541)) (node (lf 11476967587) (lf 131950455947350) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211743) (lf 7084369478396991160372) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 6493884492663606050824) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 3318163) (lf 7231871362397781671968) (lf 385035)) (node (lf 12416589989) (lf 1053947873035026456) (lf 12416589989) (lf 12416589989)) (node (lf 15235375299) (lf 9371810780636921724982) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 7305649318299359805448) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004465171) (lf 100064618266648) (lf 127555698212902) (lf 29139004465171)) (node (lf 11879702699) (lf 100066027552796) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8412697187890150195264) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 103914386186389) (lf 100060390408203) (lf 1044942878440718398) (lf 103914386186389)) (node (lf 101716973625493) (lf 810742496698466348) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913288357382309134366) (lf 126459138850916) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3318163) (lf 5682272796012252938260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 1044923084546768918) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 126452897874022) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 8633941016587685855284) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941351) (lf 7010429355525432049672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3457387) (lf 127555698163744) (lf 1695879)) (node (lf 1400875) (lf 15704342552) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 12214796342) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090855) (lf 828759097586614280) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47830836387863) (lf 774704900767711243) (lf 1071957877793341482) (lf 47830836387863)) (node (lf 62126769446957) (lf 9371810766343270563868) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948497) (lf 1080969471739166784) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 1044917586317459468) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 12886007872) (lf 8191264204709729747014) (lf 2080595991)) (node (lf 105015777091763) (lf 9371765739143089799212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712289) (lf 1053962166686400598) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 828759098526138390) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 819749693805658136) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 131953475846196) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098570) (lf 7231799291609604079624) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940489) (lf 3539315) (lf 828753601907441700) (lf 9731940489)) (node (lf 24741897609229) (lf 1080990361923141656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1477224663142154248) (lf 8855473083357955145782) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762366017742) (lf 7231979435594699227144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261025489527685140) (lf 810742494416699403) (lf 7674728336952530599984) (lf 1261025489527685140)) (node (lf 132503030833297) (lf 10469965852) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 1035947767908483144) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105533) (lf 6494001588452941152268) (lf 2105533) (lf 2105533))) (node (node (lf 8191210140627843104918) (lf 125353654517832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076653869361651826838) (lf 11543429164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 8634103167064992415834) (lf 15369789603) (lf 15369789603)) (node (lf 3211543) (lf 7674584206371291693076) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 8191210134026410508308) (lf 1597573)) (node (lf 12953329809) (lf 16107266160) (lf 12953329809) (lf 12953329809)) (node (lf 1581245) (lf 9371927868729675431980) (lf 1581245) (lf 1581245)) (node (lf 130307497435301) (lf 1144040757646000230) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887652997286160605194) (lf 3408215) (lf 8191246163922941165590) (lf 9887652997286160605194)) (node (lf 127005875364007) (lf 100061329932312) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033746499) (lf 1080962874669400116) (lf 5033746499) (lf 5033746499)) (node (lf 16175177963) (lf 7010483398720960593928) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 100064618266635) (lf 8781541981979301953572) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9371720694350722990108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 125357211287616) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 8781587002582412951560) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236557) (lf 12080021511) (lf 127556637884486) (lf 18143888236557)) (node (lf 1466515) (lf 1035913684256079900) (lf 1466515) (lf 1466515)) (node (lf 122060489179290) (lf 15301640278) (lf 122060489179290) (lf 122060489179290)) (node (lf 17249067249) (lf 7305766414088694906892) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7305604289999667413014) (lf 4630585349)) (node (lf 12013854883) (lf 139646433148939) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672815) (lf 8043600170231632674868) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608643271) (lf 7453115184498247565320) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 3391845) (lf 7305676353091263610912) (lf 647215)) (node (lf 15637880997) (lf 589848) (lf 15637880997) (lf 15637880997)) (node (lf 55530236715013) (lf 1026920777310076982) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826572574767) (lf 828753600028393480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182836931262867980292) (lf 1105944) (lf 7674737338654227218470) (lf 10182836931262867980292)) (node (lf 11745452199) (lf 8486322014807327686684) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 981890279936835648) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914654638221) (lf 12214951990) (lf 1071984267414585406) (lf 103914654638221)) (node (lf 846776247694688404) (lf 810742498980167724) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967070879) (lf 139653278580836) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3244351) (lf 828752501456273430) (lf 1105927)) (node (lf 12148056227) (lf 1144046255808168048) (lf 12148056227) (lf 12148056227)) (node (lf 17114325151) (lf 12080185396) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 7674512142180183867400) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 3309935) (lf 7305793446681575456800) (lf 7600842271574581133446)) (node (lf 10994736874783047434250) (lf 125351037157400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127007486173379) (lf 1080963973643943990) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203907735783) (lf 7674638242969750470664) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517438318590189256710) (lf 85766739034123) (lf 1044943976610185258) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 1026906483658915868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151171) (lf 14630469704) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 981890281211904064) (lf 8781587036667273412678) (lf 6375596055)) (node (lf 101717107859607) (lf 8633941012189639344172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 125352379449430) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 828750302298767380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9731907717) (lf 3260743) (lf 855785094336987158) (lf 9731907717)) (node (lf 1368103) (lf 1035922479140667416) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1026919677798563892) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355938164155175485482) (lf 8191029983444245594120) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715081) (lf 3424633) (lf 7305676355290286866468) (lf 10805715081)) (node (lf 1351104630041640972) (lf 128650914381848) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 1053942376416755766) (lf 58829979639883) (lf 58829979639883)) (node (lf 9372026984762097385646) (lf 8781505937789120135176) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 94562832187403) (lf 8781541988576371720240) (lf 1269787)) (node (lf 132504104607889) (lf 1035913683047989276) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 1035953265466703944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342749209) (lf 131950724382792) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526455) (lf 128654404042796) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 8855491117547673960538) (lf 15772442819) (lf 15772442819)) (node (lf 3408153) (lf 7305658332095684329492) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p40353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a8a054c08d01f202a29aac61d098d4afe04692bea60b4c1422344e980de13a242fc7f910bd4d4e2118418a6a31b64979c79f0f35218e0838558904f22dc4314493904e23e442f448b89261ddc245489590ca2252402c909100920ae00a92f310554d3e087816f02b94d3604781ef26854b9697282dea697014490a484386861c02060c0c10e0a210a9a4c2f901ce49fa144c06505111f963f280c0a68f012c07b92a6a68b042429980dea68704249a0c53501bd4b1e963809ca67f0d9c06f533d86d2037a2a7c7050a9d4cee07e81caa673022496e533790f21f1a99ac66d0ab121ee403887aa667066c110533180da1934273532f8e0615623f0c0c1111a1f8298ac49f26294ab695680c0a5030cac940532d90f62236485888ca653024419b80de8fbf018406087df12121f1c03d8005261d0dde1bb80dea55f0304957815e90fb172c39947e381821f7c3f1890911f21f1c43e932909b114660498518a65701b419c80dea64f07640439326a653001c03d4515812614ec28a529587924a52993c117264b0f2496e532380720272990c7cb10654c7628e8061093e4c7298fc061263b13bc26d528ba51603023f4c7e901814c6e3bf8446a63303043ef89090f8e01ea98bc06102e6057a98ac6750a0d4c4e3ef80c09087210c1b0531186f61242987d28305114c1698280c0a61b05242ba48ef921a23bc39f530b876e0532984c061261101f6030807ca61300f403b530782e603ac1929294a577018493d529580c24aec45b882b050e003c0029294a57701843e787fd25754ab6956828ca60b1f94430c8dd10c14a6e00a80c125361eba981c8b7106d4c0619e8700a5ff01ac0f9816690ef23e443b52fd823e4b9a441c86511054b1e96380c0a5f71f84060529d81824a740c1521f8182154c90f87dea5f30cf439452f7a5ea11c2104d2df04110b6604482d8a5a720dc45b87da861f023407d830f25a54bd647f886a8f6f1edc44d52f3916e1ed294bd2970419229648688a491ff240447f47e78fce030248cc8a31176246291cc16f074d20be417923906b94bc615183f0a5df49c41d252ed843a1242474c0f911d1243e488890f24e94bae60e85ab18214ba629b80dea55303dc95452e780d607c41ed8164a5cb030494d8830a5c7242441752e191f2209a96fc8170f9723e43e552d780ca4b5a96ec06301824abc0b052dba4e21dba96cc04d24454b5e01d80768fab242c3ea527da4fa0d7a055c08d01551f163e2890f0f094b5690188bca5a7015405352c18112019411592c105b62094968c90b10614ab69568826a59f087424a52cd811a0154055c0fd01554b2e03292c0a593024c28a52c78fbe24243e952a9811a012c0534823809601340e447bb812614c428a47b781821eec3f447ad904620ac3d687b70f8e220495452c58fc60302954d2a900f54b0e47c887ca58308ac14452bf85e202aa95ec49f0af6137295dc0770006057295cc09906ba4ade3ea92b592162112959c093256314c406f52aba55603023fcc8f90ff14abe3fc92ad91f21f8a955c7e5245e0572425c7b710954aa600384daa54f023405548e9811a06ec47447f592121fd2952c063007a03ac0b9927b80ee030493d87c69017237440552a3811a02a2948d29110454a860eb815ca53f242441148079216201a43cc90910f14a76403929b92161f8294cc81304154a2e94587e6a52f030493d88128ff71fec46e8828a52b057403b92938fea4a4648487c6a51f2054946c90b0fdd489e0499226a5170a1c944c7b710554a1e10e85dca50b244c469c90d11a54a0e41580c10f6e1f9a940c22b050d49fe1ae927d8182210e421927b92121f7a474c053014d1efe3df88e8a4f314fc2e452058ea2481242ec79f0dbe1e5a3e1c7c310b949be937890ea4ef1d4c3b652758ea21e12939c771074e49c647e884f921a213a3dec8ff0f7a21ac235526f8f8a23ec3b8526d869a11aa935c75f09a615fa934c38f0779499e09983a6a4cb1d443b852638eba1e1242cc91110b12146428846d0f7a21aa930c90f1222213292fc385074d49760ac83d091e323c439f525b8b82494a401c15902ed1f063e08802a4b31ef442d83d0913b244444e5257882e10641ce82eea4ab2404428525386fe0dac06f525184860d0c177524f82b21602926c35b040e11c2925c33f05dd21d6260801510ea24243d552498f021c1c487891111c5491e3ae8439079d491620b841b012208dc1a082eea487113c20b52418762048c0a65219895e486291fc0930a7212bc28c523d8802109c1dd523b904648e64848842a46f108c20d52358f4648ce214877a89c301bc270523190fe48be46e87fa8c7f18fc324874ca45b10841c883baa457034406b8034847308e411d874ca45301bc29c84e0a44f14ec28c52258a86037a911c0ff010301a404048b1921222c2910c1050701487e4848896a43b1d94338521b867a1bfa90cc0930a7214422edc5db0ef5485e3d4877aa427024c254921289c701bc25384e2a42b01a40818080a42714c428852118a661382907c27b04ce00d2906c4310ef5482e215877aa4131dbc305920791fa22fe48688bea40b1dbc3c188fb2407244448752018eaa1dc2097c12f033147fe3ab8770a3fb15942b38034a3f71dc439b83a4a3f30d5c38551f7847a0cfc15051f586ae0bea8f9c4d309e5) (ReplayFast.packedGroup 6 0xe441df54198f4e0dec39554178f4a1deaa0ac38508720f42464c4270ef520e64648838a8270b9c91b467b8d6219eaa08c5f30d29503e10e848ea81b1e9c1bd8494a81723f43b854098bee17d401a54078ac6166aa02c7430b350dde04580890cf50d961b28376a807108c3bd5401a7e617729ffc79b27fb1b9c37280df27e6155c2ee53fb8dce037a9fcc77127ef4bd423653f5884a1dea9f9c21b042a037a9f8c1f90bb94fbe0a483bea7db0d5c17e53eb8b7a4fa62b193e7832616729f2c84105fd4f8e1738696a7c30b9c20a53df846e0bba9eec08b01124f4a9edc8ff11a94f661b6848ca7af1e4420b53d58a6a155c06f53d38bc619f29e8c06511024b0c94493cfa58a002c14453cd894e138299bc05725453bfe26d933700f53b6677f8ed9066a3b929e5c1e9020e4d02918c0630af623cc9188160a793069404c53c78bf21a529e2c32708d24f0e3f3882708853bfe19483271dfd4f0699b8078a77f14dc37d4165824e05929dec08f0b8216f406f802303314eee2ca812ea7731d3411c80350bea09f20aec1dd079205729dbc4a726ed4de63509378a76b03742ac535b80ae4a9a945c08700ca0cc40ec928aa3cf18049ad51d7a3ae148429591d4a3af479c28f91d68c9f193c32a874ca767158c2d053b18e220e029d7c33b07014eb60f38220a75712cc258874ca53b0224196929ca5cb022419692e4a5234a4414444898792043c94087fb02b9120e24484830ef54ea63728794a74f089498493a5a5220a1a9d1c38f07754e8629f84e89f5f148c7d7539f8f8e1484445539d894e48429cdc06b03e2037a9ccc053254d4e5e23f877aa617016408f930aa72b005c95153938be618829c8c69f271f1b6434c538988ca10949c447278e4e1c843bd538d8b0e061a0c1c11703054e2e0ec8182a7130e5c20d538788621a9c18e5385889a037a9c1c33b03ea4d0a912c1f524494e0637f86fd0bf21a6a9bfc6db01bd4df601884e0a6d3026c3ea88149157150c9b444a5894a22aa912c34924494dee29f84e6a6f317cc34d52dfa5be082a9bbc53f09c14da63c99368a6eb0e94427886908d54dce9b880f90ab14dc6391871d0ef54dbe2d085c888f711ec3bd536386464d8c41b536d8066131a9b1d3630f8d4dae2bd8160a533222c94c536986921bfa9b3c02f04f94d8e11593628fb703b4191808905ea00e43ed53658f9601ea9b1d2e305bd4d3e0cd813ca69317643bd47ef906e00ec3f7534591522132993c1f10633047c0b6431586321de418a5323912e153298fc7930692119298bc0f9254d4c563e58076a627129c263491180a602ba417c2f5064602244888005105d4c3e351831aa60f02241798227105d4b1e9498076a58321bc23644ab895a12ac3a6478b86921e2c23252bf90b2213295ec3252573039c02182f9122102a602980a887ef4b8414343ef87de1d141fb52ada57e0d7a952c3c304564a0441292d105bd20be191882e9223021495c490d810a4d22485c085258d2426032930e9203019495647ad80ce1eb247cc1d1254923de045931491eb0cc499348f38a4e4af2478c1d1269d23b6037934491d7074498b48e183a24c1a46fc51f263d2376042932291af0cac960407b80c201ea03bc06100ed01e603080788307021c0c1428780ca0a1a04ec08501390b7604482dc85b7022416d4185810e06120c3c087030d136e03384da8133021404c45038116140a26cc06709b1137603384dc85170194145428f80ca0a3a146c06505190586031816082bf018c0af415d80c60572280c08b0a01141604585048137021404d409f810a027a16fc08905bd141e0458506919b240447848c192022332450c9011141216e480885a9003240440048bb9202230241dc90d1075204648688108f6323e43d8481f91f2207a3f8c8f90fe1222e48493128f5724243d548719212222a08ec871023921be438886e90af21c442b484190e22102451c8bb1145222645d8888894b23ac25248d191d6235a467c8eb119d221e4758886918723ac46148a9922222a23dcc9110f71232648888d090e72444464486590ca21ca45cc86511c122de43288b89137219444d48b5916e237a410c8b710411fb646e87ec915f237445a481991ba20623f5c90b0fd51ebe48587ae903b242c40e473f91ee1cfa456c8f50e7d22ae479873e915323b439f45a79152169a439c8af0b4d1fb645685a68fd722ac2d344a590e6129208ec7ed02391ee63f5811c802b1ee400a47b58f6a00523d9c7b300291ec63d880148f5f1ebc00a47ab8f560052104c0eb00c20822940c06525014a8608b806325414d760e7935ca66314cc998525181224942925c0912495490602c9240a42301bc908451181261442057c08d015d144e04985128a2f024c28b42a180da0a82177c09105dd05ae035816a82db01ac0b640a7811a029a056c08d015905a6035816882cf01ac0b3412f811e04ba0ccc08f0331139603784e489cf01bc2735229895e48a28fbc051244506ee03691f6815306ec05453618f421dea3f7c7c912161fbc09e535f8bea12e2104c20900ed4d760438111033a060a9adc5ff00694d6617f8853107f23ac41f52d780a64a8a41bc0ed25ad059603581e502c920c6094841c8fb70b6c4188837121622dc42287db06ba02642339332905f20bc16f52b5a56a20c29abc04b01ee)) (q (ReplayFast.packedGroup 6 0x4a52ad7c7a72a0956b63c989528ccb213c1d546618cca1d0433055aba32a13b48cf55a9a3364e5627691908383070405350ad818a4e527adcf5b215a068c7af4f5b834a06747ad55a78e7a1cdc2bf55a582e6437aad1c06f00d641440b88fe2ab4354243b9559f8ea21e02acec06d00de01a4761833306623c543c98ef8ab3719c416282bf0c563b6c75a9599844a54d2acbc027002e1a9426355418eca55023f0c7e10a0156562278796ab271decac8c3b5084a0532ac3c0d7004e561aa4fc1d7293d563e06a80d308e61192ac6c84f0749284e50284d31425562e2f08608ab13186426355878d3e144aac2c929255d560e19983251dea1c5c76b5581aad63baaabfc0691de555f60348e629dff004c0028efeaaf701ac0348e80aaf342840b990ecaaef01a475555758d4a1882ab9c4f1212555c60348ee8aadf01bcab784ef09e24082ab7c06f00d2396c2758e58aabf01ac034955eaadb131c2ba415182aa054494d556b89de13c48c6556989de3c82ab3c6a90ef50a1698487c7050a222a9bac38526e9559621983f8aac71d6435b9248aabf5574aaf8e5500d601a4ab0c16f1ce5557e035955d00d23a72aaed55d02e605d47df555d9fbe05c4825555b851e1fec0b055599cfa05bc72f555782e24212aaac17321a93f9e0b881731fcd554e03580691cfe3aa40b78e60aaa355343c2554f8872498caa6c46b2a9721bc48d5549884a064c0e25547909e0e9aaa2c34d059d43761e490dcaa8705cc0ba8fc6aa8301bc03686df0cc954fe210877aaa7b113ca9dc41f0921251e036806b08b60e5c1fc493b928e24ec2698940aa7301bc03695378be2198a43fc7cd10fe13bc26c800700f154d61928908aa671eb414455318e8e1d2c122552f85de54b61cb952b8846105aa94c1eb02cd2266112888f86660a2243bc54d26ca2262025c04b01ee0202260c51d0a02130443b888eaa4f150427455258bf21a729d4c79f2751548e06580c90f261c02a90c4a90a21224e3b3879685b7010c197822705ee1ec441982da8a07140c36888b51125547e2c78186a637078419a931aa8d30c8ca34551d83ae045c0b0551b80c6077c3f35519896e1d32a8bc0c5018612a402d80348e630cac147472d8e5a1dd439848d78c62022c33a822b12120a2446b882d06b222e43685515898a016431353f7a7ee1dcaa89c53d0d1a12dc28955118eaa3692a87c3ff091d54360b383f8a883107ca20550b80d6059c01480deaa1323f445f8608aa0f178c2f48db6aa0b107c3bd55038dbe54063b28794a4671ea491954ff8e760ea2a7ec5e30c1152e63b3845129714bb63bc877525d953ee0f39464a9f319dc9428780a7331de40e39399038950a635885e3285219daa7bc39502860efaa7ac141039553ce35785e90ced53c621c846ca9df015c05754eda32e3bd427691a0a9d7178c3059425a84a231aa74c08d01221aa413b831ca9cf09a418a5291a52201eaa72c89d0b0121763b2885ca9c710cc3cb54e185f23dfaa6fc093011e167aa6ec159210d536e4b28a4b141153669018782a9af1ab43cd538f8d3e4e3aa6ac6a50ef5534e34d869d0d3e1bfaa68c6d70e553f467ef8fd1033e3cd2504c5a51411533e3ab9208a99b182ca65c8c310a553261368314a98f10a4046809106ea52d2a62c38502720e9aa61c08d011e0722a5ec42b011a023ca5e46d38a521b4c45a87e6a983178c30554bf8126023c2de859ea97b08740e354bb8ec64972525c093011e4eca4b9c9730b4a292aa5cc7a30f3118f631e874ca96f1efc38354b58d4e0c6a9c7c09301224e3aa59c7572965496692c8914a96352c41e854b387a21dc4a58c7c3120d4afe1d392bf07a152be046808f038d52b64668914a86f10a4a1b54ab8e6a1ce42bf42418482090c3a654a98e9a090c20d54a781120c8c3f354a5815610c4951532d8a4a127c26e932d0a0d528e03282250f555286294849f0c621372a4fc117255d527604585271115526e19881e12589526607380f11c5d525e1128256a92b1d643c15493820a52460f380dea91f1674909548d820a522e0f480dea02340542789010a913150427354878a661562a42c48508f245c2a41c8ff23f552060278080921f243c47d547f8bc64822a3ec61128f7481c3b754798bc6183aa3bd46501be023c20d54758e1251ce3df8902a7834fdc8ff4fb3a78213627d7c89500290f5608380f91e7d0f361e6873707a93eae7d78fb30a523eaaa38c2f305b151be01c809aa8db163c280546985ea51a2a35c323064a3dd27d7c51d1f5d51a604c92d305b1060e0eb8182a8cf010c95b546581220d0406f5463821e045c79454618f5e1f22957c063255d4c8699082d8a8bf0bd4a2ec22b05b1516e02e8034a8b31e843ca54578bf651563b4874ca8a7032c06487930df94ad6191835d256a0b62a28c323044e0bcc16d52b785f2027495b835ea89f07ac093816ca85714e4a15544d871e10bc1de544b8cf2512621982d70829511e2079388a88b0c4407d92a6a8871de40e285cf0b3951062248397082950fe2a1921aa87b1784305543b8c6e50e643988bca86f0db424a543584d20eeaa19c6b10f0550c61a08464a85f16ec289542d8d3e1deaa15c4af09d150a630488bb11a9509e3528732a84b215c1d254238722106aa10c5ab0b21507e2b18574a83b021404493eca837) (q (ReplayFast.packedGroup 6 0x77c2bd8929145703b4192888b255e1f1c001807694471c9c2ac49ed8046005c2168431029927a6115890893bb0cac96549d181ae0314acb8558939b0c940e8805f079211a41438921250527164879264837b008c00b83b5037a05324e0c0c5002e529405589bb8d4e1dea4bac325044a0be44ba41c1818a005c0e049759216027426887d725c20a2249ac75725b6497a251ca3713ba0d5c4c34117894601a449a81170b96175c7788ea91e4201a44ba82c51dc125d603580691cfe074406b80c501e225d42ac89b38e3a57024bac06900da3b1c192806f1e22035c06280170ab24dc438a83b5294a3c8c2018e430a5a18c424ec3c3010a240208bc935094601a424e81171e3613ac2b98f06822f128c49a849d0b9e173408b84eb00d256ecadf89751286000428f80c500d601a400b85731e1239dc75081d101e625c476788d72b361aa430d92a71d6a010c71d48d7865601a446b497580d601a44a185731e1239dc75081d101e61f4e28f806900be25c476780890656222c3e989752b36235e38695870e3e3c2c78188d71db525d60628069002e1aa430d92a71d6a38ec17b809c92e30354034802512e20bbc34f86a10d16566c0458f0292e31aa4353830d2b36021471d49438ef60b6e01180172b21045e2e684a3126a01a401180171dde564c24e893500d2128c77785731e0a12640358e7d00da3b1406b80c500be009c00b89430b0e16f44b88149076e4a8c75c8e410092089404289751e2e165c2898e930ce61a0c34581171e3e0b6c7694975810a126402f8525127e281428081531f5d25c63bc806b00d239f40118017029a24fc5118a051456056493289bb11f6480c93a8433128f064c1cb8416928724d4034806b1cfa035c06985c9127e28144a181590ece26ea4a1c93f140a05644a389ba893b24d403780691e1e12744b8893500d201bc788806b1cf2035c06985c9128625440ac89b31399250e3aa876d11f622742bf855d128605644d989c4893b28ec4b8893500d201bc7758f110b9e3a8c07984a300da3b0c0358e7901ae034c02f897507860f2c1e383c90eda3be447e8903110e13d42e48929128256743c987911e2a148c4e088ef093a27441db8eb7009208940a849d1889e100a4e0c06f00da177c3168667146525d64ba89c113671d9c4a3497581ae034c2e44971926a01a40378f110b9e3a8c079806b1cf207440368ec300be16f48c98971147628f43a8926511fa23ec90187850f020cc41e4852325ba4b14007811902364b84477862d051d25c6034893500de01ac73c806d1d863bac78885cf1d4607440798f130b7a39942c3815302b225d44e689b313d2080c4b882c5057e3b7475b8325044a0a1c4128193100e061c74749b380d201bc1ff8eea92eb01a449a806f00d639e40368ec309463c442e78ea303a203cc2de8e650ae63c043aa876d11fa240c47d884f119e480c44e94ab2b4e15fc2af806900de3c4c0368ec31dd625d419282c51db925d6034806f00d639e40ac8f110b7a3bac2518a590f0a27444ba9239136525d60a483fb12ea080c4f64a5980d201bc0358e7902b2054c78891930b7a03cc0e884a300be45e4982806f00d23c4c29185490c6a297c3368a58a2f301a40378f11232603cc3c0852322f1464e03780690116021c78685971d1d45e6034806f00d639e40e8806d1d863bac02f92c50fca202c8bc83b71d6e012411287b0a2f3161c034806f00d639e40e88023002e05340cd818503263a3a732c05f123a25444a089530eaa499447d9203113a1e143c0857f06620f242918561255524d6251806f00da01ac73284f109da24d48ed913f213a173c87480eb02e607444a889410eaa1db447d9203113a15fc2ae89430b7a254cad88784926b01bc03585cb0bae17548f0919d213e43ac0b9895112821d543b688fd11f6213c44e95a721c21dec1da83a71269438606b80c520631c742ac4e658946399449f502ba1be13bc8705025a39a175c871501d858a45e2732c57300de01ac73284ef238a424c2e795a49ccb39948e690950b9e05cc8704e658b96175c84b817321c5395e8c885cb232518ce427925e8947128c03780691cb640ac0358fc50b9e15e67f18173127d128e25184ef0af240cc2e590368af3128c27684ef00d639942e585cf1fca03acaa1806d200201ac7e38941123a254426985790afa133c3b688fb0c66395c1998331206a407490295ac9fcf4dc42ac4e6580d640c47e490250bae3f9c529c0d7018a009c00b8559098e19a449d460da52623aa251c0691cc201a40368e5100d6392472a80d70b9e39340e885cb1cbe55bcabe851f09d603cc25184d30af215f43068a531cae022c0438e5d1c96165ca904a5380d201b47288325058a394a306c06900da3944112822f0c66393c45e88fb0c3a18343b68a529caf07444844633845e08b445444a380d201b4728806b1c92017c4948a3b0942128c19883c9258a4b7496180110232046c26e86330c5e570a251c0691cae3992250c63106664b1496184dd0022128c25092dd07960f1cae1c76d115223ea72bce57240a1e4c51e55c18046005c3d3877b119210ac0a655bf8ae63ba2adec5f10c4556ee03680690ae63b02adcc7732b6f13e4adac889120956ce192805f25f61f9ca9a87af251218cc317811902360a1c454815111f61db44a855b18662) (ReplayFast.packedGroup 6 0x13ac07280850a5607540fc85a901ae0354034805f064a1fa444188b709ba16dc31586310efa24e418f898705f23ae475e89438e2a1bfa49cc0d7018a1dd47f385dc91d3035c062806b00d239dc2758e7d1fce3a021d9c06b00d20ecc16d8e48876701a449c83b3057e23a473149398af616a40fc87770bba031400b8943294a24e24a1c77900d2398c75d8629076a27b44c389a704a228ba49cc4a3058a01a416d8e5291d3109476344a38946108c4c344a380d210842128ec71c9e0be4714449d82b615e4037806d00d2008c00b8ec31d7e394476084eb1d8a3b24ac883b981ae03147f3415b81ae0314037806d00d6127425184f102b644bc7ff906d227e45042eb90b902e63f9c036806f13da0afc0e082c5126643e47bc82f9224d056e251803f093a045c037815b11d2175c2ea893903aa250c809877b14663b1c1dc922c9d8f008c00b814c946701ac037908301d628ca4a1c0eb0baa01bc0358023002e250c81690a10ef60ed40a68a3383361f6a4a1c0eb0baa01bc03589431f8a1dec21187db033601bc0628017014e3cec0358fc502e63c5c07587db252a067c80d84071fa924e60378023002e3f8cac990ce91d3056c25184f1093a045c2d4806f00d6466c814909d23ba077c16288e922f524de1e488e091d30c94076806b00de427406a80d3037a43a42ee817311c21ea43d09295078611948dc41bd837a4d223edc1730e3f4b7c03b415b894613c424e806f0e3e1f6c0ad822b044a23a487082bf223523a606a806f002e00948af911d06160edc17786a104f91f6e037902921c240b238fc4a309e215e406b80c500de56a481895aa84b71f1c03b415b894600fc278849d022e01bc035805f0046005c38f90a123ba077c2eb90ed01d605cc48e80770f921f3440e88190416066c0a683a1076e0ff44a0911d126e056c12d84bd0f5d1c7e08b80d7018a0b1438f90310eea16a42ee471f894613c424e806f0bae45ec25184f100d6127403785d7213a045c2d480d7004e03b4192871f0fb618ac1449289124e546c293852f23ae477c3418512813b0be404e471f81aa034c062806f002e009438e869f0d4e1c34ac3871e8fb7035c06a80d3018a01bc0138017004a19c435086a90ab2144c37d871f85de4a9c8ea91df22ba1f6c7d244a3893a15e408b806f00da01ac8c69021212644e40ef8a33238603bc29091c71272437c0de85d90ef63e8476382c50e3e45d419288e9050e0a241e4862b236619c423c86a909453b1e037806d1d8e44e27d0c1170af21274037918d204228cc8e1893921be17640de877b238e1484077806b2126077c0369139127e05641629175064a23a41438ec7844a0afc88b48e980de01b489c832500be4b8494492c5294e02148ac8fa1061a23a238fc06f00da44e406a80d3018a005c012871f0d3e1a9c386958722ea0bbc95391c9238245647d0822b0fb719d43ed493980de46348e391c300d6424c2d481f902e625442ee87a90f421e94162893912a625348ba8a378e0a11a49024a338af21274037806b2126175c86f81730a8e13cc4d9c88712a21c8e481877289430b148bb449d89de13b42bc811701ae03140358a37093a250449d857b266a425224ec1170af213b42778a371d8e28cc29580d7018a01b403580750942425483585590e461c542eb89b326e2270484d904f076a3d44199863103aa12742014a5f87862402250c075146e28cc27784ed022e14ac2bc806d03be15ec0b9892914760afc16284a1227644648bb822514bd128606b80c500da017c2ac87150bae42dc25090e6946713bc276857900de01acad49081146605cc2eb90cc9d8f01ac7e1857b1d8d28ce51b84ef09da15e408b80d7018a01bc036806b2b524204896855914661c948b24ec78a56035c062806d00d6017c8118fc31ffa156439181df0bae1c944e08fe120163ce40b980851455297e76384cd2a6928de27784ed022e15e403591cf213215ec2eb8a5f21c915e608b806b0af215cc51b8fdf09de3f2c819857b0bae25040b98fe89fbf01a42b98e62946f009c00b8573098e045c2bc852b01ae0314036806b00be3f7c277866f0ab23f1c80081df0af624a451d8941146e1dcc03a8903094252da7efc0690ae615e408b806b1c9228162bd8a0492570c94318892b12113c8e21083be9e0701ac03481d503be39a2763c32501da017c51592c500e64b0cad98a5989ba003c14192dc890f121c9cb47b78f6e15422bcca59022e01bc7638573205201bc0348e5b205a3c5c0358fc503be1484077806d1ffe017c01380170af23c0c962881f25c2131c302861d1fe600f4112825b11f20a1c1d08fe307860f242018479203515e603780691cb601ac7e285790b0e01bc0348e5b205a3c5c0358fc503be1484077805f1e464b143f492e1116e3f7c2d941b3890206cc1104fdf80de40b40358fc500da3ffc0138017127e4d540ac8ff31f5f08941434f23818a01bc00b8085010e3cec7ea81b125453c5e036806f1ffe0c94162900c9e07035c037808b2a42409a770c6b70c693b4e35b843929293b1e2b9806f00d2175c0358e5b0af23f12732c0d30046390e212819894b3296408b806f00d615cc8098fbf0af6390c2eb8fde9c8701ac7df80691caa297e0b9894094b301bc03485731caa404c2779014947b035406987a90f421192519c52b00be)))) (q (q (ReplayFast.packedGroup 6 0x43b2187c11700de01ac1829051021e01b485c8133037a568c41b83250f8e4b8c3fa815d21b60c3c1e38f5f1eb61044a2f90be878f045c0de8305093a0c3e037806b20a2043c09995a300da1fbc85c4305822e06f401d806f00da01ac0ba8305061e0f1c05d81d103a641b483c88370f8e1f2494f928d027a003c0898287296625421e3c1bd022e05d4075803b0e3d0c3e18281bd01d6045c01d806f00d60c3c3ed9082861f06f4182811701d600ec3ed806f00d60b148504305891206f408b817501d60314037806d00d6005c0cd81a5033a0f1c89f909d1f4a42cc0e880a705e20f2c187830522364574984822506564c821e5c06b00de4274036913f22f624e441b92950f8e46e4971841128ba45721e3c117034a066c03780c500d6005c1e392a31ea50f1e0cd8117034a01bc062806d002e0f1c9518f78878f074408b810f033606f42788927034a05d4075803b00de017c8568f951f4e0b147c68939106e238494a87c70f920f2c1e38f9f0fea10444758f8101124d8c46b888b0abe13f42f784a4927301bc1928331065645c42089148924f066c03780c5002e4a8c7ad47db83a21f6a2bcc1d101d61f6a0dcc0c5002e06e42bc448989120744035806f03aa172c84f4489837a045c0ba80eb007612243e9d315102d12260de811702ea03ac037806d00d6082c0d2849d1ef23d6c7a987d3080e102c7cf84891f011f4e0378117093a06942bb8fa70b9624e22bbc5d50ef512760cd90ac837b01bc0348117018a01ac00b8eeb1cf2043c0de85771d4605bc0e8815f0ff2205c24e8f0f0fa6039471e94a513811f4e034806f00d639e40e8816f04161f4c0d289c11c791276034806f00d639e40e8810f02de057c3fc8817018a005c079849c910b069444248d7811208ac3d7488581ca026a2bbc06900de01ac73c810f0aee08742eb85cf1e1e3c4449488851dba0b14789488580d201bc0358e7903be14840368ec301aa034c02f832501ea4b743f483c3079222dc77c85b70efa11922bbc06d00de01a4761806b1cf2034c06285cf04423c4424284790bae077c76e8ef91e1e0c9407a83c90a4224a496e41bd80d201bc2bb8f0f022e01ac73c810f00da3b0c7758027002e24fc0ac816f02ae3a8c2ec85cf1e221484442877b11ae1aa435384c7037a249c162867114363b74315854b064a240246bc52100da01bc0348ec301aa031446b8943064a0cc41998edd290a4ec478a4943928601b403780691d86035402f80250fca4b14405886125c24a0476882ef0d161a147868f152a3e4c6c74784111df1250e06a806f00d20094044808b1da23c3434582ee91af03140378069002e03a49538e3c910b034c0628481084a08823e9c06900de01ac73c81d1021e01b476187d30416205c40a87f9100e057477c840726ba3a3a3e9c06f00d2069471e80c5002e066c2bcc423014d15de2bb806f00d23c4a2bbc0d7018a156408b806900de01ac73c85d71d46151c0368ec31dd61e9439287151dba3c542bc83c3078e0f241e58ef90b9613dc7889371110a221c2bb958f11de240ca81862d0eda295a2bcc06900de01ac73c80c500be005c0b781d101e223c43fc8817093b082c0cd81a5254638f216dc7470ae9070603780691d423a9c2758ea2837b01bc0348f131e1213ac78e415b89d63b1208bc15b0af2045c06a806f00d601a402f8025093a0b6c4a181c11e023a8c73c8e5b0bae06f40ef8f0f0152148471e8f13010a011407482c51dba0c943db890b0e0a0bc417a8f151da21a1417741c180d601a429581c11cb239dc75081df0bae06f478280a91e1238ec04280e90fa625c40218ecf1d6a235c30d959a838301a44e685d71d560704251c2c51d350706034806b139a175c734857b1c9a3aac2ea89d70ef60afc0e084a293af16a43bc8938939b1264275852b01ae0354034805f145e29647538f1d03be15ec0de80a91c820b1476f8981110622dc26e85b70c5618c43be8f1f0e1a1bfa4c0c085064a039c3f4494385b6056c2bc806f00d23bac7748e9d076713ac2eb8eee85b712740ad8579022e01bc03481d505b639547758ee90a563bcc27584991dde0ecc4a18e39038227024a1c0d7018a01a402f808501ca1fa4ac185588773104474543b380d201bc775806b1ce615ec29580d701aa220c45b84dd0b6e18ac318877d12863bd216dc49d02b6045c03780690766396c78982db139a07e42d483b900d201bc2ee87750f521e9415f82c51436275c18f8edd06ae26024e6c06900de01ac73c81f90b5207044e085dd1e1e1ea429080f3057e0b1475b8edd044a0c944e68ef9147a0f0c1fe82871d8e20940cd8807036a060c74749c18baa27043bd41c193da07021d9c1171ca216a40fc87750bba0ecc4e0c77501ae03144e0855887670ecc0ad8069144639121d9c1170b5207e42bc815b1ca21dd42ee83b30771394608b857902b60ecc3bd85d5140a296603580691cee28ce2758e7c945f01a4ab78e5e94470394042857902b6127408b81d5076623a4295806914463c2415f82c51d6a3b6c11280432a6a1334ad94a2381ca021408b857902b612740ea83b311d215ec295806900be12640228a23056e0afc77183250fd256cc4418a58944713ac1d980d7018a01b40348a2f1e3a288c1674a2f89d60ecc474857b01ae031403482c5145e3f9c76f4a2f8932) (q (ReplayFast.packedGroup 6 0x1b40138017098e250449d89510af615f433095390d5a1d944a984a5a4de1e020d9c117036605bc49f44a382de0c9425241b38946060c0dc8117123e173c2ec81b9030613bc08b8069004e005c26389291c8a0afc0d980471c6124a60628017215a4a9c10e86a9037d06ce01380170ada131c0dc81830a3e13bc0368069057e18640d9877b0b360b142408e65037e38b471f8e331c6238dc04381d7093e089407a95b2923f147c27780c500da01a401380171d3255dc71782c51d3603d419284c7254e4a8c30286190c3a0bc42188e970ef6011c11285cd04b23aa4410857b1252546a406c8250511128e0c184ef022e06e402080e9123e55dc034806d1d32017c0138017098e24fc30e8e97101a128a48fc027002e173c263891f0cd6284a48fc069140a55a20d9c02701ae034c0628017098e144430c859d03661dea478c439138920361128325013a25d43eb815507ed129607981d1021e017c25281a7041520169448288878f0b141e347f58b2e06623f9c1d101e24aba3f7c087010a022403487db1c5a102c71a47db818a005ca52472585b24c0ca5344a5902e204c3fc888b099e057a0adc06d00d2056c76043b983a2043c1dc87f9102e082c0d28fa3058a3e2a244c0eb060a4b1c1dcc30f203a47421d9c1d101d6043c41b83250f8e1f2c3fa929f11d6134c26793ce837b13b4277803b021e01bc036805f205642ec87981bd1ec2021407182bf216a08941d99309099651820dec1bd057e42d20dec06d217600ec0de43b3844a021407193090f8e1fd494f94a302be133405d828885031e7c3bd41b9822e04cc0dc955f00d2060c03582811ce613bc2eb95568503045c09981b92abe060c034817107660a042bd83b8876701a408b81330372557c0c183b32ae10a060dc811702e204ccaaf80d3018a55fc14082210bb2009c00b84c70c324fd2140c1b9022e04ccaaf82810bb20874a8281330ef20f044b38139134d0a060dc811702e2009c00b93552afd06e603481b9022e01ac739810f09123bbc0c1851f09d63ba439281df0af61f6c76b84a50fee4a34140957f01a603140138017098e186430e84831d66011c999813c8fb701a40358e7300da3afc19280f52b091c9614081b900d20ee2252c281037201a40c1811700d639cc087830f0773173c7784281837201a42448eef2afe060c28f811700d639cc087806d1d7e035406980c500be3a7448e81d101e60ee43fc815d11e2057c77383c3099615ec77882810fca2064107820b08ce066c0ce8465277a3a2a140c91d00d201ac739810f00da3afc02f832505023b5c3d8804705763aca1dcc06900d639cc0e8806d1d7e017c40b92c504160cc4195819d1dce0ee4766448980d201ac0dc8e73030625042bd85cb1de10c164e880d7018a005c2ac94a5282d06e60c184ef037203ac18291ab0bae435a182c1b901d603b4071818309de0c148b58f89094a4302182c0d7018a0c143928558860b01bc0c184ef2b5206e40718f99022e01ac842810f00da44cc01d82bb222206f611280c5004e005c26392a70fb6181417887f3104209620dcc117007601dc3e387f5030613bc08b806b037a06e41829085021e173c18791a8860b06f42eb81b884b709f416541b98372045c035891d0f8e1fd43e4818309de00ec036805f21a6421489988f103a2043c0af84cb099e096c3d741b993a21f3440c811700d617542e5877b060a412c84381d5041606940ce8f4f037240f2182c117123a1f1c3fa8183021e0c1486a830f83be15ec0af4305822e043c3e387f50f9200ec0c1806d00be23ac47881d1099615ec26787af226a096e140888a837b1f1c3fa818309de13b408b806b2322420408785d71cae43342bd88ea830701bc0de8305061e060cab585d72335060e08b806b00de0c3c84181bd02e20c1401d85d7233603bc12d830f037a045c035806f210605c408783050bae466c07785cf233a077c29087ef0bb2031400b8805101a459c23e84890ef6101c21284232162029c0c181a31f292036037806d225e017c192888b0112021c8a7841121611fbe035806f210601b4897805f07de461c19883c9123e4aaa3edc0c5002e4d3c95144a581ae031400b94a526e50c3e2528117037a0c14187803b00de04cc03585d70fb60afc49f817100ea427483c90610fde423c4a18f53215a20340d88111207d250e035806f00da05c4836803b00be021417c89390272173ca4b909f103e1484a4d493985f2089419292b9124e119c3eb881f25c2525c14383a10786100a406c06b00de01b483683250bae4274062805f002e42b40d88939207e2034405808703b2212c3f28549255924e6035806f033606c49c5903e8fdf01ac037806d20da0afc8308225064a034c0628027002e11e43f782210786066c14388250faa249c7a99589037d249e17c80988fdf034c06284790442100c212941a8fb70c3c3ed8171123a173c0b8806f00da017c8a091dd22fa478419280ef106e077c9cf47db80de01ac85044a5837a045c18285d7094a05c449f44fd86ae11c2252c06f00d655cc84e430f861e121403782c50bae122424ed1c709e24772244c0d5018a009c00b959707021aa426343c7856e188a187c48501a6031411085d927e906fe06980c5044217640df877a860b01bc18290cf061e0f1c86243cb818a005c95343c7858a) (ReplayFast.packedGroup 6 0x21da281c5290a05296602e935494af076494e4a5383b24b9243fc7591dc11306077887e8937126c2604a3d81ce51a251dc065293528de0ef9230905f039c41749298e9224a224ec5470939056e351815a813b010c04e48d780ca235a517c1db2a3d28b619d9492944701049e44a1b8aba508247bc52511ed23ce03388f28feb07bc3fa488580822212509c1272a51281621c926291bb07d498f40e381c623724f6c41f248524ae1c8892a93af1a84a0849d1885a53a24e6c79f2a0525a60f793ba92af1a3c92848399072268a46cc085011225b44ab88d912d120e63528703107228324e0c6a70d3e26ec4e080cb015a4a9c4a8801f0a2d2706353869f13764b242898951003e02ba4ddc94112ea4a9a4d9c05504f9269e96489958a26158c4c8c4a90ae9261e9648513096a4f9a4c0c2c305921cb24bac01d003e0bbc06e851292e31dd43ca879b0e8610442ce49678c621fba4a9c1930b3d25463bc894d832625162ce874b0835250606480cb05de00cc289493f8e8a105249dc34d092124e612882fe926724cc4c886a1132524ce35486a3149924c609983aa91b34f7412893e511b120e64988085011228744c1869f04a2285c17f883927b924c63538a1c925f0e5c1f8492d8eb61e02495c421082924a620b841d08464942493d3db0ee124863a48662923f17cc3508622923b1c2ca39877291d34a4c03c488f8722108420b483781fa02b240fc53d06861a4437d47ef9dfe54ca398c22b0e611f6e3d087988f571d7c3aa875b1c3d1c7ea1e860b0bc6370224ec4ef09391be637b8d8f0d5e365237bc6b70d6236222bec41b06064912266c22506620a1a265c5630b3912962fe803489471d4425244a1a2ce4e748b544898f4e1cba1e5c465083e106a1dcc6452a4d0ece11e924a860b049c97341c1886206f63d289ba837308d415041838dee037437c415b85ce0c5a08bc5e1287a1adca1d4115903a2092089c0510101034e3a985e12a121dba02fc631111d005e0ad81b90306045c069811309da005c2ea806b01ae03143bd89d12062426200bc5cb0bae01ac00b805f039e074c0ea9041080e424202fc06b20aa076c0f0903b080e413200bc4ed0076172c2eb806b00da017c00b904f208e415c82a8305058a14ac7a39049010a038c19292fb11161f5440e87c700ee0afc822822505f2249c09c8256802f13b40ba8115018a01ac00b94a51eae294c7a8411582ea03ac01d81a50e3d044e069806b00d2056c0c181130aee1f6c3f78e2b00d601a40ad80d3030606e42eb85cb1cfe3c0c2958e69022e010407281a5022a3a020d9c58f1cf50456034806b00da39b402f82c51ce20c9497d87d5124e0afc73541138ef2274447440d382b6060c01380170366034cabd958900d6056c03480d31cfa06e40c1957b058a39c40368e6d057e39ac11281150ef6108c0ad80d3030601ac0348e7d037255ec08b82c51ce201b473682bf1cd6089408a877b037a011c07a851f00be0f2c71582f9132a24cc0898986837f1f5c40f8258837b01ac0348089010e39bc2058e66822b03d428f806900d601b473685d90f4a1ea43d085cd1cd239fc78181150c5654d44978921125a28dc498411580d201ac0368e6d01ae035437f892b1d05044e19284d309961d54a9a82890eda209447d89050f5e22743e0811502f607542c040d38306056c0d9806b0372045c099803b09de429c06990532a8603ac0ad818300d613bc85381b912a2044c162907a822724740ad806b030613bc036906f214e045c01d81b900be0c9441b87c7057e4a7c8318225274e0a243ab84cd0c5e1db43d588fd022a044c47740d380d6009c00b82bf0bb2418c162907b2b1203b4035806d20de034c062877b090208840df819b12723d520d9c06b14b213b4277909482b7060c03781b302b613b427781bd076640ac2e781c120490ece0dc818302b613b427781b3037a473c036913b022e05c402f83b3094106f62eb811702b605c448e818309da00ec0d9810f037201b402f85cb037a03ac0e0913d076612241dc41c1822e056c0b881830af625020dec06d00be438c85b90e503be14ac2bd82c51456430a0adc117030606cc0ad816f026601a42ba8563037a07042e784a309d6281478344a38b9e01a45028f1a837b035c03480270a8e175c2ea85cb1d5215ec516893f13ae1dec7328e850b1e1444752415b92a224740d98183022e04cc037806d00d2250449d857b0afa15d43b687430e8e240c47d86670f7e480c356878112a61b7c4a687070e12151c275815b1e0e128c2e78ea08367045c25d81b3037a05bc4a895b9037a03ac08b803b123e05bc4a8891d0976043c0c1805f128224ec265857d0eda23f445f80770cd61f1c4a287ab0bce18220dec1b9123e045c0c181b312ce24a425d81bd136613e20dec117030606e40d9891f12ce24a452981bc92cf06e448f81b30306045c2eb82bf12ce05c448e803b021e01b42e78941099615ec8a1912129461f1c41b82c52305259e2eb81b30976060c03484f9110e240c2e78f1b0af61dcc51d4929821e04cc03481711d4e274418282c51c5e3a6ca4c806900da3a64192808500be15dc2e5955303be14ac2bd898125ba22dc1e183c90b6e3a7c3be958e923f06cc08b8929123e05c449f49438b3a146249fc0691e3a175c7554929822e05bc48fc18300de))) (q (ReplayFast.packedGroup 6 0x11ba41fd1f5107e21b423551c588661e6a8e1c39708b6105a8e0c39708b610528d4c4b70c414676269887ea32709443a88974913f213c44f512f86ae09449ba4f5f9ebe0eaa4bad265241223f439d958c848306bc0cc40d78126035c3d291870ac616740ca93e9048244bcad7897518ea2dcc5ff95af0d4a36e41288dcd1b962b5c3a89191827219928c6c6ad0e55461e35394029c1f383c6178e1919fe460e1289045299650f271ec369059526461288c1690a304e410188508483024c12080d781ae1e943dd8e992592145c06e80db006600c400f84b5095238f44c88575084a06bc3bd86a705de456492b93890e8a4ea2704c5e91c110ab61568660a2f30bcc8224e0399d634fc21c8e02a2eb1da48b8c5fd0e9945761d9841492e30e5c4b881210835456620d841706820bba71ec7a7250e26425a3c15904a2417a4e0c84f12610cbe3a4841484830cbc63c832f04824fa45bb4241865e158c2ce8195225e56bc4ba82411ba520e625d8574848356bc35295870d4e400427d8dbd180635a42f1825115b6369c09c88391b8a090466b8385299a0e9a41cc75b0bc61b0481884d311aa230431a432f865e44ba2ccc4bb21bd0cbe2b1859d032a4004ad7832f0d4a059c63885e312ea2704ac386a709f631ec5da8a8d18da1d4471e8c730eda090447e8c3b117e234c0ac860b27a60bcc17b837b1e990cbe2b1859d032a56bc4ba86a52b0e20e4353841f20024fa427d859922b209045a3875122ba0cbca05515d8f4e2cf41c2877111fa213c1d2824706f619b48ae51658952016c263515d870a1dc45358b7d11fa23ec0ac884f10b252cc1e983a7086609fc0998491059e44b68fb8574968f2e6458f915d168d16662b1859d032a56bc4ba86a52b0e1a9c8009159048245943a8859917f62f1c93290df11fa12ec4278575100704cc92f45998ac6166425485130a623a640fc877111fa24143e0880304a244b2401cad3199e367c09c88028b3315d4099877111fa213c2cc51659b7e301466c915d8bc60944a675159aa0e25548ae8e3d1b6e45645fe4e3d89f638f28aec9552a0e36fc602915984a248224bac44f12e9450e2fb82610c45450635285f10cd218824aac7510ea6371a197c5e30ac622fc42788d3225a4f4c33b824d04a209541978955161e0b6441994fd097612f42ba87b102660e241d3513d8bd2430a896c563117e213ca3c912d075544d63b4829b07f144be2b1859d032a40049f4912f0a2600cc899c027003e2642897c0cb0a62088474c512d8976449e0998574a2430e5c22b8414a0171a9c805511d81e2566288cc563222f017402c8574a1f31b04818928529291ef63de876ea1d3119420a4f058cda3c12871c3970839438621c9374a1bf51eca7e4e3d9c7a40c286dc25117a1435636087590f01434e1c295c2a0470a6c81150cf80660bba82acbd718260564543498785de10524b8c39708363e7c0cc495192a2261c29e897092eb561c35387790eea024c3cd893f0a7a1b9c4a080de8b3340f482a42418ed2024c81294410b3225d41208fe30069430e26990c2a19b065422f859d0e861e62861d0c30ee1431643988faa187240c4678634a183094485fc5e10ea648223b0c3850ec222a285dc37d0e6542e62f486c11d2d42de219926ca16b0dec24650b3a9960eaa858d2f90e6542b63378732a1234c0439950858ed20fd2840c0d9044141ee1288f799ef247fa83cc37d01bd41be1a18414a0d70df499e501da03a317282ad25f199d413602a80aea08f0944822c38507492536212894ca083144c81fc4b52a3140f612883aaa07719bc39450318bd21b0433b502b83f23a62813c53d01bd409620f83970892105a811c769125d408602a92a2a03b1b0462a48518872214280dc0fd254540563aa8d348c0712dc3015011a6ae0c7a806c5f10cd2188a805c7a5280540062b581970b3927b63a289ec9ffb14c42894fe788b61d9c3cc4fe3872e515a7efc40d0e993f0e25785390a253e8e960891a9f4309b418b4e3f895238fa49fc93f0f313e7e1cb845908293e2e91b841503da06627bcc38525dd199633287709ec3063c0e44f5fa4e21dca7adc76d24ca1d543ab8ce29323024c01a814d13213d5606d84649ea71ac42d584a29e9f080c78d4f4787fe0fba78fc1210299280600b8a009e3710e49e04f178d8237d206bc02701ad3c560fc846c9e1f0d342384f0da5ee1dc2783c75d08721e0a782c29b0cc13c0e0c581c681af035c28c4f01820e071a77fc7a12a013bae2a387069dc317a43a995c29dbb151c2ee4edb8eca199a76bc4b709521882768c243046e188a493c753124e53ca72cceb71cb22452767c6b724093b1e0f5812703313afe977877290a3214492f4ebb8a7a1bf275cc8ff0ee53ade3ac86b70f01395e3b08e569d6b354435b8d4a9d67404472a4d8b8d621b046c546658cca23f2752c43313893a7e2d594dc9d331e942ee490f921e1dc274bc4d30c693a1635884a2990f49943b68755190d1bde37b8d909cf719ac3114e738d624812736c67b0d6239ae46889170f05399613c86269cb323fc9324e57919a2352728c6b7292939360f180de9c8319bc3114e3f84da189a4cec017133938f69ed92769c770d0c3964e39a7b619ea719ce2b0cc138be1a1872a9c5b32643608ca09c570d0c37e4c498ea21d5c624487781de) (q (ReplayFast.packedGroup 6 0x37aaf6c391084a05241de83fd2bd911be69f8c1d08de3802af7cc351c4e11bc6ad55edabb655341c8842502920efc922818b0bb2072c02a825f254e032423282ef1255576e21295398f4254e2aebc5ab2bb5543e67d876c86d71ea410e842506d61d14aeb877aa6231124988525b8f52087421284492a1d0daea5e87a9043a1094ae4844f082a12441b5872705de4a1c012925aabd71004a0655e98f521aac464493b9ce653a4219893aabcf57543bd55e598b23a1462e55ad86761192646d5ad1919578e3b3845b2a1957862698582a0f3273442e866d20f211749ea5079939a1b7c42e85c10e5a117483c55dfa89255eaaecc2511d7f3afc39d87229bdb30c4aec8ded0eaa1ef21ddd59f0775577621c846aab9b573420a55db8aba493aaecce2306ae3552aebc44f09221c443cb473f99ae374c39f8d26abab1ea43d083970e9610940c993e70b4216fc2dd85d30126144c0e394a3003e380e06492a699d734fc60e8ceb1c02380c89755778b5655daae9c2150b9e5702ae8c5bd27cd3a5e3578e96a4c330cc1288c9e8e7f09443ae904724c20e1442b85890e7d1cd61ab86b10e6a1c22918c425031648c28e3c75b0eba338239ac6b10e6a162c8e355938d621d6c2d587810e6a244cabe870911a6564a237c46f2981573e21c8fa31e0d573616b957aab97032c2e4502b8b5240aaae4c42508be062c20b55c784a222eaae2c45d0dce1e5aae1c5c10f354ff63d08425272e0ef41df9245056e062c396878d27f957063d093fd0f2956fe22e841506861e6aaddd2cb0f2d4b9622e92e5082925463d085bd12a625449fa55b9876624aaad9d44908d556b6673907b18315676609855d2b3956162ae90d2894b17ec2525565917e5302a86d31f084a105420b83b303165432433c75b0aba10cc1ec83dd0f0a053c48a884d10ce2284ac2414f913a480c2ae85ab0b021e140a79564ab57064c20b55a98b521e6aad2c75b02b2281448cc9190b011c8e391860aab470c9c07a927ea9cb0ffc85ac7a7216945d6a2b9175264151e6a7288fa8b3316642ba54258aea12ec45dd42528f1183e45d925507560e94099873b0c1e15d29a2c251070a4d12825c1592095035612f826f07fa0352acfc25f04de00d2acecbc121a62f5aacdc46506920d1433055978f3e1b7c4e6872b27061ca2391c8c30e45564e179957aa40f481c3b9472586461c92ac8c32924f9563ea9a83cca1a71d5c869558d85ae1ab433c5207a40e5302a6cc4fb27a522b63b183851159238ea6c88e2913f0e9c44f8580ab0f1f9445785b2a2bb0e5c8ae892eab0b11b41d5816f0b014c7e212802f263d55463ad85ab06ae5542a53c425294d4d163b193452089560e1c28763119955fea278169005e0e7c8ac557da5aa5302307c4bb0c1d4986502926120894d661289358a4bb1d7492e4e6b9cd655ee2f18678aaef0d5caa754a9a9524562a65d4cb298155ce0ac8584aae30944a75556f86ae47e4a8f846a8fff213c3ff446f917611baaafcbff208e334a9d9c1932765005645b8014aaaf12ac263555382b205e2aa6c4252a731aac3bd53bd8eaa4ef2a99c5a90b0154a63578c2aaa3f1efc4365519825605a2a84c7650f2d541e21982d71255540e1388624a9d31ac4933534fa4064a4a06ac42507224e5c01a934f01aa119449554cfa62e533602b81c8a96f1ac478354a7a862031c0f39398a863106ca188416a94b0d5c384487390e6238a1a7c355069e1f92a25c6b70e111e1e19b84148e6b239447188d324061e043c387352895471e47288e311a6480c33d9449238d4b9e22792e6a947119492b549b8a76144aa4cc0c92731525e16b8678a92b4944a399276a92708dc9775485848e51ee2f88624a8bb1094a2e5469870a0f42806c6a52019517e3528628a8bb456400e9317838a4c5c0e454558d621c1aa1dc051059d50862f89454a83719bc1398628a8230d5c3de5359a6b20e92249c49308854f961c28757079d4f3e8b48f9722a2010c51e53c98ea6326a9e0c6312a6948c60669230a77b17a435790c28043023c0109334a7774c5420a53b1804a091417480dea69f4d3c990539f89c219829cbc08f0056456267dc7510eae1d4c67d538b8bee09843135375831e49129b9c5e90d5e19e29b1c7570eaa30f29aac6630cba0a6437e534f81aa0bba9a4c48f056e124299ec1e703894cd620b841901224c52999c08f01221062990c425262a00d498fc18f22b14b6e21291c3031e10948e192db0316059a8e4c35723914c561ce839f00694c063ab875519514b9e20c841701221d1497349ed93da4b0297cc44f091d4bde1ab846aa5df0cdc17752e78f46113c92b841925cb0d0c3cb52df897200d296dc39708b61d9c8ae83f8a59710544ab874ca58f04f4947820aa5831e8c227879885031a9414052ad8952144a94ec75124e54a56358959ea52717a4360944b29294a363b4829b0be219ac32f51cd8ab61cf48e6528387060e92938d54d0f0524b62d5892ca4df1ac447e88fb11a6480c33d858b2b3d49b62d5959ea4cf51d493252518d6e1c1a925c6630cbe490e2a084e0a46303640fa9256a3b73c1c21c954ca3ab16ac3c051cda4ce15d28e4c425107a21ac2358471086607e420a81cb05ae025417e51c78d6219dc39a878288df0d5c212883d10d647d418082d7012a10540e5843303f2) (ReplayFast.packedGroup 6 0x4cc0508027080626c40c5873f0ee623f442788d308de178c391824704a21eb420a82d72af630043588c048e7f4d8c64388fd11a631d463b840328fe31ec12386b10f5a5732307c01712f911be1d383ab070a436a12dc1930b4108d6212856303264564019873e829f03f49ad40a1846a009c212825b072e372c63c8e0f014254343a187690c1e235448a8dd325263712050c46f04b60e5c45d945d0822115c2198425004e08d40c98dcb18f2383c0c59397140257cc51e81cb029e56fc74c80a10b52172429d9225222a349c6e989b31b4e219c56d49b39bb21d6c4d94a3d804e07e42198e0f1b96349c236956510d122ee0138dcb026622ea4d9d57d0f0922ee4d98c788e7f4fa439ad42f0b41096e212846f0f4a1dec11a80270e6a1d2c1c1825b0aea12ec43b873f1c1e22ec6e548778326510a12dc25b0e6a0e740138403084a55fc500846f0f4a1dec11a814704fa2d1c4cb873f147a52bc82f818b082621dc54b82511ed2307243bc5c90a7614fc43b4a9781ae3a643879114947b10940d792d908320ecc71e82ee932f064c52593e90b9e417a12dc735073a1d2c0138403084a11bc3d2877b046a3e5c206840f27320854a23833b068a32740a392d904b51cd601382350e6a51740c9873f1c1e372ca758951870a335a39ac027046a10940998735082e064c39f8e0f0756214c46194c11b951cfe62d8c85188e2a5c6488ca30b561574ad24735804e100c212957f08de1e943bd8235294e3e5c0c5819308ca037419d83450b923a7c51e8dca88df08d4013842508de1cd4355877b0b9a17640e5873f072e543420a874312a215d239fc425038a063c0c58167039602549f48403132e3a7c6758f6904a21cfc3a5838328491cfe20a82d70e7d265e67f8d531c4a10e44cb473fa6b20e146838ce12b26340a39ac235004e10940a38735073a0e5c13e957f08062d1c2f186ab0ef657548458ceb0e7e300a845cc5b193e2efc6428c47192255dc651505f884a071c70192569d3f32146238a9719223a7c6514735826611bc11a8027084a105c0c987351b95406633882ce88df08d4212846f0e960e5c2078f972032327664e81c8a03308d423783971f2e103c21281470d564a9c3bd85d9038d3e5e06480c708c93da66088c3517aa3a7c5424eed868a0b2a237c235004e55342e693e91dda372c70784252bde11bc6018da72b26373a776c5cd27d204cc6e58235004e109439ac7351367383c4d94ecd884a4e5c8ba4c9da6b615d251ec133028e020416582471367532c1d5473598b6327c5df8c910e6a328a4d8c42522b250c40e3801d018e4a9a4cbcc2f193a33fc710912f1aa51eb623280c906760d1404082ca846b10943d0877b004e4b6c50084032bb608d43a58745073a5744ae282ef0f5a21743cc879708320a849bd85c10b9e1c4404792c910ee072c02589b3059521de3a4874b028e15cc3dbc4b926291eb611a87452bb62804212840f0f5a530cae981c48f5b08d422f839d0f42576c3a295c505de1d2cae88749004e4b6c2018a01084a1dec0a3857304fa1eb42e085cf259252bc98a84b920f2139a3d6c7a103362734ae08795054202344cb89b10e22094451e42358f42576c01392db08062804212877b272e572411a84150f5a1edc2e781cb009625442ba8877046e26ca4a8c05726b6131c06490ce90ef1d0c3cb870d0e220b523dbc9510f4210949cb95c90f5a1704964885d26f6172c20a83b3082e1c0c96d957f0336051c2b78573035e06d4add874109724c8411b93b101c20df443b87b71c1f300c1288c788f6f022c82f90f722064424888806303ba0c9428e87b690ef443c7cb9169231244c4868846925791eb63d093fe846b57244a88425272e1e84aed802725b62804abf845d2be63da488581c50bba072c20885c10f22237404a804b28ee038405080fb046a555c2ba4235a592100c50085650ada47f4270822310ee091c11a90791c1e530446388410f5a3b3433a82ff18053b3684590d929da40640b78aca8f5b46648d18eed231e469c89884ed0a3e18c43d6805e90ef2d1c88a915122ae19d4294914d229e454c766804909da21da8abc08b22de422c86c8ef5235a455c191851d11f145468cc8eed22d2463c8a884ed05e62fca88ad0fd222a19d4887510b88ba574c2e793f30e861d943c780d70a8a15d47bfc4a709c93da621292db1402572422e95f312a24c7c9cb87a10e06100cabf819b028e15bc2b995f10bba17043c888dd259251dc9dc94a901c22d1c20881b506fa042c7b482b50e593da651e8f69221619d48a68f7f228e012419492b6a21745bc8cb91571f3a0c8c02492b69ed344c411293ce947b43dc8818f6921fa442c1158045147957ce2aa855728ed57c622e8425272e574c0d785d70b9e4fcc3b2878f22b2035c2a2803309c92d1e6178c9d19fe37ac5a38afeabdb178c33b53fd85a652041664e0f9c1e3272013c425072205241de8401072210940a483bd2bda009c212839102920ef41df82bf04be09bc3d2924503164c7c9cb93fd13e3005c4f8402787fa009aadfc1cb00aa053e0e580ab254e572c74c40d58eb6053a013c4250f4a1dec1c88149077e49140c9818b077a4c7c9cb82a5057e035401385650aea12ac253876b0cc21b8438786e30b924fcc74c53fdab3e47f42ba84ab27fa15542ab85cb2b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x51cc3b753e382e63c929f0c17102de3aaa9e7c3fd24594f26a30807aa78b15ec00153b98f3e224a9d8c6a70f4e0dd439553978e9a15bc1df538588464f829acc34d09194c8635482db0c4d4aae35193e29057089441584cc822f1d6408b518f8f46463a80ec5a920394a1e21395eaa1171ea4943415b8846056a04ec0e70139288e0728a229f671084845428580ca0a120a8c06302a11b4e04586d28983018c955407983a64f12008c4f1007e01e2001c173098213bc91788eb0022000c7d951998f42466298fc04d01014c4624a87792a094be62169434a5b71d9437a8796a56f273436f885d0cd24e0c395528f885a1dea941c5c30bb949761708418a4af1e5c1a192e5083204b40cc5231848e1842720c6a51c8147b63d09186a3af04e493951c98dca4fea8e3c33d2919468e22a845301bd46662de85dca31f107c97c5091a1221ca28c4c0c901961bf28bdc0d901b61bf28bbc08f012616828bac3f3054a0fe28b7c7430e8a04c2010c425011e024406680cf271200828b4c7690536492a8abc5f509861882738c17502de39c28a9c6a5098a506a8a8c5f704c20a4c1cc8244a29f0a4c12247c9900e1f2232bc6570e994536215821d0395451e3b48662a2631a94885511582060b4a62bc4c518ad070e0f381c2a22300d40c79334a21f444c7cd82f722a93a76aae8e9d2ac2395209ed28f0279442e2129416a2130bcc2355103898615942ba50fd811e024420d50f7a28e538487e505f8126417a86dc1f5082d43663bb872a932f48a433041918322265a868c1331ebd433e19b833d0d2d425602e8620a1271a9433494d0a1170e441de505f895200d20afc10f02bd407629391d69ed312d42884edf87ea0fc40f881668f6f1d2c3a487b6952f1e149318a969d9b031cae54eb386921c020c4c189038a07940984e9f8eba505271fc57b293d38f60b383ee9c1f3b7c8bb84ed22f537b62b581910e6a166c2ce8513032248aa6ecc18d0b3933ae3a894b124c932763b48c5b0e9932461fa8c8d82561d321cad1e12ad247b21c9c393072a00d262bc42f0986315a62dc39918b5321e06480cb0e01316e1cd8034945701945154c57829230b6a7b83bf072600d260fd01d18ad30762ae85ab24d52d1e4279282952f1d6467c4a538ed61d3251ec123024a1d32500c751238d26ce1cd83f0936308ac52949a18146071a4cbc56b0b3925d63b792652791251621885f30d460b9c34b887712ea064c4a2841906921e4c0fa938892eb0b9c2f986a30d361a5c29e8e3f0a2125462259384921f062c20c48778d4648ca1b9c43101460dcc18d47ada7ce254c39fc5690a2511beaef943286d71ac4050c4392409009e2128027014208743d4877b08de1aac988890f0f5a0dac4a887510ee223ec44e873f191a21dc4338bd090ef1d4483d88768e7f1d443b888fd117e1cfa4a8cdcd19b2178c83d959d183d1eb61b587ac921f0dac212821d03264fa411a81c50b520e0c0a389970866243c4e28c052ae23732487d363121e31ea43bcc0d2bae2a02237c42501421ea43bd821d0d564c4405084250f521dec23786ab06d625443a5838310ee36cc6e98975180521de212821d06d61ea43bd94bd032621dc0a3905f0866300c12883a5109a2164ab88cff1c4a37ac92e8afe933b425473b84ef2125254611a8db31ba6300c4a88975a38e09441d2884d113a369c56d95d719ad11be0138c78814311bc1cb83830e9602840138425133a1e943bd89b112ea26824d8c4250326292c9f495d12462173ca4c94a293434d8c3b88c7511fa178c63788ef0aba31b24cec46f072e0284212899d0d56579c4ba499dabb611bc1cb80a1004e109435595e70f5925f66588ab702b234ba237c46f014225f411a8975133a57645ff499d8ee623ec90188fd11a622fc21294c104a230143a8929317fa1da4a8684330f0a2fe42d58bf692fb11bc05095e3046a25d63b988fd117e213caaf873f8bc653041288bf917ee56145e3446f88de0284013873f046a10943d68c75190e23ec90188fd11a631ec637929318da31cc45dc76901a91eb69b1877111f631ec44e8c6f18da2a34aeb8c3a8e7f08d421293972b92578c9b1876d11f622744ce8c7521be1cfc25d81330aea31b45468c3b0ab61d0c0ac95332b811cfe9b1876d120a1f0447d889d21be31bc6368a8d1876317c2ae81590b0613b40bc40d585360352307c7510eae3412237c0a1004e109423786ab046a1dec2bb87a10bb2072c025860f11761cfc11a8ebf0ee6094447e88fb117e480ca7e8c0509761d442ba87432a1a10cc3d648bb88061dcc47e884f2abe1dcc47e884f117e23ec2f194c129fa094425d8c05239a1d4445490d307463acc5e2460f8142009c21286ab0ef61e8464388ff08de08d463b8c750c1e47245da473fa5b61dcc47d89072406227443788bb1d7e09446188c2d183230345f8873f0aba16ac219926b2a1a1da461448bb9a5e2f7c6aa875510cf09444ba47ad9ce61e1460d85ab181d1cfe6f6846b24ea0d5c2d58c0c8e4716ac94a460f98a2579462785ab18b911be0508027084a04cc0a3856f0d561dec3d0846f0e7e183c7af825117fd183e39f85e3084a1dcc39188fd11f609444699203180a4a4c5fe860f1d991cfe64388fd11f6234c9018c75084a31ec9498c7313423b32237c4250d561dec2ec87a1028e) (ReplayFast.packedGroup 6 0x83440d889b0a9911d629d952087cb039401c817308ea1d540fc81d3138a2da48cc8b5d0aba4ffa07bc5cb01ee073c0ea890d14263f6207bc0e5017606a404a914d01ee0f9401c846708eb08349b2881687cb172c730856d273a2d6c72d857b1c92284c72584cb291e3e3c5ae40f78a8e039405d8095229a06a43d48467097603dc509856d0b963974486820d07ca204c7248e61116214ac2bd85b7170a1d44adb877087cb39740338a1301ca0214233820d10260f9453481731f9214ac2d98f8511150f960338a13273a039404284cf08ea222c7c2857b0e4e0f9480f4f859f820f947e54e5d94264e7472d8fc5007215e207bd39d01ca02ec0d4846701ee073c10688150faa3974a378e5a9cbb119c07281a9017603dc0e7820d102a22347c285cb09963984909852b1cba127ca364f8588ce03940d480bb1f0a03da7c7c58f1cb93e160e7820d102a1f54a3743e583f20cc41f282c52a750f960fc848b055e3fea07bd39d012a4534072808503f21ea42338e4b1faa01847ed85cb1fb20754295820d1026222c1f280f71fa63e3c406c41f091d0f964068fb70af629a207bc1f12b46059c1ed83e707ca0fac00d803101ee3242486c1d503a23f2223aca13007203942338f8508e91c9e81b857b205911d60f6806108ce3f2c7c8859b0a6212a47bb847514b23ef47dc890d24fe3ec22d9c1ed14260184072808508ce1c9c7e48fcb1f22161c2cd85b30a623ddc45784750fca3ef41918fb186523eec3488fcc9f230664a82801b00625622393c03901ca3e1223ac4750e4d3e160b98f849f1f0c9c1628fce9f0b1f4c107447f88fe1c9e3938f7d821215627bdc0c701b615627bbc53125593dd60b995431edf13bc7e24f6d8036577a7b3c03100361a842634f659faa3f5c2778e4a9ec707cc0b54ea5a93239c4729480d9f6e05cc72542dd83f23a7209ec05d006a130cabf40bb83f21ea40288113018e040405d95cb02ce0ffc1cd802f00621254245842708520fac1f38c9101820b3407bc613098d030630b957e817707e43d48113020603dc2b9914d0bba4edc08084672ba60ac416482bd05ba260440680bb201e288c83e40bb81763a94032832501823d8c09e902e9ec7069451192bd20cd04f681a8ff90a3e2432060c32500ca02147b186310a5a54d4060890d001e418c09e8ff69ec70c940328f63034a288c95e90609ec73fcc814852312193a967528f631ffe288c8364f6386520214033852d121a030487d4ea5a0e6288c80240c18652030205dc66103a23d9405d90a11d4a41c205dc1d10176418c7b18fc69ecb074405d90671f9a3d8e0d292b89d4b18c43828b9d03f62bda406c6611f263dec7d38f431f623ed4382863115ee05bc7ab42dd83f21ea4089810300a2574c15e82c908020ffc15880f70ae645342ee93b70202119c25d94612a7611cc3c9877b1d9a10442cb831505ba2034381869f190e18ac7528f631e9a3e347c88f8f1efa3ddc0e8851f0116089c19589089ec751ac1b0884725c220bcae68f74905f089c17992b4901b22aca29862b0ce61a842638497105e2034752cf491eda3d947b78f671ec6074404595e2901b011c7528f4d1efa3ddc087822706562032752d3071f0a3e047a58f831eea147c0e8808b2b3120be7998f2d260e3cc216ec793086616a40fc846705ba1c0c352869f105e3fac5cb8ea515b63fd66d3815919ad3fae7de8fbb1f720c8ca334b9799b22b740ac8da8905f0694511882f1fd62c745988b97168a0e14ae34feb938a2c7c5cc8b3304a24192417cba5138a2e9a16ec8ab28a618ac3398feb034a288c41782dd20d24af483a482fa0b620bc82e4a23821e04f216ec22705ee0b749698a229fd740240428feb260e403a7f5cfb91fd63fdc7fa8fef03a2578e115851d2a69577e01884c6a8c307e43d48113020617742b9856d0202576c06587a90ef212443c98ecd28c21682aedc7a92a09575628784c6aba707e43d4811302024c4209ec1d102de0694020813d041d57460b78f34a4ff022419182f324fd57361128288ab9705ac0b480c700360202006c00d2b93004c484548d8d42523273dc5f11cf5571629786d491af018c03283d2901b235c40655bf80960b2a0afc7f90f62157c0af55bb8b7a1672ad2c11f02d1568e0f8816aab3b107c4a8892b26521232ac9c347037155fe02e827caaef0e443a6544d82925132752c37b0f4e3a9424855718ea61b043c055698e8e16742d084b7293552b6a568784aacb14ec2885359a40a499c2199358aac30a6c3b4955f8bf2197a9e1c1e10a424f0aaaec52103c2568aaaac8cf122d53ae21394eaaa9b19bc39555338a1e166a314c37b0f4e403433787330e56188c31485370be61c04643834702260b3aa86c41f09194b5672892d5287953b61fd9268a9d70fec9d154e180ba417aa65c6a72b5d52c6318919ea4b31d7492c9262a563078c047810725614c660309318a94f19342715341820601a40fa9340a947149424f84d8a93f04440e78184a6d7077c9b54e2b8d2238aaa4cc17502e63ef2a46c5f30d2d51e636c872aa8e71b6434b54618d06269aa2ec6a72469510e076807aa86b17e495553d783261d2c20b50878e8a1d0c0c993e7084a4f5a778d0872aaa3bc2a17c425082d50963d3942ca8371a442895415870a475a9ffd4792401473e27691cea7f7)) (q (ReplayFast.packedGroup 6 0x4ea61ec8f34a74701943f48909112a004c28346cf881a1df4065840506820c0c2be83810ce61bbc38186cf1e8927a604489e8a70f07549c0c5cb1e814c1e9b49306a6db004c02f536981ea0ccc2778550a683149428f8f3d1e7e024c9a053658112021c798935d88223ca29a9c32500ca24243f3927d044608ac45a82f11e621b4420284110ce610348ac53079c524b4e15e8f34a58f17e4ab452bd9e7e18ac19292910fbe147c95bd2291e754a46000800b25214ad63228f42a55b022c28e87dea52f48a479e51c7884a072a2a9cf33065203d427785511e5e154c8b8c2a51e69154e79984ef0e0a147c07a8f2d007a01ec3e8889b0aa545761598f34a1f714b4a898f44a1bb07340b550dba89e3ca2321c2c91e69126631884990a5a137231ec6430c79432e21880a30395431e3b3879f08b610843cb86d922b942d62d28daa9edf1a9c1b88f6e9fa349dc8629064827f04fc7e841b983720b52855d1ff19e941962f08638a0bb108c8324f4da0ba0bdc1798f4ca0bb3d2417a905ca0ff12c42ba5073864e4c62838c5c12751082e0eb8819041541b60ca888ea0cf1b5caaf5065a46e07b420a5063a0ae437485e50618e921a3c1e5503b848e056a81bc103263d40d610195cea0671a7c86786dd0e55401627784eb1e113fce130891e80570064015827d200a3fca504c0930122023c20e874b0b4125965048964a05f02340489386a00b006401590049fe710c47f9502981ea20ba2edc6a520521e94765841f08fa176c3995029819a030c80fd1310441403e21781492985402623c8eca836706cc502500586e209f27ffc08d01221dd43bb831c9fdf0bdc17a8fee9ff3107c87e4ff781260244a924ff3811a0244a5a4feba7021a627edd0cb02e641fa7ecc55d0ec13f5e1cb90fc9fab10c4a574eb18122023c1cb92369c6f030c00c80809c6b1a94ad74e319c6a3ac471882f31c6d3ac617a82f71d613f4e2b6874c9f9f1de499a4921883a1d144904fc98122023c22d90e29f8f034406780930122534a7e2c02d0032131a7e0c42927b13ef6048808f26a53b2e048808f1d5f107c20c48f38122023c210942290f723cc43d8a2e9c6b38d475782f91d9539763b285f91cb93eee3b291709f731d5486f4fb788463ec417193ba9f6300d40cb93349f2317cc01882e7073e4aac9bc92370a7a065c2884f8f8122024c9bc4e658d5213147324f8585ce108c0ad831d1eeb03ec9514f6f885a09a418b4137871204dc1d342098eb6056421c846b041221aa7b2c0ff290108b6112822d07493d7639d83a49eb303f474ac5310ab13a4e2f087609d2305b401782a09d1f1b9c3954e8d81f6072a249c3310792124c1464e8baafa50ca744d13721120f248c54e87880242d24f6c1e903c627b251eca3d006939f61c288fd11f6437c454884f1ce312ec8e64e6f87e20fd40f88c9102cd399e3d1842908a24f62730c46b0d5a538a72fc2e3246d3976374865c9cb700749b64e53881e16821d4d1270751393e3cf86df0cd21a9495b87289c97150c8e34e498d4a40ea534c5430a764f1a511c1ef21b5259e3b286e90cbd2436030890c92330e1c1d3490d80c6019c73c48a181de03ac86348858ef2071a012c0330056009400e84252775216e3ad89190f09043e08781d1258d1c9e3588678833b0164920814d032e105a09fc727027e067240dc717103d205602980aa824b0484092859c8fe30ff49d147d38dae4f1a393c1a5033916de96a8b068aa314b44b3447f83061bec2a1879887cb14cc273432d8cde247a16ec3ff04230a6c166420990b622841e881bf8e7a160a0d9d54b29e106767ae819d1eb104fe0d190aa81ef4fec38540bb80860be40df809c802f15cc00b409f86921bf204cc02f029900e621581c6802f00e407b80e5017606a402084671446027c04280990b964edc00b8a131ec606cc0e7813e83673a3c7458e9300ce147c1ed83df1d1a3a240e98331252d005e072809503f2119c73e8e791d3a147c0d981d3039e39d47338477011e042c73888850fba226c2a68551002e1c149128e8283670104072813fa6d2083204cc56d007203dc07280bb035201042338a23013e07e404287a90bba4e7409f8e7f1cf23a740ea80670a56083440a8813100e1f5444580990366399c1048e6f082239d419a83271d063a9429b847e84130cb417a8e7508ee3a920d9ce7f02fe527ca4781b2827f1ea40fc85dd273a15b401c80e50352119c509948f027e073c1068815100e4d7209fc0e50176284c01c809f008206a404287a908ce3a547478e9103aa019c24f820d102e20543f887d501320bc410487b1027e088c12483a11d0e55fc30f95048413284c086902502d103de07281a90072010423393690421027e23380e5007201040d481750fa6084201cc0e5017606a407b82dd013e1ea40fc85dd276e00e40e781d11eca284c7b78fc6807300e43d481f90bba4edc10483e51ee9082623382088b6740cc277902c813f039405d81f901ee1ea42ee83e5013e39221f2ca13204a3d8a04fc0e5017606a40fc80f70f5217749db8e5b1cbe398c28f8067010a119c0e8820d102a204c40d87d51116226c2a8809b013e010c1a88e4f0576394a16ec7a903f217742d48095229a119c5328b5b16ce0f9472f85b31c920b740ac83ff166916ce9db8e5b0a3e03945098e4b039e) (q (ReplayFast.packedGroup 6 0x1942329c62b1e8a049c79481d908660f7c7978065025604a4059802f0e9a17e4328c57d1e6208ac32882df0cea3cf44f480310a36144a328c0870166043441a92d110164bec0c3852d0a52161c79d923f1e7915f6a9582ee87bf0f7c2be46478ca6196c3a6457d83d205aa059c3210afa3d1401780b30ca2191c15046578b9e52bc7954651816652747998327275115f6a4f80b28a0f3d041b2ca2f1e790cae27795048173194432b40b7aa560ecc20e40b381660c8408680310036008c014802f03d23cbc1998331064a0cac7a28f371e663cc405b8a2d01be225c7958e29262a10442028f2901720bbc2be83651e5a514c37d8f410a0e04ac2b58f270a3205cc79e93090f9228ba283c63d1e8502e6797832b1e620cc479b8411016e0ccc7a281e9017214167a080bf8f26436c2b585c881733cbc1958f3106663d143488f3d0ce60cc479b84111e5202fc086858f145e203c44a8504816f3cbc1998f450a7a3cf42a08f3b093e150c7a0802306563cc41928f3306623cdc05f80b9016e0434018801b00524c5420884051e52163c5178809101e225428386730afa3cb411287b1007a4a82398c3330af618c43fd430f8a4614b42948f3f1e763cf404988ec855b0b247a1420b867a4ba20f9c2c7055907ae944873083d307cc0f5830f1e7e07a479d80db09e2523a0f5c30f1e7e07ac28e8f3d03d24ada0f5c1eb03e738a40f48f3b01b6031c270801f010107ae90f8f2b061e3cfc47a915d1e5e07cc043800100123ca40f581ed1e4e3cdc0b988e902b907ce90f8f2b061e3cfc47a81f322ba3cbc0e687df06623cdc0f881ed2a4a3c9c794807d0f9a0684105521f861e3cfc47a81f322ba3cbc0e684db03c6079c7148f291e6e021c19887de91eb03bca8241f38c5607a479d80db09cd07a68ae8f2f03d23c9c0f88f3706620c3c79f81e51e5603cc47a8e2909de147c3f786311e8a0c3c79f81e91e4e079479580f30a3e07ac7948087039a4574797806503e23cdc19881f31e8223d471484ef243e1c0c3f288af01b6036431586ff0efa16d42c3858f1e7a4c64a90803f1e7123d68ae8f2f00ca0c3c79f81e91e4e079479580f30a3e07ac7948087039a07c479b8331258a4b8491783c32b9507a61878f3f0a3e45747978065039a07a479580f311ea15ec7a081f503de3cdc794946306620f2404392c509824b840b98e29245f457479780c7290248ba9d3cf430592574247ac30f1e7e07a4795851f01e6000ca8241e9861e3cfc28f915d1e5e136c0f181e903ce38a47948f411e6e03bc2bd88f4a5434ffc714430f861e3d0a515c52b14563cea917c4cd1e590c3e18786431c510c3e8ae8f2f00ca07347a192a11e6e079c0f681f52a4a3cac7948f4101d6021c1878f3b14563cd4162939d1e663ce4192803f24f528ae29785271e8a4e9c79e430fa5423cdc0f68f29010e079c79580eb03ea3d040f88f2728c654947a1915d1e5e0734295857b061e28ac9178f330f9a4c24ac453a7895e0ee2950d2a11e4e079479580eb03d63ca404381f31e82457479783311e8601940e680db1e6a52d479d852b0fca20641628f3308d2534a950d2a102e654d2950d15d1e5e0f241988f432afa4a8479580eb126e4e9caaf558985763cb2abec7fd2512457479783c91e860734ad884cd01da557e79682bb1e65556e07595358bae3caaa92c1e703e23cac0b98f26aa3b03b4a82c4db1c51538e9e68f3aa54307940f18f2725423ca29d4d3a91e6d534e0d0820ca96b4f3483f84e0a52f14b429492971e7552be0b9946da8da38a28aed15d1e85527e194946ea93b0aac79a5499a8e24aeaa47d3cd1e7151c601e9072a8df3d0c1578f32a8db0ac479a428f858a3cd2007c1dd00c60f24a3692c525ba4b84007828ea8db0024005955aa4771c1407a8321068a0d047978f31260e3cb44ee923b06bd1fee14787fb2a3951ae969820e991b04a4646545b9e7a50ac79d536f88ee2372969c17328c10c8e1919470a56b15eca3046478c8e3d0a90fc521243d436e0fa87930d224dba839cf35054a3cb2748d2d31e59226e31586ff0e2e3d0a44bc0690202037a43cc4ef1037172c79f4553903e206c38a810a8a9f147c28e85231e763cf47a292b528551536255945a89b7190c7a14165844a0c9428f806701ea032c2a1853d1e823cf404581651e560754445889709b613ac0898f3889b7147c2a641658116147c03393fb09b622049619289258a0a1c0ef81db07863c9c0b28f2889b7136c7a143e7a7f6019c79980f5007a01ec3e3929f07ce3cbc192822526d20a1c7a283c30a8614f47a08f3d293a077c0ed90db1e4d0f9e9fd8f3301ea00f403d87d111361f1c43c851b0a9e18ac2a98f450a8614f47a08f3d0116528c2bd8f271d22284c1f38f291e6e0764839454f8a3603d498e8f3d0a7a153c7a2546781fe0f5471493fb007a508aa30c16d1e4d4d0629593411e814856007828689b7127c29294a309b648547a28631056a3cba90ad46128ce3c9c0f29214a8cf15ec945c5cf1e81485607f8167142605aca85801b1e520f0c19e834906860d1c90a8f331e6e3cc47978f3f01ea08ac945546181b6150c7a0857b1e4e059c00d9222a84703bc03d53ff85863cd29fdc4ef09d638a48fb8f38a7b30d0c29e86910e02207c289879f0066461c177435f85e60d7a1efc3df1e69) (ReplayFast.packedGroup 6 0x14d42988f4110f63cf2009c3611e7614b48ae8f2f0c6202d479381d7010e018c05987e70fd24a24441884510923ccc1ef805f1c52004c00284dd02b249ea424c0b51e4e45747978f3506c23cec29681d70166021c03187e7251218c415b88991e5921161b08f3b0a5a02d479381d70166021c8ae8f2f0c6224023f2c3611e7602d4793810d004600a40f480e111ea037c79f85350a623d0451b8f3c8d9f1e4c766458d86c23cec05a8f27010e075c08680b325ba15ec7a0806300f215462e78f2a86c316341b08f2f0c9a3d0a1b0c0b51e4e00c41b081df26ee3d021b0c031005202d4793855107923cdc059858d0c561f9441883c303d23cd41b08f3308ee23b479f88f508ca018c4f48f3108223ca404389090fce089445a8f2d0d9e13821b0c3610a824df21b0c0b32a3a1f942c6862b13d23cc405a8f270aa20f2479b8f4506c24d4c043935c86c33d14018870506c120c619d83411e663cc4a8e89e88fcb00c428d84e08fbf3cdca328f308f9302d47938023005207a49c181091e6e4cac1e48f2e8ca71044798458d806213922a8c03109ca4df429f8f41016a3c9c28d81df0a663cfc47a80b30a723cf404580630fce4a243158f430c9a0a347974507a94e3d0a0ecc1d900f51416a2181d9800a0a1a093c3c9050d02d605a81d91e8a0d0c1a481271061076605a81d91e66049c19d8337106107662828f3b03b23cbc05a80dd00620a64274450583b23cbc26d8e2900c2049c79480b5068a3cdc19f8f312a3a032408681e90a5a295c0cd850508ce11a41108f2a8a0b5474417907287bf547431895991d21076601887c92a3a07640938f29010e02cc05a80dd006207a42708f3b0c6224041e1816a83b302d406e80c9024e3ca40958129016600c401180290162076c0ec8f411e6e489426d83451e8a38a479783df1e7621e42a843df9e8618fc27440b58062141c05a84e11e750d869088f3e839f3cf4315942a816b0d847a28029004607a428380df01c202d479b83df1e5e049c79480b30c6214b42828f2b039e1f7a282c0e109b60f541f5d3fb0aa238a21b0c1e9016a3cdc1ef8f2f024e04ac09480b30ca6212433983610e9a1a3c83092a51e610d8632985070fca1bfc38181e9024e04a409580b51e6e21244488f3d0052008c06f80e11e5202cc08683eb0b1a119423392531e660d844228807145e14123f2c1e9024e04a409580b51e6e21244488f3d0c56193c3f28f3a91231a34348858d0e9921263298507016a3cdc095812900623acc315864f1e761f942898f3c8fcb00a401181e90a0e037c07080b51e6e0f7c79781271e5202cc29287df039e3cac26d83d527f61fbc71447df810e24041e195a28ca700a401181e90a0e037c07080b51e6e0f7c7978065024e3ca4043812b025202cc08680310f1e1e4c3a68f4103b6194c79e85270fca202c51746538d1a250a2c6c78f07d60f2a283c50711ea3cfc26d955b1c51141e05a8f370a0e3cd41ed90dc8a0f146c1ef8f2f00ca049c79480870166006c3f287e7258a202c94492c30a0e3d1432985390a623cec79f863126da032c46f858c8ca7049c79480870166146c1ef8f2f00ca1f9440585071e8a4b1496180cb021a006c79e8a2f1e8214fc29a8f3b1e7e18c498e858d810238a2283c10d0a0d02d60938f29021a02d4329880b0b1a141e2a1853d0a0d1636329880b016a19440938f2903b210cc1ef8f2f010e04ac09480b3005e07a42c6862b0c9e3cec4248f310afa1f7c33986911e823cf4295858f274521260ec80b3021a00c411589e913ba061c29288250b0e3cf496887fb8a3219cc16f47df8afa1a3c348874d0b4222422c6c029004607a406f8653101602d432881271e5207641ef8f2f025604a408680310fbe21242c68f3d0ff64e34913458d824e3ca40ec8653101604342c6818691231e342e44849816a19440938f2907be3cbc0188129025600a401181e901be1f7c329880b021a3d041b28f2912861fee03286730d2226c479847df8fbe3d0429595271e751f7ea938f3b0a3e3cfc3ef85251e791f7e2ab87fa8ca702d432881271e5207641ef8f2f00ca021c095812901661f94329851f0a3a3cec79e864f2855194e0188129025602d40938f2903b2021c05983df1e5e019432887e50052008c0f4851b01be1f7c7a08849105210cc0178f3f07aa4d0c7958f3308d20d8438186531e76149479e87fb0c56277479886910af91fee37d86ff0d1a1e343a647df8a563cec329c64f2a4d1946011802903d2038447a80df0a6e3cfa05ac1271e52076421983df1e5e04a40598023005200bc0f48f450ca2038447a80df1e7e14cc29a85311e763d0479e86310efe163c05a88db1122571447b86730afa3cc205ac8f51e7e14d47a085311e7a163c05a88af0b6919467a286530ca11b56ae484dc8ca3049c7948087016607641ef8f2f00ca1b543f388b500621f7c7a086510c62139479d46518efe02ccae286730ca11f7e36a803127423cec7b183df1e5e18c40938f29010e02cc0ec8a5e8dab14b4294945a8ca73d141ef8f2f00ca049c018862b0ca61d9432886d50f93148c2968f3f24223cea36ac6730c563d1479481d90866021c05980310036008c3f387e5116a202c36a877f1e821f247e78a688f93076408681e9271a1722328c1271e52076421983df1e5e019409480b3005e)))) (q (q (ReplayFast.packedGroup 6 0x2fc7a085971e7a161c02f820f1e5e0d8479d80b51e4e02cc318800f265a3cdc33a83411e610a3606e805f017e3d0405a8f27021a02c447a951d1e7e3ccc3e4833d066e05847a28f310fee223432b405f817e3d0402f80b51e4e02fc7a08551041e3cbc1b08f3b0a323cdc146833b06820d247998f311e8a022411593c0851b0a341b283391e890a3605a8f27051a056428c8f3706c23cec03180b3258a1f2c156820f1e5e004c79480b313d2194a156c4d300fa5412146c5191e6e02d479380bf1e8202cc086802300520a3419f8f4506ca150c2e585cf0f26489426084451e56226cae882ad021514661b08f3b016a3c9c1078f2f00c602cc1e4833f1e8a0d9496287cb25c211142698f43099a07641ef8f2c888b02cc10789011e5d0f7e1608e28867f0a341078f2f06c23cec059863112020ce61b08f3b041e3cbc31886ad017e3d040098f290062008c01481e90112022c50a8f311e7a14ec2cb851901be3b343498eda851b083c79780bf1e82004c79483611e7600c40f480dd051a02240458f311e7a0d0c2cb85191e8a172434986311db62852146c20f1e5e02d4793806301664b14970828d1e8a0d0c9408f30851b0d8479d80b30c620a32107c0bf1e820f7c19f8f31068e3d1404480b306723ccca8e80b51e4e018c1a28f3703ba1fa444a86571116204c3f38827258a1fe406e810d03d2190c7958469041e4abc47595d1056238a2107c1dd0b921df410781590889195e0098f2906c23cec2c3859711ee3cf2321c0bf25150f7e05f8f41016a3c9c32b946d06c23cec05a8f2707be02fc7a085b90166043401787e50c8615460e885508fcb02fc7a080131e5200c40458f3d0dab14ec328c5970a21190e03184c10fd24aec1e18883000e0a8431588de87bf02fc1ef45b9804600a40f480e111ea037c29a8f3e817f02fc2c6d15d1e5d02fe3218f2b017e3ccc1b08f3b0b723d1431880b51e4e02cc79a865101d61632328c1df0af60032321c5b91e8a02fc79980131e520d8479d80b51e4e04340c7864306763cdc1e4931b10be4daa321c0bf1e6604141b08f3b0b723d1431880b51e4e07a432187e507923cdc79a84770441190e1b08f3b0b723d1431880b51e4e077c2bd80b3001916e605f8f33016a3c9c0ef83611e7615ec0098f29016604340f4833d0ca20d9496e85b907923cac79b847d020a063c110436580263ca401883648b7302fc799833d0ca202d479381df06c23cec2bd80b3021a4abc0b995d10b1b0b0c71440bf817e54121e5c631001902fea8e80b51e4e077c1b08f3b0af6004c79480b3006200343188f451e8602fc1b2c08901163cc479e853d0d22065c28c40bf816a3c9c05981df1e6a0d8479d857b00263ca4096810d255e4b740b983c307923cac79b847908060afc791400da7a2003426e401386c23cec05a8f2700c602cc04381d722ba3cbc2dc8f33017e547431580131e8215ec29587e911061b52009c58d1e6e00a42dc8f331062008c0f4951d06ca037c05f80131e8a457479780b502fe45bc1b08f3b1e4e00c400d87930c86149428f93411e7a3cfc1ea8e2921f63cac33188e10e2a0f0c71583ca8c87004c7a2858d1e6e1e4c01485b91e6620c401181e92a3a0d9406f80b51e4e075c04380630166043497d8807030e161c766458d8b723ccc8ae8f2f016a3c9c1e4858c8b73004c7a2915d1e5e02d479381d7010e0d8479d80b3021a008c01481e9067a19441b280df112e04140848e291e563cfc0b9851f1e6a38fc2608f4107860f249b78f3686cb004c7a280b51e4e075c04383611e76018c059851b0a7a150c29b87e91e7a3d0479f888306c902fe0098f45016a3c9c0eb808706c23cec03180b31e66547442287e9110602fc29e85430a6e3cf47a08f3f06cb127c2bd832b09b102fe799951d016a3c9c0eb80b3010e018c42287e9116e4bec968915d1e5e190c79a83c91e6e0f0c41880131e8a05fc018801b004600a40f480bf1e820d9479883cb22ba3cbc11583611e7602d4793857b03ae02cc018877d0b72161c2c787fb1e790d961b08f3b016a3c9c0f4817f00263d1479988310c860f0c8ae8f2f07923cdc79a80bf1e8215ec014802301be54740eb80b3010e018c42287e9116e4bec403810d00620d943be85b90b0e163c79e86910a310d96643869106c902fe014802301be00c400d952311ba11cc98a80bf0835211605a8f2722ba3cbc32183c91e6e0f0c799883100263d140bf83611e7600c400d8023005207a428d852b0a4a037c7a08f3d0f26548c34883cba62a0f2a321cf331062457479783611e7602d47938023005207a42c68f370c86146c28f934101be0f5471488e11e55190e799858d1e6e54740098f45016a3c9c0eb808706c23cec059810d004600a496e857b1e82489445595230b961a7c2e7810b0b9a190c399458d906254748ae8f2f0b1a0d8479d80b51e4e008c01481e90a36147c06f8f3f02060f5471489371e5520c6a8e80131e8a457479780b51e4e0d8479d83491e6e0f242c687318a56147c1efc81b1e81004e8ae8f2f016a3c9c0eb83611e7602cc318852d00260f7c799951d108a0f244188f3687bf004c1b08f3b22ba3cbc05a8f27066e0cec7988f3704560f2439888451e82017e47a881a80270d8479d915d1e5e18c405a8f27021a008c01481e90026038447a80df1e7e) (q (ReplayFast.packedGroup 6 0x18ac039820b09c63cea001c4db1c5251c400280b11e4e3cdc0ee84db1c52018400480e10002222c3e3800f1e72000c0f4927b25a63cac79a82a500ce3cb2007c4db1c5200fc03c4001800a3cdc0588f27001203140018089011600040058f311e7a003c796823729c23ce403c87c7253e049c8b88f2e80f3002407084db1c52000c0f4810d00ee0f540ec400f81163cf400280b11e4e3cdc004800f1e56457479783c9099a4a7c3e39467256d003e26d8e2901623c9c0ee800901c2000c0f4817308d24c2400787cc800b00142c640678012032c033406f8012038426d8e2900c23cfc1ea81091e5601e47994067a8ce141c79d400581623c9c79b81dd0012038426d8e292b620f0c0588f271e6e077400480e10196136c71481731e560f540828f3300ce3ce49e68f3b09de0014000800b274a510a033c03f021a13c498c87c70016003694f82868013019c79d800d001214fc0f58f408013019c79d80b322ba3cbc00680b11e4e077479b81e903ae3ca4047806f03be3d049128f451e86002479f870528ca3cc4192951d02aa1f3c425835f1e6a0afc796415580123cfc0338f3b09b638a4086948e801b002479f800d00ce3cec059915d1e5e0c9426d8e292a3a055479c803f09e24c64948808b039d05560338f3b094e019c79d84e100123cfc00680671e7602cc8ae8f2f2a3a150429c8f451e7a1c1404584e50c5605849a98f36821b00fc2789422801300240338f3b041e043479e8f4500ce3cec29981e900de0a340aa94651e6219d48ae8f2f001a02cc19289dd105a22e499786d0851b043479e808b00ce3cec299800d00de02cc8ae8f2f064a54740f4828d13d205843ef428d80ce3cec107c62b07c9058600680b322ba3cbc192951d000607a4146890082ab3cdc0f081d31e821744795410d80ce4ada006c0b11e4e019c79d806f0166136c71481e9252e3d140868f410a42149c79f8f3d25660034a9a410d80ce3cec9db8f391036136c71480bd00ce3cec059915d1e5e14742788f3d021a50aa035c3c3000607a40aa946080cf019c79f806b000607a49c38f2b02ce3c9c0ef85d11e8101ae00181e902ce019c79f806b00123d12035c0b322ba3cbc79380671e7e0c94a8e852d079615ec9c04067899202cc8ae8f2f064a136c714951d03d24da403384ef0a3e3d143f7862b1e86058479880910686037c0358f27041e248c002c06111164b1498c87e30f8e4b84002807d02b20a1a107c1dd051e3cda0b0d15d1e5e136c71480b3064a147ca8e84ef0fde3d0c31593691e8a13240338003041e3cdc1a48161051e3c9c9cd808f1e52076c97f8f40851f075c0ef8f291e8222ac389870d080e1dea0b0d15d1e5e08ac044851f09b638a427780b3064a5474030800303d2222c96287e30f8e4b8403e828702b20582107d15d1e5e08ac044851f09b638a405983252a3a018400181e9041e4b149708287051b0f240b0420f800607a40ee8160816702cc799420b89de508a0ecd2d31e55059619492c480cf3cec79780671e5a05947a293692a09019e192806711ea146c00181e9260e3d1429e85431e7a3d04045849f065607ac3f3888b258a4a243e392c31e86136495a83c303b20f7a0f5c1df01623c9a0b2c325069a14f479e85431e820cac04588f50a3603740f481651c5200f41f3931903aa3caa086c547064a547431592ad257a3cf205fc5f30c4d00267a180b31e663cd405f82b31e5e0afc0818e291e5a00f419280c90bae3caca8e87150a6e000c0f4810d04163cec0f580090c5601ec37d87c70ce64b8c0b394511e4e3cc447c855301163cf2105c64509c60ee437d867109661a843134009864a547400181e903d6134c0b38f2702e623e498480090c1907ae11283252a3a000c0f48289253e1f1c984817302c3059c793410d94564e0205fcf430e2a02d629b855881670a3c7a140b1800607a40b3405f8d460c7a011c1090415004ead88f2e801f2064a35400d868e0d2479789371e6d000e01883611e76004c79480030a3614ac29280b11e81000e0098f29016a3c9c059810d004600a40f480bf1e82017c007800d1e8a0d942a180df00063cfc1ea934d02063cac7998e2902e61fca001c00f017e3d040068f4506ca16e402f83611e7602d479380b3021a058479581d100064abc9d38e2882c3003c0068f4506ca02fc7a085b900be083c79783611e7602d479380630166008c01484db1c964fec7148f330fc60584440888325121f44282815500f905861b08f3b27f600347a280bf1e82017c2a180131e5200c4a5180b18ca23cf2006c00f017e3d0401180131e5202c4799934d1e7e0d8479d820f1e5e18c42dc805f016a3c9c059800d03a23cac26d83ea81630d8479d820f1e5e18c405f8f41001e16e402f80b51e4e02cc0118029001a074479584db279638a49b48f3e801f017c1078f2f06c23cec05a8f2701660a3405882ad1e8a18c40078f3706760d047998f312476277479f882d1106528424c8f3d24263ce2058c0dd00be083c79780bf1e820d8479d80b51e4e043405888f52a3a3cfc79987c9067a0cdc0b08f451e621ff431881ea855b017c1078f2f016a3c9c059810d06920d0c79b8f3103ba0f2499c428d80be083c79780bf1e82004c79480b51e4e02cc08685971e7a022c14682ad1e8a0d2479b81dd26490ab614680131e52) (ReplayFast.packedGroup 6 0x252bd31528611f562dd859e80ef00ec075817500ed1f463ea87d08b331e8c227806e87f752e422883fb0b3128de3cf9478945f1d2c2b285672b3e0612515cfa31ca127a615689a6936316f44e6496784da073a4a1c5bd0a5924de2a3919892471d9c2de87da91ef19b4a6848f588e23c3443487372a8d20b6336882c91d714f428848e988da4bd493248e380520532470cb4b0b4a347246fc25d04d600d246dc7531fa10a361468b0291933fa49f0905691733db42ba48b783760a841a3948c916b544c2cd48af8aba16ac2bf48a18eae1d44671489b94021d8c68348958d4a42b2093c331024d22462278eca90bb1d4c83246298d4a18a2421c02f1085009e3028026905b20b442e454f80d2153a1ecc79f07b1031621680c480270424009488d87fe399a11dc5f912cd030611d80c0911703b445048838a7a38aa440c69f28e5008601680208b731e842dc44db835e136a43dc6a127251f4e34f87d290f3117492b485f884a4442425d275152d21261cd8c90908b1d548614843803637b2418c75b2bad20b6aa0959680430064010481b883e4b9a2e3c5c721992066253907e9027107c99a480f83720b4a3fcc0f9266d05763fc92e1242a0572348c0570952131a1a1c3430d224f7a405d581233513363a0874909991aee0a3814109490d4e1a986bb0e11201e356928c8fff1a9c90647fd82b20d7a14ec29d04891fee14b829b0df51fdea3a876e8fe7150c37e47f194260fe23f7c4eb0fc51fa6099835e8fcb0a6c7a347598d6e1d64389415382ae054c94d47e38bc218d23efc6a908520db47d047d98d2606ec20a47d58faa38743608e208fab1ac435b8e188fa3387c71386af1c491f3e7ed8ee6813b20943ea809c8f9b07540e989c48f9310940c993168f27108c18f47318d361a541a186fe8e331ea4464471391c61c1a2c7c58f1e9a3d2a26cc15909b11b7617682448da342cca1e4693868a0a8232cc1ed08c9195e2d28bea8673114419c40bf8d4202fa0bdc251117e213c7ae860a80c3018c030817a8ca713eca03465186f21252321c1470ae64b7a31dc1930b9118363c985431156126475945d18e321c443bd45b98eca170437987948b331e8c247848d1c961e5a2c7c0951e9a416c17c90748b1b4eac270457b819242022a9c0f901591546358957a89bb14ac2bd84dc8a9f03fca7d452d8eca1e62293c1c700a60712292c05900aa072228ec42305ce3e444a28f8a8a33210c759841484ef502413b81ce8a0f10b413b8c2c8a0b04840cc44e380a6406a26dc12103c6066226cc13902ee1ffc92f44cda7561392260c4011f6512ce2b58569241d12663d2942c88f31a6c29e9520888b1a7c3518380880f16fc6ec43eba81218921f3c6a305ce108c18e43df917e213ca7f860a865737ec78b8df6828b051419543d98db21e5a1eac56522d10f2e3cf83691d1d0dd63d386a706ea1cca1b2c6dd26fd0d8610193f686bf1dcc0bb87c112090cfe21682690fe10ce6213838f29d60fec978848c865709d400743239c861052187c7551b390ab6018801f029901b6049806d068e409a147c0930a76522a035c06b1f263dc41798f86851b2ea409c8c9e850b1dd43bc848c8483134c31d420f8f5210aca07420b8f5212320f5c5f90be619c20f4c6a70ab107662b187510b3107463578706839f1aa431341c38d5a52320c2c42f27dd0596078927c82c310bc3a28743029215d41df84bb2461055635182e70d3504360a59119001d031613a814b077d02f60f18fb302420902059c6a904da39ea058c52103c2222a03ec349292101e6078816480df10ac24840078a4203a42c78185101e202c44a87d90a02001c04d406b80d6452c17b910680d70be417a910080cf07b40e14013867a1c6c1c04011884e53b2004c1830dfe14f434d400381d64f12000c58d1e6a00041928f33058a3d0a000c0090002000c2a783d48007000426d80030012042c0088f3d0e624ada008c5272701000e0088001017a02c4793800901c2032426d8e2903d20424082830f1e7e3cac7a28521000605cc7a08f2f1e6a4dbcad88f36802300041e180111e5e153c0588f270012136c7148f3f07aa042479588e11e6500463988f3b00063cfc9988f42800b1964a4440038e623cec29085231e823d1432c937a80030014797800101623c9c26d8e29000605cc79a8f2b07b20a9423c8403001f0e4479140038022003c3e392e301623c9c0eb8f2900020014797936500063ccc2088f3120e6089c19140118002001479793650012038426d94991c51001626d8e2900223cb4112800901c2000400987c7253e0a1c03392e3000a3ccc1918f31051202c4793936508220a140eb8f2880cf0044796822500261f1c94f82870002002407084db1c52018403593651115004e0088f2d09b638a401e80b11e4e002407080cb00ee05cc79583d5021a082ca718f3880233cd415f8f42801f00240588f2703a23cac1ea81df1e82038426d8e29002201f479c93fb276e3cea002c00126ca000e0588f270012041479581d102123cfc07080cb09b638a4030888b24f61f1c01f807d1e7213bca71400181623c9c00480e109b638a479b81dd00023ccc0828f2b02e6004ca3780018012038426d8e2900c202c47938f3703ba000496292e111161f1c00280cb001e3ce40018f2f079256c4480850500de))) (q (ReplayFast.packedGroup 6 0x109c4b083fb16694c1e05e893ea5f711fc3cb493f9a12359c97d893f260e1dcc6b45307920e21bc55f8be7260b080c27e493f8b4a1e842118d69157e357c1b085bd280e10cc296893f27b21e6a97dce4316b14bd61568ffca097080c82552f18d5a42b2974cb350b4a32f213ac42d0aea3e4c2b3856504ea098c01a419f86ae067a973c0c927694b8e1b1836f01bd4b7e7bd85dca5974b5c18a4eaf9eda1532747c0cb01b608821f1c3e305950c463b38e8e8363113c188830d0b3206c475751e7a15e1a7279ac19327d24ecc79a8f3d134d390e72191e71ac24b2c6b451e798be358421293610d560e448f38185048e35a485f8d62a5a712ec73ed1cd21a5390e969842526c21a8c73e839708b6470c7219135942644d273ed3eb1ac235942f18e7d1ad232e4ac28d5c9cfb178c6be830f197a39f43b952d398be3e261c88f88913f1d8c44f52cf852a54c2903d20718e94b2eaec8be6a56f0b4495b82cca57b0b441668051256f040404052b5a17e31921eac74707a9225e166889705a14ace8fb804b03954ac695092252676037a957c04b06220b3a8a5c0d9229548560f6933c86ff0dfc3d192148e371c6c9795215a42a4724ae152ad9d964a2e1bc928aa54b25a40cc839f259541e610f80de817b02f47aec5bd1eb902f6227888f080202f48c74f43939a170c83c40fb81f602b226cc20309b127c64f88f429e4727c47914e4d93e23932773c9f11dcd3ace4f88eb2945f27c451748df93e2237a409c9f11025295e4f88a568d7727c435d506b93e241aa321c9f10c85141e4f8850687d727c41f544b393e212ca13bc9f104ed0a3e4f8828ea54327c4a0044a593e212921b2c9f106c94a7e4f892b28a9b27c42a6529793e25382011c9f1004501f64f8807c993b27c464e4fb193e23ec2948c9f128114a2e4f8933e9c9f27c4727413d93e204f293ec9f12775468e4f891a2a4f727c4958525793e256728e4c9f12391217e4f8885e8f6f27c43db505f93e2417a4a8c9f112a141e64f89078872727c41c94c5793e2315a929c9f12be5316e4f88c5aa47f27c4acf523b93e24c52918c9f1265148be4f89464a44f27c4a3b4a2d93e228b2912c9f127e5487e4f893d4a42b27c492940df93e2037a01ac9f1006947f64f891fca0eb1b641739074a427234c4655075a0ea1e52907c4250382126401343f394260fca8f4d0af255524de0fc8936a3cf0e443b285b90dd217e42c68e5d0cce0acc154922c8e7f16f4add873f0b3d47769148666a39f1e7ca16516b8db245aa8e5d4052159466e4f887670fb6118cae05171885e50b28b7c6d90b7a45ae856868d26a21d0c44084112b7545761ed95a2a2b727c484580231fd1452e4f880db1ef6500289dc79f1e890ce63b38338a0eb4e4483a888087f727c43b383fa9dd727c43b287a11dfe16e43ed86ad06923baca0051378bf21ba434e51118b4a357a79ec4231e790cbe173832f02a9441e26295150ae93ede4f88e651f6d440605794ef00a615d287dc42527ae096a878c1491e994376099800e91cb2394a5250db93e23acca9980348d1b16f43a387410b361a3485650cd8d0a1e6a5f4cbd914f22fa41018b0ea17b42bc3a650b3873e0e440a650af93e2479a856c5bd28b10eee4f883baa10327c412f959f0bfe3b9a83fc45d0de21e5a83dc4fd2a3e529283ac5ff2ac941ce0518dfa83870b5c0e14a378d3e28da7aed2c10e861e8c227852d0f36107c7ae893ea0cb1ba4a8050618d461dea82dc9f1129a4f9c1718eb2a0a317e437486970eea540281dc1d30fee03dc19a852301e64c12813c1092655406e08f8166991b32340b3500589da44ea74bc5e91d2d3fbe3d394269fd31ea421592ce9f273e4c1df4f9982923e627edc6a30d2d227e0ac8385113d3f4635794a4928f10944a34fcf8b0e14427d1c269001d3e660c28f938e9615d27c5c6a924193e2613481849f0f080c3fe4f838ea61abc3fb4f718f4254227b4c1491f653d769ec859a9e9b173caa445818aba16027a5c5750e960ef27a3c5e109a61824a1c887e9cd339a427690509e8b1a9c94749a18bf21ba476d4219843226827a1c74b1d663d06176841a9e7f016ca664f3d8d460b9ca0984190e920e5c0fa877b0f164aaa79dcb3520f62c9279cc563025d3cde41c86109e6b17142654f1d893a3c748e791dc9e671f448df449d893a40147894f31840e3c34076817c9e5f16a42c246b38d6615243834f2d88b60f62001d01d1e3247a48ec90f100064292726c08f1c99039e0738f9901ea3e22073c0e701d245aa795cf9b034a435a2c9c5930a763da20cfd0c91f26067c8574f298846105269fcd331ab616ac69f48a18eaa2282793c089010a022c7c14f23a3fa15d278bc0310fe93b9e3a68eb38ad615a401a447d820a11f41c04e91a1ea43b431890bc9d1f1de43ba845b238256343cb4e678ede23f446987f705e619e2725c7530d5e49dc64f90bf0fee240c41787bf01ea1c1a721c6a30d4e1dd48e0845b0ece0b8423f88929c7f055429e92aa9c570d3481d4e298aae1cba70ccee30e0a3c726fdc42305ce4c3a191c323083937b629e941a99c7065c2b58130993f49dc9ed93729923035ca034c2da3a6456c33a91ca947b07540ef905680d301a40268a3c97d32fa453c8bc5176613645874a97a36252c489b4a698bfe143c34e4a5f9fde) (q (ReplayFast.packedGroup 6 0x72a9b5c5f12a6e129c925536988b64d963b383f9052e4bea230c4610dce4ee29a1c4c326854d762b2856708f54d663d4920aa6a70db47f4534d872e4a4a919c6a9246511ee1398261006911ce239847aa68717c42629324a6833a3c2ee533f8906177299ec5bf0bb94c562d28daca1c74c548714f45823e04847a24e3b85de0cdc71d533b8ed21b8c14f865e81af526c06b5021a0420c6a99cc4c525213fbe1bd8feea66f1d9c8e083b31af1118e3b384630b861e6299acdb7252636e298cc2031e1915fe35693b8807b080c900890710de11b421e843b120a1f0447d889d11fa213c3a9813923ae04dc0be8f310cca246439e803d27924c6426a85af0afd4cc683582cea65f0dc40ad45a39d66168a996c41f089253920c6c2130856063401cc527254e00e2995d1fd0e994ca62b1874ca64b47f464e531d81721cb286cc77921b14c5622b845901bd4c26509888e87e70e5c1f943db871e0f6c0b3811f0779461e8c395b89b07052c6c1492f872e24bc1f9c3f3016d4c1e06f85571d3145c602e943aa223197c33085fb26ed194e2d486529253284c49450fb8a6616326c1c143006935e63d0839708b63f9c1fc85c31426059c20e802f2a5d2036224880c97db1d1c32f4b618f4216f47f34acd872e1fc4a174aaf8b76166c84585090a1a3ff24fdc397084a470c22d87f093e7116c4a346f38dea1bcc06f49ef828200d2433c44907fe408a328d147275645a22f3c9f31aea32e468484b7821a158c210849907223c1c50294f10d5a16a40fc859d280e3a640ca922926e23ff401984b71dce1dac4cb959b2b71089e16b8726808b01147a782271ac22f9c8c98c5e808b011411395e9040911063d488f30722107c91e8401248a065492b8151843e194204bc8fb240623f446985512a0e50ca022cd671e9e089c1fd8d610ea2081426084410d7a1afc4798391083e48f4200826f04be091c7d980af23fa51f490481430976177c2f285e707761d343b595a510ce3e6c8448085008a32e45f38b59157e025c0a848678f52107c15d8649092a123425c821f0a162542220c7a9083e219a113cd6707f63d3c8b888fb2406240c3df88fd11a622fc1788d61040a119c4fd88771aca1d443588e8529821544a1987090e0e1484113844101ea27bc39249fda0521c1a4fdccc5136a26dc9838709240a128c383832701ea4f0a4f8c6ab2bb5257e1c8840125f1219e20093588caf52ec2d6c433232113060a484c0840b32e42d68657159a1d5c93288fb120e480c42c886f13e2257c4fe89fb1a2a319c5b284391e0e28144338e9f29e211ac29781df040a56424afd26511fa213c4af8b4918965314557495fa4ca241c43788fb10b2480c47e884f0eae10e47838a051da650cc474846b0d5a14bc87d81d51ef2497c9f281a712be44724f8cd8313e2343a566c3fb18d60e1456646579a1232e42d68f4f24ca241c437865716ca53c41018ac88caf4994483886f087227142d492050d5a1adc35888e92bba0d5c32b900117ce04344798b6123d2080c563465797da195c5874bed96c216946bb94351af12d865b0943516c527c621c9265240a241c35686b70d6221bc6bf8d812bba50d41ab8bec8b5b4c246b08f4f033632e41fd89f11a12499447d92030eae10e47838a050a5e44444fe89fb1af6319c2d688670f7a23a41948164a223499447d92031e0e1ab421c890710de1d5c7699433263a43ee98a9111176527c60c984250eae499447e88d313e23454625919317b24c9421990fb083213ec16b82e727a6344a992d26511f6480c9028e5128661ab468894351a2527c647d920311fa234c42781930042109450285a927ce25344a9874b05ae13ecad5943127a6079c90a8527026627c492f8c74a63b499447d843910b223f442787571d7e1ef492f8e9f11d209541ad810f82de043a98acc65286a31d2984c391030a091c0a48d6107f6008465c8757261105161c881452826063c8f44f4d9e9a4fa2878d0f127d14c26a3e84bb145e15d2983c6ad0d6e1ac4660943519853a1e2138e869e9f0fec6b54b5f96be343c7a78ac2a5db10cc1bd9190a46b143c34a51dda01e28ba3e2c7c510992da60ac85ab24b12b363ab8b6918d649cc09c8acca3231ea410e806ea2e31dbc9328757199144461ab95dca1831bac37680de8af300f42bc5075a3ba4f1a4f4c9e929353d1605b83f89ce33b1c1fc49ed9eda3c8a2e8c1ed09950fee49f83fb1ce2113c765841f26c23d7424c881b0ba20dfc97688b9825e066428288b88ba3113c20f879f0b8627b43cd85d1092139c61fd945d127f24fc55f4d75a2222d62560c79f20e924fe6b483fb0f3e461c49f85a51582390c6ba8beb18c20c3c12891909c8745bc2de8c9095830fec3cf9187084212646b0911117ce35946ae8d090b7a1d549008203139a501c47e8f0d1ac613ec46990bf05e64f4a4b0d4d9280d24fe1fd89f30f3e24fc4b08b6716be2c948c38f43161e43045b0496187f6483c6b0493f96b20fec3cf8f4522e2009c6b043fb9c8624fc6b083fb260e25846b4875718be505455f49f58eae3184a0a8ac092c32d9c5928757070a1dbcaec88fd161e213c91a86a316c6178c86f8e7111dd0fee6b0893f1c862584a5c85bd222225841fd8b67164a2234aec8b0e92c33d7497443fb92c216942138cb929720fec2de89f492c3) (ReplayFast.packedGroup 6 0x23f445f88fb2406241c437820107b6216446988f30872028478d8a052bba1f342978329071612dca4c438b81e25304a7e93dd0092447425e83cf079a0e2c1c6806325350fc6450876d11fa22fc47d9203120e21bc1ed88f31a3e12dca3643db9b7e34a46e694c1048e2de46d48add040f003c0ac82030fd108062f38d6a80e708044338201071e1da41fe829b07e20fd40f8843300e60f6c0b38e6f085e00a409595110eda23f445f88391a8a2bbc1b08b94840327c4039949d0c1e1dbc47e88fb117e22744798391040205248788a2f030a3ecc55e8e1319e22bbc6ee88311bf10806039949d0c1e1dbc47e88d328ea204431580450402081c67e8cb315522f4c5a1947f06c2080c12384331e1a003c447843f85f204cc0bf81ac840f1dbc483886f11f6216421f8b8317462d5458d8a7117560564a3f80a11e3610e4aee824b0d8e1f34103958e887f1dbc483886f120a1f0447d889d10b2480c47e88d30b4a250c5f08d5113ce2ae46ac8d311a7a51fc86f815903b2012412584bd02661ff40bc87cd01d613b40df85850b0610fc2d789618ac24a6a4a1c94306c20f4421c81331c46003c123947e92872bf45758a83160a51fcaee8a0505e616a44b043d186c2080c21c87fd1be108066788d4512862e520d0c4a5265501ce039811d871e1da41fe829b07e20fd40f8842107b5025e5798d4906c22e62039c045293a0bf44f888a10eda01cc483886f012e32c45538cef17a2009c27e82031681025e48187bf0d62025c65694a5179901ce450876d120e21bc48187bf139e274c013876d120e21bc47d889d12061efc47e88bf13d62adc697897d13ca2f7c4f18b53106234ec2b180730266003c55e8fb280e71db448287c111f6227442c89030f7e23f445f89070ffa05e43e681a1040201cc08e84f109da1c1c0df877f0b090476308860904961ce439d85e50b0604741e884cf087e4a6a55ec247076e3cda4f5c439293e47e458c83611501274e6118e611a85273e3b688fb113a480c47e88d31ce60dac04b84331a563e64495883105ae48f469b42fd808a27c4450876d120e21bc4e782fd186238445808d5509fa009c1018ba6939f274c5eb89cf196e0d5c27e903b08d50bf6450876d120e21bc47e88bf05fa3ecc9168149048e5304a5042fd872210840fd8027030a37845798c271a920adc92282bf02b20d5ca27907c83f722843b689030f7e1acc483886f120a1f0447d889d11fa234ca5090df28fe178c9ee84bf097a091c007813305fa2af45f289eb1a6a2d5c1258e6702b21ff435a8179040207ec276929b0ac2160a17ec8a128fe091c00781330eda241c43788fd10760bf458f9055150e080c1af42fd89fa0d5c235843312560b5c17e81a916f152865798c271a924c145cc4e61a93e47e241cc5df0bf617f43048d83107127f6483886f12061efc1ab8e6129491c9e3ab876d12061efc47e88d328fe178c35894e913fa1c9aa4fd5dd0e0a0282a4ec4212a7106fe0ac81bf2975526e22f8a230a590eee20084270e96159c2b283baa9332dcca48c5a51b5d523e27e8bd0a91710442328a230995521684581931d994dd69ba847aa8f30e14a5d5467852a519aa3bc1350bdd3e665768ab3296e2bca2f7c85902b252ec1e9822506620a2441287af0bde157c45447ad8b7216f43d6418d818e063264dcc7518aa52dc64d427b926a3de409982470aea1d1c312426782923e642ba827b04cd4a862dc87a11dfe1bd4950547594b64f745284e2d9c5a31d2a39c1591d3d51c62529328a8df05acad181e5091d51b685a8b6ea8d716f4a03546785c60912967d2cf23f951963d1844f0a59518e5b78c71274a4ee2a30c7550eae336aa2ec6b11c15516e2119430a6ab1d0c3a39354a59f0b8c96754598a6e1bf2a29c1ed0f1551460c78034a0231d5c3a98cec9edf0dc4353842d1ede06ec1349010a7ff1d4c9ff543b873e108413891590242003a671c39f19c5508e0fa848ea83716fc8354bed8cc23f0c2cd874317d94cf610b933c8cb30e44210922d281e1964922540f8722108491693df08295026226892a9aff44c40138d7ea80b1a94a00c421282d4ffe3aa875719b94fee218818f0bb20712810d143277600d218bd021062d22d63a088b4a7e715b4a428f7884cf099c8fe53ef898600d291ed2950ca619ea220c391083e4a1c200923d08823ecc26d924488830e4420f837b250e3a1c20084412722085c92986e10e592d7e1fd8b5f1b0d4f6e6d28dd1106236c29ebcb750b4a36c29e4c5bd27914f562b9800e928747fc483886f0b4a37e457782031e3611b470984330f42250a9e8cecd0bb94f2e66a8c77278b4f145ba53c9881e1f6a9e2c757282a2b629e1c41f0f521d94227881b1eba4b043cb92a583de4a929e0c40300960b529ddc19727514ee62d28ccca753158c26585a10b7627a29d3c5a919214e963ab941515a51e0e3a88782a74710e4aee954b28654e86210892b248a07b4acd46c98e560a8c394939d0cc1059621c80a1138a1b248ff890710de02842978f1b2bba07540b2539b82de3c6a9c9d23f001d4e46064829927f94e36252865ea53b0e1494e5387872e1d329c1c7a1280545d622d9174a703284c8ba48b58e8e16f445a90aca6ff1d543a98c80a6fb032c1c05011a0220b3a9b7c5c101bd4db6a4693790dde144202ac05500b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc41c81a711b331dc27e8bb490732c24597883907a31d943d089fc851717c42b9856f128649043a68765096d08a641080690c5608a41458ccf2bb22f1a145c7271ef224d43ab877311f64e9446c422980e630ec039882126c61db447e88bf04520a2c4d58a911656314c7a183610872325a145c28b02662c9c6268a8d1f0e31b2114c82100d20814039862b0ee6241c43783d1145e08a46788bcd154632b49828b3c84531dcc483886f12061efc47e88d3117e5764a6094fd27ba09345e98bc314ee2c2c4bc8bc904aa12f4359924d06c2080c09c8228945f1dcc483886f11fa213c47d8757126a411439388d90272069c5778ab309fa29f246cc04710b20e1446b8a6b16fa2364a3b47278ee623f442788bf0bc64b4ca7e43d18ee6241c437936313a60f445dd8a91165632549828c5287a31dcc483886f11fa22fca7e84bb07a204cc2ba941f0e8628bc3d087270b4a069c5dc8c8f09fa3142517c8390b4a069c62894f11925274e61b8c45175e2a249828b2087a31dcc47e88bf2982178c483886f07a21d943d087270b4a274c62c8bb118a24bc473349d38f421dcc4e98a7513fa2a524e9c361040610cc3fe87db0b7a31f2393cb09164627f459743d190720f4462c872718b90f461e88a9906d62a521e8c3d104060dac27e8bc090732c8c597836b166520860398256845323d41af832702a501a6059807300d208a42dc89a704ae192ca35946d0bc61dcc47e88bf109e53f425d941f239a434c326d3b9166d192e9b1876d11fa22fc638828ba9fa2c9c25d941f0c95095e63a8cd315ae1d5c1c291d716e508a680580b300e61dcc47e88bf109e08a4123828b2982095c7af9045154604e459e428b8ee623f44278c75107241145538139168108a6805877311fa22fc47d88a100d202cc10289d304520a2c6dd8dbf199e0dac68f428b80e6178ca3f94fd097615d42ad88a9074612da114c073114202cc17884031fe204641144257992e310464a836b18a508a66df8ccf253a31c208cd0170ee623f446988bf11f618ac2f194fd27ba12ec02484bd0aea156c2b388a902d208a47df806302321ed4410928904ae24d41458ffb0c9a0ad480984ed1ca9274e03980b318ea20e46dc877311f6216475f83a315ae22848eb8b8116822d4ca398ba690731dcc483886f126a32c455388391a0101a6805842300d2006485990fc80d301cc15680b30266108c03482472482237c090923706164d8445093bb1ebe518c168d47f18e901a62b7813300e601a43b282d107060e2c3b988fd109e0e9c4e7cb270c97169463742d180e6108c2dc87a10eca100c3a692e5293622d406f836f05a201c432585a5277224d4637464b8ee624143e08a67166e554c5b5464198ea24d466943cda32a467c27591aa85a30b5432082ca80d302cc102856f00e615cc2018069079a192c4e782d08c971dcc47e884f02660e0c1d38c75096f31dc6268c3b06d631ea168c56f0e9a190416843cd80e61d1432589cf05a301cc3b9890710de02cc20183cd05960d3436382d11b7e333caee8d1e85a304cc450834d05a21dcc47e88d313a6169425b46c788461b1a25bc2d7060e4f4ca0184fb0b9a501c25b8db493a704cc450834d05a2228459b8b7516964e8c5bc42d198ea24d46588aa726322d02034c2ad232a0b443a28749073a01a477984f109da46ac908919e85a30b444e7c04d01020534063812128b50b4677982d109da191c8cf49438cd651ea1fad00f18ad0f3614c8363059502d62d28ae91bae339c3fe82031a7501ce0398269001e052403980b3016a19b419f8269245a0b14007895f072223cc21694f702964b3c252874d28ce1d3c90e86491b060f343b782d711fa241c45f88d310de0fd42b984b909f6250c33d93d31b75250e56b8d2310732dcc66987e9840653c22f3c4b90e86198a05ac39100e609a4007814b11e610b4a7b84a5259e1d343b2874f0292257c19f80b3016a0dc41b783630ede23f445f88d307ea179c363d05d21d1179e0a4839111e610b416b82e31b0612dca45906d246216ec2849406896f51b49eb8551293102d6479807304d2003c0a592cf02920e4421680b50d4e0c7c02584e3263a0b3a05ac07304d2003c479814b02920e4421694f7094a4b3c3a68765079a0b8416b874f026648b44af833f016601143b788fd120623ec45f88d3110e480c2b980b507ea12dc167866100e2012c81b92d90102132418f80c709ee1dd4a2d85dd033216a425185e70c1f349466a8b7507a22b622f3d23d0e0a2b5c6918cd30412368a25bc2b10c8e3c742e58f7b08ca0f3c220877f23a647942768f24888347448f084ed1e410fd61ed8cd8879f46ec77e84ed236d0f364af8391067e10b420a94e71f2e4a8a166c29906c60b321c5c74b279256ea0d0d225038902d68c480810c9e02d478e411d8eca0682039c07304e219ac2f893d52a0501ce08e80730cda110403987a50cda18ac4798f4311421db447e8905120e22fc3e0886f079a0e2c6678cd9166e4ee454e8ca719a607641b08203298204cc219817d08e2091c8c380712a890f364798f430842505c1c8866d029228bc0c28fb30aea097c13782a5098e206433093a10e1e38ea1c5c8a10eda23f445f83f10716348c1c6d4c1048e2ac468d8b4b001e056409995a502960d7c05781a91ead0e2e1f888a10eda) (ReplayFast.packedGroup 6 0xd8410191d70272569c361931b0d8a05dc79888272a35190e354876d11f6216447e884f0c8620ac1c288d71086531456c484385e22d544b7816527062eaa415c2f1135e31644d6816527063282321c6a904da1db447d92031206233c4028a150c863de449a8da10b022b52402c5e9193e1abc7c182d70c6e0d3418a827f2b7d190e9c18c9a87a3146c1368277098613142b983d084ef10b4a7b827702963e4a28dc00b27fe1db448188cf11fa213c02286430a3620e44028b9315da531463a451b801619c43218403008a4ffc3b68903119e23f4469884f117e20ac66984bd298253f49ee84bf108632cc6228b4319be33dc554813709a60d8428d885c90874ffc3b688fd117e53f425f88d327ba530425e890710de24143e089030f7e233c35987ad18862a9459f8caf19ba0934101924d06c204e42388177064e054a415c76d1206233c47e884f117e20aca6094fd048e21e444d884309a621748cf827f09ca007c95b48439086320a44dc843193121e63b688fd117e53f448187bf119e1eb43938c72905731d449a882b108646547bf887909a6467a43ccb9b02722bd2421cf790976181c73e482b970204e45704643808a002c9ff876d1206233c321882b107333c46768cef00d2336a415c04527fe1db448187bf119e23f445f8cd30fdf53f466a87ad19a1190e13480450016190c40287ee9043350440ecd4500d234aa402d3ff0eda240c4678d9f1b7601a46db47ef97262bb46a182071bb51ece86e87fc8c8709a4216804500164ffc3b68903119e23f445f864329fa12ec7c981330f661ed668d8d2500d234823d9c7b31b4a2dd47c38ad88f671db447e88bf29fa240c3df88cf0f5a368456a87fd04062dc23d6c6af0fde0742321c6431a451b2670b8afd174637a4069820309761ad63fe81331f25190e56b8da321ba1ff41018b72828b23cc0a24641a9be416a304c7a51c51086621482188bdf1d5444d43f58eb622ba133c3f504cd0e2e3a2838a84cf403c133432f88460cba19cc7a3067111f619d847c8bcb00c4421457987f6361a231c7a108c5054e031815282bf15bc321411b8236057a23cc4790d2d146e032882a8a0f23cc92b449381b221e21e8c9d10a0d076e3ab9414800f076c00342cd94123ec2145c6a31f090a260ee849284ef274413b40e7a66649f2034c75f1d2d002e034800b2262039c9079131199d039e315877311f61d5c14489351ef2002c33680e70e4e28346cf858115a5039e03984030ee623ec42c80e705150a26005806900e608a212cc02718c508a69078c70801701a40058073059a08a4653807300d2002c166822901660a243b989030f7e33545e38ccb294a0d5c3aa86ad0d621ef412c8cd884f73dec0b54229880619ac059827b1ef215cc26282472b7a4adc3bc8299256608a416a922121ad04661148f0f05a9002e14482cd0232146c0058cce84b310cc7b8400b8512081416681190a361dcc47d862b0eae3de408a800b13c22acc2c08d2a801718ac0058249070a241c43788fb10b2480c48187bf11fa20ec12c85790b022bbc1e88f988b03011c42c838511ae51da2bcd41d14a1096656f8a311bba1acc92694a509fa1ad40ff816f12120f4a005ca7d0016302208ac2f11ef2146c3b987571b3e2b4c005c04711f621641c288d711fa234c09a81590bde0f4c00583771132045412c451b8ee623f442788bf11f6178ca7e94c10e4e12ec1d191cd11521d546654119859a0814144807300d2100c49a8ccf0ee623f442783a707121cdc1c18f5f048e246449a88d3117e4f74aec84bd04aa04640138ccb0282051c0cd8cd5137226fc3d986bb0fda519c08e8f5319b112de27891f8859b01cc61d8073051201a43b988fb113a240c3df8a8d26c631dc25b89a518da1eb4775815918de16a42c0428980e61dcc47e884f00d2100c63a82890cd617c405989790266440c28d8247059a56f4312897d0ef2533ca2790888a37444c82283a513920e0c2129374859b241c43782472b7a1de41668229291e33f2144c20500e631d43b9890710de23ec42c89030f7e23f4427862b0c82146c6a18ddb149a33bc5768e0d0eaa0e147bc8159249a04eca5d83d3086a10dc1168289121220942a4881d23f2096228dc07300d208143208c750ee623f445f84030c563afc12a824d074612f42bc851b004d15e63b988fb10b24c044be8ab7196227944f194b307a604d43da8331100912f625e85e50c11146e218813319a60b36a6182cd03f2175c2e78f1b25423732166c1cb038a012ca278e9d15ad0a2e6a18ddb19de2bb41c2815929763a7c84484331c223d8c3d0852c81cf04cc0398c7500d2576475f8255004e091c039840300d20b3421894c30452435c10a85d70b9e48940b591af0a3642240ef806312fa100c3b9890710de11c49fb834d064e4f04073890b1f3508a60cd81f903960714025944f1de615e4844406980e601a420182290cd60a2c3d2900d22a6450435280af0ae61b247cd90170d5a1b7c450876d11f6480c0d58b7916963c1c59b428b80e601a441082290cd60a2c2f88403107225e459b8139153925e67af9017048e15cc31248398ee623ec42c88fd109e19ac3ab8385208a24d49f98247026615d4a7792bd1f3609fc1d981ab07a6443c530815916250a2e9b1876d120e21bc4e9866b08060a2c80b8c4d120e)) (q (ReplayFast.packedGroup 6 0x23f410086a50cde455c272919f16e2134c5b54201909e2dc42f486b914e22e0c59793d702b2134c3b093a9239a513c7bf908283f7002c9ff876d11f6005405a82570a3607ec5af8f3b17d107ee3b688fd12061ae40fd876d11f622741008727164d08065358b7d28da05642698f2f192107ee5ca8b1b02f62cba05ac1fb16c500560058015016a08046538207a7fe1db4483886f1206233c6698cb9153a332c668820300d217a42388cd5108a1e941a686a50cde4632100c0b5002a09c412b800b27fe1db448188cf12b22d0459a81810d4a454c3378e41228650ec94840b5816a005412b800b27fe1db410082071a12002c9ff94050eda240c46787b4840f09c448187bf280a081c17e8be71fa2359a17ec8fd1206233c469820705fa0f16567806915b10bf610183610866003c495813305ae1ff49b98da4840f2b5410182fc8403081c5ac40b5878a005412b8201016a344a1e2c01504ae08045b142fd920e21bc6e184fd17f9081e12b80150402002c9ff876d11f6227442c8903119e081c5a88b4d14c617a403484d3218605645aa81bf0b0a1ab436084330b524bcc5ab420784ae0054100800b27fe2dc4a02876d05fa240a100c27100164ffc3b688fb113a21640fd8201040e34bc55b897d071b134c0df85850b0610cc2d4873921861ab43bf86b51aa9081e00593ff0eda23ec0fd80b584e2002c9ff876d120e21bc00781330296050c05a8a4b25222b5c5ff82031c8213f46e442019bc62bd41038d4a83f7227442c8b5314de2e6c5c0815909a616142c181bf0b521ce42198439108a2e9c35686b4802b095c0058015194e4ffc3b68cd3166e241c43788fd102222fc66794c1153a080c1b084710866091c2108391001e105c21f8bc683032d0c59c8069167d005612b800b0302005410081fb1a3e4ffc6908ab10eda23f445f88fb2406234c2d294c1048e1e942108391001e505c9498d1b1a5234741c681330b7a1c749f887fc84034ffc3b6890710de23ec901820127fe1db447e89050f82241c43781fb078a0f6c56985e906c210cc3d283f11b3e12fc85a43dba7fe1db447e88fb120a1f04483886f03f60f1490188d3117e530425e85a5086a29eca6085e90f4a10841c89293159e0f6c56888450b7a158c356859b0f3613ec219910927a510d612393dd04060d842388061086e10d429484b6897f21142de94d6896f003c0fe8bf6878b36dc38188d3117e53045fe8ad504060d842388f1b00c210dc21a835505e64f4c369957a83f71e949ff876d11f6227442c81fb16922d3c5a88b4d14c6178c2698159218606fc2c286ad0d8210cc2d4879b16ad07ee9ff876d120e21bc47d920316e207ec100c3fb040107ee533876d11f6227442c85e916d6134c0ac8845037e16142c186c10d8610dc2c485b51162169a00ad3ff0eda240c3df88cf11fa22fc02283c503f6348440e94fd002a1eb455c40158bd21db447d889d10b2240c3df88cf11fa234c45f94c129fa4f7425e84bf0f5a279c6988be10b4a134c0ac90c3049606fc2c285830d821b0c0f085b50ac200520fdc04527fe1db448187bf03f612dc3648a7d1fa22bba364c76d12061efc46788fd117e53f43d68ad8896f4ffc3b688fd0b4a0114483886f120a1f0448187bf119e234c45f820306c211c40308437086a12dc6dd890710de240c467806909fa302225bd4c129fa4f7425e82470f5a12dc294c35505e64f4cabd85290fc112de3d98c0e83f74ffc3b688fd0b4a241c43789050f82240c3df88bf096e2bdc53f8ae706d647e427e893703f512de10184b7184213f470344b7a98253f412390dd0ffa05f460584b71bc90f161e28b4f16a2392c5aa43c5a7fe1db448183c505fb1ae417e8a708d731efc46786af00d2529458942fd8bd21db447d889d10b2480c47e88d3170610841c884d302b2211494981bf0b0a1ab417e8baa8d6b1e843cd43c58eda241c43788fb113a240c3df8b17173a2dfc5368b9123f252941ab836b02b23ee427586ad08d62e842c282fd88661e84ad44181801606046918b7328021de456b82031b8236e406990bf0976091c35a8da283fb04cc3fe418184ae002c9ff876d120e21bc48187bf119e011435c818103fa34bc6a58d431aa21f8c26985e10f4221fc17e41fd83fa2bf44f58b0108424d820fec4210d9106069ff80450d721db4483886f12061efc46788fd117e23ec3ba87790fc61b244218afd15ea2a044a5894915c22bb41a6835313d650f406991f90496094ca5284fd09a612f42358b01048e12ec2a380f30a4607e40fe885d23323e4c94d83c9078a2ba4099856103021ee23f1c8fb113a216448188cf1a5e2adc6a58d4312fa354426985e10b0a1f8c43f81bf0b521ab48e28d5490871de43ba86710d922bf457a8a8115c247e427e835709a6151c0fc917d26f61772364c20308e21b2461184fd1c191b2641580d3217e12ec1238f930d9204cc1ab87fd181920ae70b835718511ae63b6890710de23ec44e89030f7e23f445f8b53174629bc4b5896d17362e045c98b1909fa0d4c92685e1217e134c0ac8845097a092c12981ff0b061ae44b04257a016095a321c4d318d9146e596872717210f46353842d282d095e1e884030a3609b400593ff0eda24143e088fb113a240c46782570c8633442f48805198a32cc6228b4319be2aa44e584d32186) (q (ReplayFast.packedGroup 6 0x34dc7bf81592106101c0b541bf8d5a227442c8a8b183e05640df8585086616a4979418983f61c9c40e41298eda23ec44e88591206233c47e88bf23ba05240ee8575097653f45598d411a5605642f4881d09a6430c2c287a5037e1ab436085a908661e6c6a440b5802a02d489880b504ae100c09481890bd2045400a800b27fe1db4483886f11f623f442781fd108a08a42698903119e01a447d889d096e38b40ac93eb0b0a160c2c48c8e83fb17a49ff876d120e21bc48188fd109e23ec0fe8229a08a497c3b083db0266156c26284c30233091c21294c3262e48ec959818f25221d343b593610c3204620fec7bf119e320c7e88434816b095c20181290312045400a800b27fe1db40fe820109a6009c2f488fd109e23ec212822924be1d841ed81330aba533c05a819302b22b92100c0271b3d07f620185e927fe1db448187bf119e19c4100806909a6211431c81fd004e05645774201804e080212bc1290312005400593ff0eda23f445f91dd029207742ba84bb1efe53f46cf84d31eda05a456981592142420c103c2bf001d08066048fd11bb90626094801500164ffc3b68189142a1db447d8da118e6080456a418991fa22fc8ee814903ba15d425d94fd1b6d04a608a801500164ffc3b68189080631d449a802702663704094913115da376c0ac84d3084a02d2094c385040e440c2728da309a604a484180b502d205ac7b187770052452a103c8fb10b2240c3df8aed1bb6308c3388e0d02b252940fe83d2831347740a48575097606240ee80d31b71077613882668313009c00782711c09045600a800b27fe1db448188cf086204540c48d131a22077420181bd008a3454136880483bb09a41e882670089062608a801500164ffc3b688fb0312070447d88591206233c47e884f27fe01141368267080607442f48805159235c4633815924be3a7c3b081331b32157479a8d7a83a328546328ac503ba35b20c4c8592406002c6c48d6f158e05640c4913107a20fec63a8e9f1b29062621880451b221aa476993611b29045600a8431037a04520b3ca15040e315208ac00b27fe1db400a811502ca074420188fb113a240c46781fb070a095c770855b031201a4269855d157234f40ac85850b52166c6ec81912452059c8414189831234c212bc00b27fe1db448188cf002a04540b281d103f623ec50a8207956a080469641d19206233c47e88bf201e052413483d104ea099c25d94fd104105969ff876d11f6227442c8ab712fa34bc1c68d4a822b005421881bd022904d63cf87fe822b002c9ff876d11fa240c46788fb10b2005409a8f89080610c4178884f022a074425b8385208a1c9c46b8247100a2bbc4a786a902ca4d8458241d1822a002c00a81351f12100c9ff84310eda23ec44e8903119e074403484d302b2160c2c2855b0aba16a49f38db083fb4224a5895a5103213920e8c2f10312320c51a8a390e4e05946cf81811be106262f4876d12061efc46786af03a2201431a824704da13aca3e8d9e822b002c9ff876d11fa005409a8f890862213c0c48af715260dac92f811515f506260c4800b142a4ffc3b68015026a3e2463981dd91fa213c47d90450b02497a0c4c00b27fe1db447e8015026a3e24218884f1bca32041b5925f1bce045608a81818d524d8209ac0150862002c9ff876d11fa213c7c4840318ea497c0998dc11b46134c05a812982b22b5a05ac8fb113a23f442785830ab647347bf9083007b05a40b581290311005605a8ca70016005412b80b527fe1db448188cf080604d4483886f030230e465d8bc5153626dc66089b5007a080c66484fd25d2390c66241818016005412b80b527fe1db448188cf080604d4103840303022a8c53b95d9151106069ff876d11fa241c43789050f82240c467884f04060d84238834d064e30ec09b813923ae0eac798817d02ee1cec123807103ba0b2c13f81810c72134c26889c325b906065e795d919d904d69ff8b0b16422ce459f8b41166a0604aec84d30bd22cf431c86350d4a19bca58915709c902d600a80b5026a31340ed8ab083f7313c62a806918b104d60fe800b27fe1db412b8015016a04d40fd8be90b4a27d452582fd0d4a454c337915720410bf648187bf05fa2b147e88ac885fb241c43788fd109e531410184fd18cd07ee0fe80b504ae005400593ff0eda04d4201890710de0bf4352866f22ae0fc427281fb0406467c2698ace85fb1db4483886f1206233c17e83c5087d12de54a8069151d10fe5498af714fe24d40d384fc85fb0bf43b64435976e01a45de41fd816a005409a81fd189a076c3938ab283fb02d400a800b27fe1db447e884f03fa04d21f8c47121ae0d342bd8e8f0bae203c27391f7079907f61f894c50406192c0fe8c6c87e32b4c3938a8c85fb241c43788fd109e531410188d883f731cc0ed8ad4826b31d40ed8ad6816b005412b800b27fe1db447d889d10b202d417e85e903f62d245918b0d169a2574531895b1ef224d41c28761049e092426990c30aba157c0ac813529761ebc2c286c10d8622cc0f085b483f7002c9ff876d11f6005405a825705fa17a442c89030f7e07ec5f48b2516b629943b081590aba3a7c5ae8d6b1c863f445b243db91fa213c47d91cd0ec10bf650a8b2d16fe29b4100cf790b0224d20fdc1fb00164ffc3b688fb002a100c05a82571206) (ReplayFast.packedGroup 6 0xb4c26f833900220e3c0028143012642bc1dd874d07d2082a19cc7a909190016169827f10f60ce4002802d0186034427285591e3a22c2002c01102860e3c21383bb072642bc25c874d000a0fa4142869489bf0ec405e82d304be09bc283842711e60eec1c984952452142c28788791e3a35d224ac5f909720e4432340bd84be09bc1d8850710f6109c151836706f202f4049922907760e4c2ff850b0ab2037c78e83fb09be1404151849489bf0fec4cb8883281102f61bc83670546097c13783b10a0e109c24a88f307760e4c2ff84df072202f452944df8bfe12e4213883909be037c38c8775042e508c2ee4719a78e0e443f14495a04a11241f7ca1307dd0ec62a2922d0a0e07ac1388671084e097c13788f3072600c41dd82bb0a0e1ea438c84951e96173c10b83b121b614143da84b9115f1a2c20d4829a45220a239ad2290c0752244eb4507a45a141c2a2c5731f65141e45784271d0e0dec1378151282e4a1c10b88d911e6097c1c983bb04e21ea47a583b10b9e175c39a82d30e1a19b448483fb0ed6141c3a693ab0c061512484c8af06f6236412f8e8711e60eec2138f4b07624a1c2eb873505a619b4484844f0ed524262138f4b076222bc94388f304be09bc2eb83932756146a39ac2a9263a1a4a2bcc99d0e6a15e246cc8af08923a1a459cda71ba616ac6d948b193ee27fc501811713f122be4af827113e1226e9758c348af328cc73c45018ed655da1dec5790a010e4e1c983bc90f305442ac4871808a2b2a42eca9f155a16ac55048438ab214dc94f80d123cd20e62ac8f7b11da14dc3304829a9121a723f1c7e3291120860228d688013002434b481da45219144eb480ba2ba4c22402c7fd243600242ff922a8ffb1a5c34c8093215d1e3e3c7876a8fdf087c8e447e3a48619549d547af8066138237cc6f90f5d1f865708ae90b562c023ead3cd0b111f2647983911dcd1b0e35585768ceb19d461684ed0d851ece3d986628f730c0ca4947b58c921ece9d5922b0b191ebe7628ec109d63b0a37cc6f909e213bc89c46f9a00a44fa2bcc6f90af11236169869309191cd627884ed213919d678c8ed50cea3c92393c3b70aea20643a1874709ca0a9492547139c323c9237bd1f122c619d48f546d389de47ba364ceab002e3912361d1e523b219d48af46b9802e435a325d1ab1de613c48ca45b59bde38042d58e2687835204040814b078105463d481508b4f1ac4389451b9016146c9ca8eee8b133bcc8d584ef233d0ef66c183bc8b031d6c85c45799b1636622b0c671236114a647685dc8a3755ac2758ee88a031bdc6ca44d7a18a1dba21fcd75087e13d421a84d7217216945bc4435886a367227ad31516e1135e6da8d5f217236b2268cd291a36342485c8d2084b7064c212825b0faa3acc25fd2250a4d12de58885a517f110fe3aa830f086b16945b543f18ece42b21edc563039a12a42d043d18b4e21c428043c5a8ae129464e438d8eaa44f21b5c3fb18d50bf63b3829b139a1b7c336911084eb091c75f4267832655a212cc091011a0c7212bc505001d062642f8189006908a69488e4084031d940fec38b0e9907ee1ce82e30836417428241d188f639ea0e6c5630e6a132a0dfc14702824a420c4c18f242a295a0b3c7430fb5059635894e91ce64a54aae870682af2e9ca628b00825340dc08cc4ed1de504567e88bf681df19bca2f40b5a3ba4c32032ca670b4a2b4200ac5e90d86135c31a400b802a002c9ff876d12061efc46780b500ca32946608cc301de07742018115178a3f448988cc4822b09b48988805198903be65f80452016009a032c0b5002a002c9ff876d1206233c08a84030252059403280ef195201a42698157196503be00593ff0eda240c4678015016a0454201812902ca019407787bf0312134c0ab80b5025205942f4800b27fe1db448188cf0f7e005408a840300ca03bc0c484d30c722114362816711fa213c11682871052218494486c300d2241c4378bd3139607447bf84c50986467c30e85730ada0464886418997923f448988cde82cf30f403484d3188a055e352866f22ae13948cf40ef8bd24ffc218826d2262201466f88450d82060468240658806059c0c480651786576465640658bd24ffc3b68903119e06fc269863900ca221c47e884f108a1b0c362822d050e20a4970928910c2009c4e38aa3179a074425d8f7f23e613d407792c5039a055c0b5908283a32114269876d11f6227447e884f239a49ac2c1951b26360d543de41bf99b657645e44189804e31020b3d3ff0eda240c3df88cf11fa22fc0e093ff0fde20e20b2c0b519a504a605a800b19a1045600a800b27fe1db447e88bf23ba05240ee85750976334ca7e8cce816b005400593ff0eda045405a812902ca312c6898d111a160e1449a87270bd23b840998d0f07b6157426287c91a1905960058015022a02d4094840327fe1db40b28d6502ce44c42f4890710de240c3df88fd109e23ec1148bb31fa2319a0b3c8fb10b209640138201070a15e45618439297505960e88d8882534ffc3b688fb240623f4469842f03ba011401383911afe36049498578816b005400593ff0eda23ec05a81650252059c68d818922621db448188cf00d234920c4c1650bd24ffc86184d30eda240c467840311f606240df85e927fe1db447d87610aba156c39383db1566)))) (q (q (ReplayFast.packedGroup 6 0x241c43784332b3623740f684cb13c105462b9807f075e0014005814302960ed410280bd11e6054414a89c923fa1254323850f04563c720a8c07f075e0014005814302d20ed41db85f9017a0b3c36e89c90fc604242bb948702a11f8e1a6820500163c743f19229255622c434a82eb0eea48842ee85a905b20eec4508b970c921fd421c8f0d04062cda3facd1b02b2329a324ca9d08722ac216cc8a10ee2241c43788fb240649d42358d2884573dec4a440bd80fe0afc007807f000a0b1415f82b32b4a15bc2b9814302960ed41d7862b11e618f425293970e9e19244f1800b1ad202f4a3389c9097213ec16c8433082e1fd411585470bae138c0d9897d0a0627344d6877f13d526b684b8e7f09da427a281d09b214613b474144698a062c0a0d9c00b13a610cc56d81b30efe25e40b98e471db23b9475e81a908d24ae2115c6f9045615e216cc00b2b4a0b6426f841505ae27d48468e7509da423a16cc00b2b4a15e400889f51f2e0b5c96540bd801656942b785730d5602bc2bb877b0df215e42e680bd04570f2466b40bd801656942bc89d30df200444f384cb0b3607b420884fb08ca27d419089dd0456209496882df05b238c46de80bd135a50a428149e78016279a4fac9d313e2140c7368cff02b237aa4f8caff139a39ac57849eb975a080c6ad49e380fe56940a183b5075e00140ad86dd139212e428789491ef6278c6b489e7ab4a27962bc8adb0c9a056421a49d39be6274c58349e3840a1dcc37c8579120e21bc4f083c90c99278625b93d725ee23820d9c503036637cc4e9c1591a0d06ce92486b11aa62e940d98cfe93a32c745ea8be3186a06ce10181b2939b2bfc58186b1160d137e7cb895d0ab1130626084df1cc527264798d832725271e0a4800e937f520415c85570e650146028934b217602022fdc6010bf526de9bd83e52682139a4dad4fd2b162bd24d6caf116062bfca148b069357513c7b184ca933b2cdc66b8a9d06c2329a03fc42100fd265e19c85748bf742bc2fd80910ff901fe7b4807e86770cec5558b0708722aea4bece69209d25e687390ef09da3ab24b7ccb515762f8c2468d3292db037404f906e92c33e5cacd92a71e05257e0c985690a1e16824aec0dd1ea9256e2f086352872182a464c7430e8212e2080d1bb020246f2347c271017d1a0606480cb0dfd17ee0c190af0d1e1a0406788c88bcf17ec2f3494f867a0e0227bc4f72b6a1db23e7c50f097113be77e91bd09de46ea3dac6711e6516de00587d11c3e35347838cf887831764947433b96062be42db8af086731d1c7e391fc820313ac8db407f86760f040028f9700fe031c06480c3020201c4ae58391245a3ecca18841525f2091c12f827105820a9c6c181430ade15cc0cc82ef092e19cc2ff84992102143c86d88210e9e1dac25c85a90c56132419c918b0f6a3a2455547b58eda23f447d88bf113a1ed456943398672462a281cd0302b237ba19cc3390413373c6d38cd71806374c693835704110ce63b688fd120623ec45f8887113a13dc3da8d1f067210ec251916d234a1c1428147b58c1652ac32ccda9199610e468d433b800a0cec4ae8fb3028623cc916825f1b0609c41c892f9000a1ed432c8a230b9a237423289490ef60d0453486aa8f6b48b4138833b10e23ecc2b9814304de23cc12f91fd1b060e4420b86590b961fd43e7937b0f6a192a3e7cf1d097212943384659a45a09c419d88711f6615cc0a1839104de097c97c88f3000a257c28d85771ef6252486d86aa86773ecc2b98391245a09bc12f92f9000a0cec3d2942d248a19644b683690f9e4dc433685dd26f6253a3e7c2d327221f6219dc0050f9e3e5c9d683911f6624dc9168271000a0cec1028d171ae62d9c8258cc686771f3c7d9857311e648b412f8d83072200144ad85cb1446146c232937b27560cec324939092b700147cb8fb30ae60e444af89610a36106c0f693b508c91f3e1c88fb3126e48b4137827104be4be4002841712da1f3c4ad896a92db3ecc0a188f30af6173c26d90db0cb125ae1028d17198e10e46cd495b872210547d98573245a23cc12f8d8312c2172c28d937b12b64eaa4b0cfb30ae6050c479922d04be360c137839125f200144af851b1ef62524a03850921b625042ac495f9f66050c479922d04be360c1c892f9000a12bc9d594070ed6196c4a4864912960b4a4aec49900162b6a4adc6490c9525662bb851a929f002c28d8d8d1a2e2d9c6638d9b1b261b0481a494b81b2031c1c04949833250c249bd44f264e105a495d0c10cc1242e5bb85a51b652426af68e090ced236653488ab21b523262ff87fd24561bfa458c5ff0d3921e6357945c907351fca1e8af48e333bcc86b817321111b4e03584b68a8b47943698f248a5719c42c445078306141a285c5731e39141e1de91b08a0343cc27790ec898323240ba81731f950046260801109da13c48dc44c1a36a3bdc27791b287770eec7404401a1ca3c240b99098800b1304200800489bf4f84740448d82b2163a213c4ed2af10fa676a8f131dc614ac39243bba14e13c484c43b19d020f24764433995e63784ab98cf484171d2c2b28d83077d05462f386830cc102f637c84ed09e23e94707911b23be027444c40119df213ac77d4005884e00140a883c0800b109c28394250a8a48b41d88507084e091c137825f017a) (q (ReplayFast.packedGroup 6 0x1f4470e8f070bd2244c46982e9292e0e02174cf07123621bc48988d30872388461986792b9e0b5c235820308360bcc17a8ba9036a3dca115c3370455077600181dd05d10cde0ee800285d30ba416c80050016374a174c3ad000609c4210800505b2002c11587d1066e130ca7b89c907760ba400585b72a960cea1ddc2e307010cee57c8cf90fd22e7a19bc2d9000a002c11587d1075a000c1388277066e0ba6174843906762d1219bcaf918560cdc5cf42e99ca2245c3df94a5180508ae0018271001e0e4421082d9000a19ac4a180b300b6082426194f7045615c49cf86610196020417443ad800a0b640058d2685b30014001868f04e2003c21085f307220b6402d8f8f02864fba1c0c269001e0e4421080050d8e106c0648363062a06d496b4343a0521c2219dc33b15560cdc5ea433b88723b4c515891704061efca528a84866f080c83d4067801e09bc12f8391084223cc002923f10be063c7cb9431254e019a18cc391000a09a4173815b06c61b1a16cc6dd05da0a66148812683e3513ca1881f1082d0a262fe9466845725b48bd8ebb0fe60896a03894884130a641d98126840b101c06f4127882a119404ec41503da106a038c5f90fe9000e038842f00fe000c002809d2986049c007825f04de0eb40c481518ed612aa093c0b500e102760a4807180fe000c338800500e2002c0c187d108420e440a88f2500960b0c15e82b11f6a46140079123228a24dc0268225013a42a404081271f2e1ed20a8c005000601c41c884210016196c3e881830ce205448e98573001e40e41238269248a0ceca2781712151054600587d1030613b427891e507ca47ba038c07f00e2054415e800e82a301fc001807102a2003c137800f075a1dacaab4151800600140a8807100fe000c002820508420e443f142058ce23c74393800e80e301fc00183b7075e0ed4038804d0102030ca7b90af0ed64e5a038c07f076a0ebc001800500e219c40a881bb040a217428542058376133441441b381ba0a82038c07f076e000c33882cf00e2014c7ba407180fe000c33883b7059e0ed400283e70ce201c40a8c871008a25ac6cb8d171b3636345b38203145501c6038850b0aee04249da844480e301c406584e680e350ac4a7838101ba0cdc45884e880bf14cc7be400380fe000c15e89c700fe000c15e800f000a01fc00182c905860af4158805f0016013481b80811f2e46240388cd71a4e10e46e94071a37a45cc8df87051b9d017e0258071085a017a038c00f00e2013496c83af076a40dc04080c3018e3e5c18c85f90dba50c428281210f66360c79c858721b61d3c28785a90ae6360c24b81330bf218ac25c84c90c9e05441048ada82a308140a8877111f6227427b81b31b522b74ab98cd88367128c29181b30e0a183a0d9d07d2302432489586490512080c1e8415185b227148de91bf0e0a3742001c00304d208ac007403b8a861722001c003045606cc1a181508007001403f803b085e08aca6181b302a243c4007880b04be09bc15b82a503124c4c33084a90dda1baca6792250316072c4b085c9259a000c410422b829200ea0d9c03b00fe0afc4e34151816a00ea05ec109275e1e1c1c0403b807609a405e800e80770eec01d86ab084215da05ec5730776001403f8151007602f423485750baa175c2e583b7075e0ed41e084952b4a050c0a585470cb623cca01822b094a137c2719407265210541e788830e9e0c1c0d945d99a8e33cc21c8e14836706cc84c8e8109da428224ac07f02860ed41d7800524521252234c7430e8e159490893550a6e19721e0c07f076a0eec01d86c2877700140a8803b0cb6176413493d5017a3c742ec8269085a3e4c2b7814b00fe0ebcad294f70076054400288f30c9e191c9c682cf0e9e0d8c36382d7060e0f041dd894b13a611a456d897d0d624f8c87a497d9aa610e467f494b8776274c4f88da702b226722ecc03b017a17642b9834380fe00142108391001e097c152888b279a0d0a445c0dd12ba261a174c4a7000a23cc4e48647094a138412282e926fa0b3a2ecc0bd00fe00140a8803b0cb63c7439385d9001d196e4388d9716ce345c6cd8cc71b261ac481a45d9807615bc0a1807f076e0e4421080bd000a3c743278647059e1aac4a5877b129217345f6403b8076176405e807f000a10841c8939d0cb6003c15286610aee1a1442ec4df0829196e2b985d8833f0a54167403b8cb6054401d8d68814f163c0b88e30807701fc1c888f3101610842ec8151017a00142b9800f04de0adc15293130cc21bac05384150d0a220c01d40a79f2e566c03e80a703da13040cf45d9800a10841c8865b0fc617623fac2950db91f8e2bb85cb09be3dec20b84151e721a2c2ba859b0a09196e1c888f30bf209a40ad92ab05ce0dbc82e90c08bb3054405e8d6900fe0e4421085f9000a3c74264872724524e5c32a865b0d3a1a5416782eb0eea0d3491085dd0b5208245838aab2a9e2aea1a1ce332741067e5398b031576067c542415182a20014005807f040a02f447984210722003c12f826f054a3c8c9898661068615dc2e58f670d061256a03822a868701fc00782a50cc20adc134880b0722108445080050016125420a83430d0a00ee3bd85d90b9a501c001c4ef09820e5442e800303c240741d8808b0b6600ec44592bb06620c9c89544958ee2) (ReplayFast.packedGroup 6 0x1e8448884012332151c29885590192250437d841507de10cc101956f12f254a4617440183f215ec74786fb0f3610cc236886d0f7e300c6e28fd11b950f0610383fd04760ed4001953900e2081c56d83b507fa000c9b0861900e208ec1038149000a0ff4ad283b5075e000c15f82c90286349c21383c108024e5a213cd9716ce364c6c68bf304061abc83d440185d200cc2728dcf0f4210041c784170f1e109c65a8d531a9a34cc35781590a050e3e1c78198884f1e8421987911dba55bc25b44019d1e218c4f243ef968a2c742468b8483cb1ddc7b1816b03ca4b7a1c7c1ef25bd08ee1038421075e0e3c15f83ef07fa0e3c001916f057e081c47982b3075e1d0436e867104761a3a1f7d4f7029608221c7c2bf072206141fe80030722108415f800f013a0bb44798d83071e473c338438f89861a3a19fc6970d3217fc2884071800a01c419f800b04d20e3c1c8800f282606d41f3438f80e2001419f800b04d20e3c1f4c28b00a60f9a1ddcea51fba3a6c0b89048871f3e8c038c071071e09c49e7438f80e209c4002800b0be6247c3478f8f072248b400782b30dba08ee2618d828447297c7f641dd95b229ec83d8ab080e71e34ab2869480e301c411d81dd0cda01cc36b869f1fee20b403f87690536419a0eec071044608ec863895503ba0e3c210922d048e1db447e88fb11a6480c1c093351b7d0e063b688fd117e51fca1e8dc086fb40fc76f8465055218341c0436986fa019a19dc3ef082d07760ee823a86430d9434b43199d661f3a16cc45920d90a663fe8091215e48d401a42438822236211dc223071e01c411d8769053601cc2fc8e6e8477088c038944d000a090c210922d1f66091c11d897105ae25543b688fd10764f5c47091f5096d08ee0388fb3245a050c1238243044651341c7800504760a5c21982990ea61d446a78ba106c22bea14cc4210eda23f448188fb11a61efc9018299266a0b646a44297871e1084916825f066e503c14b8e3c85b3382c7098c271fa2384214cc76d120e21bc47e88bf28fe20e4a1e8e1718522e6c9828d4a847701c47d988f3245a097c6c1826f23fa050c1238243044642bc11d90db0a1e1d3c2d4876d11f6480c14c8dbf1b6e3adc6dd42998eda23f445f861109764dec25c4257813621943ee424384460e3c0388421048648b2104ca4b0411090e3b391c308b64e0211dc38f11e64202115c5430e61089635b94a4844701c47b484210722000c038922d04be001400588f304de07c47d9809d0f42050c6c191fd26c20474857820b8d1605862b989b7097101c600283fd001607741fe8003000a002c47984210722202c9b080710416052405a81850ce2396c7b692b30ee6153447e88bf02c2347c3d08ad3098207e42e793f708660542105c00507fa002c038800308424d84405839111e61e8410585bd0d1a400408685c7280e436c0a880af136e1434345822304be1b7472d845d244e0fec33882ab056203840358f1d088224342eb8a3d14f60fa4213840084170ff4002800b00e20894a3640718722108447983fd00061d942fc801100e2082c3a64225800a23841fe800327fe10849b087a1000a002c3b888fd117e0e4421084b727ae50444fe84330e86105c0a88abd1446095a0f8c5bd2002436a0a8d0cd0829040615f82b7146d004615f82a50475000e0088f89002209a4007842100061a9c1b8831f00a60c6408092a300cf321c3044011802204041c88149016a054403341958b66398a008c101000a004411583910842146406d888b0a7a150c0178224802300440808391084223cc001807f000a065412182710d4a247c8a181f0848701fc0018195002204041c888f30456090c1db825f04de3c8c3b58eae8487000c0808391084223cc00281f105320b3c1b4876b024e090c9cb429983760a620f8c7d911160cdc9984195857a260481b800e80230404002807f08420e440f888f3000619bc16282bf05660b2400781dd00161e9448894170e3a15bc4db85730ed652a49cb85df0782065422284650b5216ec2e7859705b2042c6e980df14020c84234800b05ae104419d84950df215e400883c9077625f224acd930d823632234c41512de3c9c718858f0866212c489891b117e21bc305846d08d623e417c8faa88cb3a64a038e8f208111165788cf31bbe36140ac85788783027412182e887771b0467c43ada8564deca0342e9a2b20cdc2824209a15e4ca204ec41b013a1412080c003020207040808003000a08ac1c8842104121b8c09393df03090826001866d000a0e44115842104121984080807f138e0edc40c80668203000c336839111e60ba4080826906e21a9c3c9800f0096014c16792cf0171040600284210722000c17486e3024e0b5c356822b001619b410493df05de255c007900d003a00cc921924b0e9e1e94a0b8e5b0e1e1c4416792d9010217747cb85a90202374c19dc7811226234cabd8dca820336142ec810085d3000c336842105d209a41b886a7001e0c7c271872c85d308ac001866d0722108447980050412198417494170d4a0ceca18838112921414017801b13d90e06a0385bb0b9641ac396433b81b61ebc19bc0d905de0272174c0030cda19841158fc285b32744542422b800607762108498800708ac0018271001e0e44210800505b2002c0ee8d571c4e340c5818e210306))) (q (ReplayFast.packedGroup 6 0x526421a82d916f21c8c5b642d98b4a0b621e3c3b500060df41d7950f11f6480c48187bf11fa234c42783eb078e0ef465c8c5f0e1241146b58be705e648f21f5c3bf16e50f1ea8788fb2406240c3df88fd11a6213c1e08dc719a22ff463994e922f248f21e0c6af26e60e343848c6d17ee332c1798f78877f31d466994c515ad0ed6080837d27860df408083b19eba0ebe6ba949909ea4ef421a43938d4217cc0dd88b7052200221c7c4810bb90df608083378d42576a18cca7b02722ed2183c44f083e1e8c35085f3231e0f1c24842d9999a31bc0ed8ad0852f0b9c23c42818516015c1f341018202002c0f8c5f31cca0a2a080c00b123e19ac005891f0cde040400580bf1f1e130c262923a8203002c2f980bf020209c20f2c2f9017624645da410180161a849b085f3123e02fca7784c509863e3c001856d0ae6100c0f2877311fa213c13b936d03e21b7415a82af0202077487b8a5f014e2b620eecbbd16362f4ca628a828203002ca4686ad017e130c9b680030ee6240c3df88fd109e1a849b081e529de1c1c3848547233207e40ee810106ae2c445e394c5176909de176840b026200d2138c56d14a509be35689d684d339c4a95425f980a34a46e38fd11b99090e68e926d1a3508ee694820315b9082e0518f00840317e43a690510b2644da0ccc6e92919058629b85350f35052e1d88efc828717e483a412985ce08ec560411fa0ba0662086c525262d03ee37886ef01bd027634f86d9091100463d1845325b5001e2b188b50401000e00384210722000c1fe876905364214934800f823e3b7a001c00f0292001c0018765001e00441c888f3000e04340a194708023001c47984210722000c007814b0286047412f8289013a0bb47dd857112863d0ca9c400f800e000c3b28391084223cc7d9800f04be09a400882bf054a491407d818f247e15349d5903f0bcd03ee00780031f66001c008800f04e209a407d8fb2822f467c8ca81290799014602882ce80e34ebc3cd4007800e3da4038407f8a560fea038c117000e48b41c892f904161084922819702c201fc14b82d91f6623cc91f827100e20014121845724a60eb421981970ae60df446484fb1ba6372c87c8dc48487060c3e88560822f108424c820b000e48b413788f304be3acc21083930a1e16847d981430722058403f8243067609fc003922d02c201c413882471b9e36f46e981171b890586003839125f248b41388fb3084209bc12f88f30726082c75980050f4207c49b088b50b7a05842e389b70ae61aac49f850904ee117498392532446146a13bd40f0dce1e6a105c0710416001c03f8391245a097c97c8fb308420ba41388247093219c413b843327ae51b46e992d51b8909de0388391245a3ecc210888f0676284c26d82a70e322b6a105c391000e48b413788f304be47f497c8fb308420ba40a190af0726027400287a104164d82103c4d312b507ee29e879482a30c6401a41118e8e17fcab6410197b6346c2468ca6810306ec0354007800e05247d18080816b550caac4081800e10bca61800f04de4c5c0c7923f057a09c412f880b07220ff40019361040e01c405a84a90a9a12b4040920f1b7902063d086ab010205442e784c115b50206208878f0d39001e0408101075e001c2168269040e0ff400180050f421dec35187a10b8e559ca5f85bd280e132c7e183fb066e466481b8ffd0a6200cc97187d9059d02061fe80030f4204041d78007022210b4134820700e20014062814326c223cc0fd809d0fb20c1c13b82cf071e020481b84170196177436784e715b6349c5bb8dc504063a42088c20707fa3dba080cfa3000f0a0408083af076a0edc088800707fa081c0028003239e1e7c3bd85630b7a56eca0389b707f60cdc8cc90370e423ff416780330fb10cde2bd927b25b2142a140c005040e04041db83b5075e23cc1fe809d037609dcad2807115b6349c5bb8ff50406415a13bc09d1d1e136c20b8a2d0a9e0b3a080c111000e0ff4001800f020203ee2108391001e491412f833704de23cc13b880b11e60ff4001941f01f612a4a35427793da066211dc741110104461fe8003000e08ec1da8280800f0ff40018007076a0444a9c8071000e052c0a183b7040e09dc52581a284ef25cc0d1c57307d5044600383b7040e052c0a183fd075e02bc03880030222292c45a85bd21b60bb436e82ab00d6300a088c3fd0006001c1da93610f42052c0a183af000a23cc04e90af05da1a2c6c191fd02c1001e1fe80030476001ca4e40fb801e338c91f400784760ff40018007283e16f4a03810d2ba9001e0388adb00e2373c1fe80030f4208ec10380af000a0e44007880b000e0af44db84c107f6175c0ca40afa09a03ec95480ad015e0b3c064801d0541001e11d83fd00061e84103800508420efc9b0825f04de0af415b88f310163c8c26089b7098e175c2e78f6707f612ac254839502a21e3c22f8713033205c47ab9043214a429c08881a3000d08ee138800e840f08ec1fe80032276081c11d82bf0ce215cc13b423b87fa000c1e0866f040e5694038823b075e0ed4164814926e22b6c1fd83ef075a15cc7fa857887df0fec17480331cb613942bc864d02b2369a1e0c3fd040e56941d783b504760b2416282bf000601c4002814907820eb456d83ef084e345a1f7c5bd280e15cc6938dcf0b7a) (q (ReplayFast.packedGroup 6 0x42e67d876d11fa213c08586ad06f6000c02883db085a0fa425185a907a10f6e67d876d11fa000c1ed83f7886a31ea1edc00302160f6c1f4c6ad094616a467d94070ed6544c29e932907062ed49398133134e1a7caed43db82161ab425185a906f60f46054940727b201ac38695da850302444a84169896e51b48c989ce8217042c028841f093233ec3b688fd109e22fc47d800307b610b42138dc709761784217817b239a1d845eb410b87d2042c0fa85d082170dec1f487a70006042c10f83d10d3e292c1408c908217107c1f4837b0f4e503422581690bba26042dd8a4b0152042c4a841698aae494c94f874b1ca5006ead28169005e006c7b6899687d30fa41fb84210d3e33ec00180510eda23f442783db087f10b4217843582f63012217c00318f510b65798b99192e531467a4427a9fa562c70d442186f61e9c1e843f786f61e9ca9d43e986f61e9c001841f092212642e78c9087a3175c39743cb88a2248ca36428b8dd23dc2102d4bd155e0812140c5bb12a1047e173828b05020fa400d801f283e0d4c3a4811f28250d4e0aa8e3f0a210cb6208888484871a8c17392ab20ba430400440adabb23012054d4ef106e154c48880ad283e0e62028c051015208be3b4866b05364dac4a1422991c212dc4fe93d6837f10948e040a986a602a402881bf0f42118c11741cf8f421e549df85dc8153014411480a904861aa41cb80212806073c26284c3079617dc171914e8487014411481bf06a602a4121425f8bd2249c31a849f0b160f42121c9550ede240c3df88cf072e109411a83c104be1dbc47d889d24060fdc219841505ae0cb43588c9f24de090c6bb432d865a35921fec3970fe2105a1fbd4331ca2481475a882b0f79090e48187bf0e1223ec44e920311fa234c1968243252649bc1ab8c1687e71094063821503164d6c0e343c19b4a37446e48d672172370a1a9d131045106fe11481bf00a109062dd850d280d08ee269926b0b0a157c0a941bf9f1e02fc26184c518b617cc2128945037e0f02117c767072e116c449936512523232114c22900a208bc5b081a300a208a4117846308c21e7c3b38fc908b635e47f383f3243e0aac44a422f80a208a43b38f8f017e17cc26284c318b63f4a114c2290ee6240c467823b045e37446e68da91b8e01a46b5422f80a22554054823b04521dcc47e88d311f6480c48187bf119e0f0c0d1822f09a20904ab886532061090647d920311fa234c6e1923d1ce653a416b843306ae0e5c7948bfc845f348c50b8dc11b4635946e4925109a63b3c75b86b706a6152c2a4887f048228ec11783f684530ff44aa876d1206233c11d80ef045210fc6e642298476131452583af04510ff611d8e4129b60f6cab4819722a64a421edc9550eda23ec44e8903119e10fc1968d74875f065c1ed432d9b8236bc60e8da2847707c4054832d075e25543b78d2916f2241c4378dd1180a08ec27e43af83e2000c05480bf00a217cc7c784c3098a316c4aa832d08420ebc0df83fd006910863b789030f7e34246b38be7044a358a1fec76f120e21bc47d889d2406240c3df83fd0842109c5fe8dc316e24c1456a442789a60fd4213822515b22dd46d891d7200216a4ad3442798022fe475b85a9200110865da8c77044a31ca1fecc4d1a4a2ac45a58d210d6e475c39d90c2875f25543b789030f7e346c6d28bf7044a36820dfc2930db906263a381bf0ae900e610e842b007102a6054836d03110e663d493d0842319ac108429d87320a72054c0a907fa0622054c05103121aa4214831f08920ffc24587f901524c820c4c051066e06240c641a3875e4f5a0c6c397083e1124a2083b3067506261ff805082db085c83c40518312014400583fd00a20624005913102da108440d818f03460632210c00b043a1ea42158cd519a624ec66c44018f46482a1fec6a9241a3ffc0e784c3098a0f2c17187de879700d42b993fa8783131426180350ae60ed60c794ce82db05b402884310d52485c4a2800a82db01440c4800b02da06340a081a3828e52f410e918f0b320b140d1418d843a10ac0e287a9089e16640c592ad0b820584845416d82da1d5c0c48051001610ac10e83b5031a1db448187bf11fa234c427800324be04cc8a681c5268e513c6e68d6b15ba0f04260866b1b8d05b60c4805102da0ed4005842b043a1ea449d87570eda23ec44e8daf15ae20c46d1418d8f5206321dac3b50eae1db40b688fb113a4f6c56c416d80a20624005821d0eae1db447e816d079623f442783fc8797014400587a9043a10ac0c6c00318ea24ec63d416d80a21794005818d02da4d6410e884f076a000c1e583fd900655221e5ca951906064caa493b302b2319c44283db1f8620549a38578831301443508189072710949b041898d4201449ac83b5017e13142618f8f084a48ec1c9857303110e4e2f986a10dba39ec1c943b580a20ed4215832d0015073e0e781bf26410f1e49d8c6a876b1a94a0b437f8f520dfc94185c30e3504068d192f281cf085c3f74051820248cc08080e701de19bc352900d0c521e9c1bd83cb22860a8402840e78006039c9e5437da78a3352073c37d00060ed41e38f5b114223f447d920305b2234c4278943098a130c73d877906fa000c1f580e707de2de2073d433247a10cc16b80e687df336463d94c515b90b667ad88fb2406) (ReplayFast.packedGroup 6 0x1c63d80a108721ab4a08943517690656008811f001505b666c80070c9905a6001801100164ffc3b788fd109e05a4aec8ebf02da034c6688b71298a2b520b6c84f0976181c8e688ef070a047c5e3416980a200440058c73139e034c2b18241097615d427380450ce2100c08b41578022002c99781570022002c0018169015a45bc0854169801631ec8b789ce82af000c0ab8063a4ca23f4427919300c5055e932890710de313461d8b2729e2043e1018a8c8217576425b409d99f60272072c69f11ed02beaec8b1080d717848ce40118022014403583cb00220394008886700a200441ff80af00d602a43d4867122263e6c5fd946d05f245b41bc8367031a409440682411c9901ae057801107fe53ac03584510ece52e4446810100a216f433891130216094425b410b8b7a273a080c3ff05361f944d992fe80d7004407280af00220ffca75806b0202219c008410180a219c44aa911304a21dbc47e83f717ce30045fe8bf70bc203a635b884480d70044a7580af10ce02a41ff897511fa240c1fb87bf00d60d3463980e7a89631da072c3ff0f5211247e040afa65a004204ec3f7281501ae039806b176902061bd866d05b901ae6368c7301a642fc25d941f055a139462f84d31f2a0be48b340438006273a00dcad3199e076c5b7401180a2004400bd46100061dbc47e884f18e22b4c66794c516dd004600b806b00860204178842906da21dc00d809d0b72004422780e6813b22843b788fd109e000c3d482d9013a336492f8133283e12ec86f8156813b1dbc48287c111f6480c48187bf11fa234c427800308ce0fac49d93dd02ca07e4030893c8103576425b800711421dbc47e884f00c729ec5e394c51621010e03580170036000c233804305e221dc63a89cf000e31244d1876d120623ec3df9203133e059463d40438006273c6368017000e02a45258563176a01ac02889ab151a30ec0ac95db0d560904021837906ce037c2ac84648087107c2c7868b05d6168420880e680370df40018c76802f005c001806b00a2006c808876d11fa213c021887705e2018c7ae946c80c731c4808876d11f6480c48187bf119e23f4427842d15a636dc0408e59292a1adc5c9852104bd010e5778b95192a5314678401b80d6014400b887705e2000c3b98903119e006c1d8877311fa213c48188cf003623ec90187bf117e33ec02180630102011456a83bf0f5a26d2031c7731206233c3df8cfb00c6010a040c467298a0fbc1df89bd13720592031cebf0ee623f442788fb00c612ec30391cd166e1d845b8406381a62dc2021cc7521be01143d68c72803754449eb8f5d0781005e072801b00d601443388045222602bc7cd81011f36010c3d48467002e46bc10b821f0bae05ac8d5908901d2148403181df010211f4241809d0f361bbc35540e58152006c03580510ce201148898f9b01ca04062e5937b0b9e1ae41e640e5800602a43388f9b0086011423391af002e085c10f85d702d646ac84480e90a42018c0ef808106ce11f42418ecb0d56037c12083d081034ff48b681bb24fe455200bcf9b0f52435c2ee801701ca3dec1f2816b022e422480b8f2b021d006e03581010ee6014400d810b0f52020421385dd1156170404e953a8217120410b821f20124d8407d86aa8103014433880af12061efc47e884f0d5a000c2a385371ef61564383809d0206077404082ce820333ec3b688fd003601ac0c186810d5a01440018101094616a41e887a9280e09043418559071e1dea04ec37906ce224406f4073a4ca23f425b817b139d006e001806b0f52014433880af00e60de41b382c308ee3b2c00d879b0b864dba00dc05100d619c424280450f5233ec3b6848711fa1aac080801b013a17749bd850b1e3a13040ca86c914ce069c280409d8ab209040b4407380d6027422780030f521e6c3cb85bd0b9e12443bc81a30e821d0c0398695006600c4899409d80a201ac0018cfb0eda23f4080809d0866271423985a90d561dac0b484cb280e103c3439328813b01440018cfb0eda23f4080809d0bae173c10f8217090201440358671008a576c355810b1172106420b81bb0e960b3c96c912c8217132ca03824128561a2c726834b056213bc1ca877f0a890406427843e813b1ea4a9d406b86f60274336806b298e10a41ba93b10aae155437180df089a039a035c06b06f6027437186e10dbe0144356800311421db447e884f083e039c2199205087d039e3d48ecb02da1242035c09d0cda0dec035872d0aae155441b80e705021b4a073c37b013a19b486c872d0f52175c248409da996042c04e844f06f61ea476580e72a750276085805100d60dec04e81010b8622e440d4101889e4bca04ec69f271e027430485550b960402035d4cb08d226c4234866d08f21ab436b848906f6000c3d485630152324420f85cf086a12442d0841100d63012244c003274e128a23cc4690cda0dec00194190e5a1a7c2e58c9088d33d7408542018eca0802213c7a125050a2612e8288802b1d7c00a43c98bfa109a0aec3c902b90a762fe829c88cb1ea499e44538f524cfa222c08f260d10d629d89e882bf05040af411b80c6046a189c313255d10be5258fb6884f0e74a334421873e3d121f4c76713f50f6ea5e915a8663537c86d415d86620572085c0510216000c1e8d46d19f61db447e816907ed))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c33c8c9f0d5a5424639407780f201d4076860518761d5c54684010d561dcc47d889d18da056422793eb051631bc639855d2bc20fea03ac07900ee0db48c894bd043a1ea4076842b10ee4fd42258075013a14540758885043207141868951083614fc3a4839d02bd03ae43b807906da4644225809d0a2a10cc2d489c50c0a0114a5e821d081e172c1cc8951114214fc3b688fd120622fc467814b1b8e0f046d480691b9902760c98219021d01d603c807706da4644225844d10ee52f43d4842b211622843b688fd00ea14cc4a892b10146082c0998411062a091c1ef82d080eb01dc43b807927d2422c3dd87a927ea52f410e80ed085601d42938885038a0c342b987b7083501d603c87a911421db447e88bf06da46442258877211651649f487bb27ea10ac10e8fe9013a10442078075029603ac0ae414b90ee52f41448157029612eca7e8dcc82bb181433886f71b9901d603c836d2322103c208860510ee01143d488a10eda23f445f84bd1206221c225908b28b24fa43dd854727ea10ac10e8fe9013a10cc17894bd08ce271490280eb0c560a240ab914d0296012c25d861129fa13e427987e109820eec03a82b306520d74417884725864b8426e889920d1055e35d815e829752f479180a5229903ae4508605008a01e43388381048e0c540258313036a1a4c2608e5b0cea1f8204ed2fd060a071203bc0ed0c0a01dc355935900f101de03c80ed013a0de41b38039031e062c450876d11fa03ac03b843308ee10440a585a9138a0fda0a5d08b07b64a7c421869d028e0b6a03bc079013a0de407680eb0072513c3d4920b297a0d9c0c580df0c0a011410e8467041e0b1416182ab00ee422c29f8f1c81d715cc9ad914c80ef22843b688fd00f2062c0c78193069a1814022819b0a8e23b4011929f123a24ac1fb8cd520c6052c3e680eb041a205c3e5807702ae0c8c3a4869c82af1a24176841304e2057c1e784c1200605747e5409d80f252f43d4842b23221134905809d019605942e4815682cb3d340c9895f2766051c91d88ae82af032c03c87a92322112c2268433085652f49f492b1026622843b688fb10b223f40ab8c7b02f62f5c6099479150d055e0ab9193126a2f1a0abc9c518de04be2d58c6c813b01e48c8844b089a10cca5e80ed12a200e40c78411025e422c2d485430a76271434e85f9013904be29b929f10861a7400e81470e8e17e40f5869322e215d208fc1ef2295043e2b18204821708742cc40ed80f21e9c3ff80790856509401340e58bc2211205cc2e7024d02be219828a815b1ab4a1a40798c0a000c0318079189a30ec59380ad139e001c63d810f1e3501e661d87570022091ca3e92090976178c63a801110ee273c88c8079283d02b60088247217e31ca03dc57500b201e69b3814c80e7396cabf406384ea0046001806300a251b405c807b00c60144a3680b91b3e004468f8a0b0ea2499447e88fb11a6480c0398db9015a16a42d785b11922501c0578dba80e7014403180111a3e31c405c926511fa241c4378b6f00e62fec42788110ea251b46cf8563141a282c56982030272475c3328f0d09fa1cec39e81e51b7606b40bf85a10a1e01e205cc06300a2006c63840af89f653a4358923d06b60d5c33b82330e4902b61cb946d0ac643543c28db708663f8c89a81cc80f72d846df407980a2018c1e18d6100f61d543b788fb113a240c46784d3108a49ac31c852f0d9a16c43bf8faf11d21ef4970807880f736dc2fc866d22d101ce1cb819480c7000c031801100e602b41cb80af2bb201ec3b384630f4205a422d8893096e108c80582692a56124c23f812f017101eeaec83971a522de46028da915ba1d5490080e511fa24144838389117e20443e0886f00f502b603980630022047c0ee80ad18f62ed43b3845b07b2055c63b40e5a4e604e456e40ad815a1d9c0b4810a815f31ec3b38169139d01ce031801101ca0e5c057816503fa5764039900b1d7e093493288fd109e04dcaec890710de24143e088fb2406240c3df88d3102222fc3a8807b15ae24f455f8ad91d0a53a4a19855106b61acc0f0872480f73afc12682552bb2080c09c836100c211c40be843301da54ac0bf81ad010a038c3eb87cb0f6212f403d4073a4ca240c467875117fe01cc0ec8bf717ce29ec15690b906c207340ed8bfc83fb499448188cf0ea2273c63a81d918da317c54682ad21720d840e68c7303b710cc89a4165a4ca23ec90189030f7e27644ea8c4d03ba348caec900b02ca3492057d26511f6480c47e88d3117e1d445a58b73164e258c05794c12bb2402c1268b751d0a53a4a19855106b62dac0f085af0e49039693289050f8223ec44e88fd117e1d4400881db023e077407295d91d7e260c12a824d17ee2f9c53d8319097a080c1b091d711ea05f41af843b01da054c2d784cf2b4d03965da89a324ca241c43788fb113a1d44546820311d213f4238843b18ee0d341aa87a501ca317c6398c6d0bc242fc42286cb0496094c3bf823a83bb3134aec8bda83b7047c057c0af164d068e3b38f2c832b4e1485b815a82db10cc1a687bc82d3158c45a81fc82af1e8414589fd26fe1dba031c157002205a40d1806302da1d5c3b781db0f421d9400381950451076e008800b023e02b2031c0110016047c03141a3802205a4001800b189a30ec63b8757139e) (q (ReplayFast.packedGroup 6 0x5742cd85bb0b7e45dc3d2906b0b962252014c66f0d4a442c485805104da017401d87a5005238d47f3800a805338d489886a50f4a014402e844d000600ec033800b00ca0164920814d0052159c0908e9928420da42aa90e280cb44c402e800b0d4a1e94028844d022600ec0338e990aaa155c03284c11d8e25948714065a2620192098d0950c45044e337803b00ce1a943d289bf28be4d2c2ee403b8f4a172c02e803b0f4a1a9433787330e52150c2e1906b1fde01747e4800b144d00ee352866f22861ccc1b882ef0e52150c01d909103de07d4806914105464edc49040ef91fa213c1d589ce80cf19bc352910b0f4a1a942eb873300ce09cc02e87b906f6176c082872921623a3c726807d22ae08e206cc5f50c4d019e2eb87a51c9203bc03381050d4a03640f3910b0441036603380ef020a403402e811301b2407a089c6a50e2e188c1b889570e920cf408286e51c9a1072077c37b00cf1e9403381130cde03bc44a934b05a9044e3d2848129a9019e35287a52a9a1a9488587a505a2403403382210b86079c3ed87411c81019e02e86a52262019c06c822080bb04c4337805d0d4a1e943958f8f0e6628dc2f98621212650b40ae869b1da21014204840b06721d340b1855706ca28dc3b585d703ee044c1f683e105a5058e3d286a510fa0176337815d00b904c62f986a50cde425448f405d9f1e275c36d906b0fa6275c35285f30e2e247c34d830300061b6448f86a50be6188402e8ed11f1e455ca0b856d0ae604f491d840b0262058c138445180560042226c23705df0bbc9778e2e8887078422143438d620d0a01ed5a52a3200f2225ce512aaa01a2224d0c1286907a60e3852701fa07a221fc1f50c75099678b86d482ab17cc0aa826504f23e442878034836b014c09081b5029910d63a386170ae910b63a984d70c6d109e26a85eb0c69007e019801f04f90c6e052831a88274894200c5bd215a0d243ed43ef8f4656520f4c1e901550fae9ab81c1268d01360268003029908461ff821087bf064c17383de87cb0d5c87040b181624c8a18bd0cf062d0f7e79e894c868750cc48b87bf1cd63a2c1a185a687b71574ac1414587fe50da05cc0b9270a0d240a242918eb61ac48ea423f852208fc09342538f4a4fd40084223814e094c1114099803a02621ebd05902ea3f3203acd0300ea33c21eac0230a8617721e8c671202d0f3e1cb8ff903190f366e28dcf1d6e374a1e5c14723f90f060fa922e877f1e8c1ddc21d26910ec69ae874c83e325140f8439987023de21cac26d00a10e3e0bd88e48703091c02841438ed20a6c0a1437d87ae100a1bac76f24ca1d4c6c7435f84f2099401a435da00211ea11cd23b0839057611c80930d4a1e94a138729216214f4a8995750c46548402e835d0b2e057474c435da83616741308eb284731a941af891f04c21a941af887b123e14c4a90835d0996065c94b412d8e9a08e4096929686bf3ff47bb91a886bb024c2f9835d0f4a40cc90f435d8a6221ec2df952083b30c947d7402b86420c8c3b4802a81873afc90340819fae0762015c32106460d740158081018615d40a38fe31939030e336832107aa0c8a040c32106460a6c336835d0cbe19b4190832305360d748a3854106420c8c336835d05364f348a3402b86420c8c14d866d06ba197c36f91470a824cec0018605011e024406180cd005602049c483751f8a0d7a1bac74b2a160fe21afc64f0aea0e0c099877311fa551c4d2435d80060c84302835d005640bc013435d8e8e1aec2ba84bb0bbe56821a5c6bb0ae90c8e085800a86431a7c88543199b5616ac6cf4313a8261d240aa43059dce548216ec58d21f60b7217bcfe51d4e05c482942eb84961392115d37b29121e5210bc5370dfd06361ff820b24660632105c44904160ffc3d4880c8417085c3d483ff041e0bac94590250456082a175c7a907fe543216ec53f0bb90a76171829c85b71d1c73291fc85b30b0431342d18aae2252147c6a126b10636aed86a1031900262f98008850b1da48a0866905364daa108c211020352e42288767020108463b4866b0be24a3414d91470a8208441b386fd26d621ea108c29b0be21da4335928d1092451c2a0821108f6129c43d8621013e0a12144c2f722910a0699c818884eb1adc7084269a19e201212fc1b5261d003e3b4800e84a7000452f82f9200d092e156881884770e5c1b886a71bf64e14a0982e70146116411d832084870e5c9c281fb2826115c11d824306de41ca11dc5ff031e42bc46f80a507cd08ce58e8139150908ae12088b8845340fc28b414b8296501a106c1471e7e15d2105c4491f820632103c251040d0546a0f8147028242bc0a8420588764a6a0fec397270906c63b4829b036107ee1cb845b270907966d384d31b8907763b3845b125d003e007908483b71d4480a41d9872e0f120d8c66d20cd036606c80db0e0105760828e4c82af063c20d414b84561a52085c00300e903b624d95ec81d747f485e409d851e07ea03bc37312a101d603b807506da042c03c407780ea03b43b988fd00ee05ec03c8605178e0e143ab8c010ee623ec44e885908021aac53d8bf72976056421983d323220a2c1a6837906ce2ff43fb810f0c622fe42ae858280ef03b403a877311fa234c45f87a300f2100403b836d0d4631d42f194c1048e31dc22781b1062a) (ReplayFast.packedGroup 6 0x63c173815b089200cc05f826880ef38fc35182e700ed0a8e7b682a1852e1a4494b83e6852f0b9c351832f0626514c34c42778e8e158c2b28352819f2ed41ef8c6e81730e4405c40198032238a048c0910126033c0688fea816b02d417b403380661a8c30082e5046509c601a923b1cbd092e33881170ce2141a119c69711d61a6a109c21300dd088e1198bbe844328042f78df2840b17e432292190d2907b618f832d062906ce27284e7006606ca0f3c24b09c1078e3b387da81df03bc3b941cf86224d82091c02f0282048c17441c3a1363c2c0b990e68373413c75081711fc100262f98fdb00121a0418b41b7a98231d20d7c43120c105a6001840282cf027472840b1a4ca1ac4a748903240a128c19387bf01621c1a0aac75728d101b67c7806c82771d7c213412d88620c6a088c25d0791041e91d8276820b17cc08840ff8ece35e207dc6a3052d02fe2fc85fa807f32e46b080bf007e003207cc42521fa51448ac403f9ad20e5c01f842521fa0e84028839504c249140c7813c807f35a4028827304c235d41d784c3149600d2006cd61197202fc006803f01f619bc3358183077a35a40288375048e0afc82688fd1f3a213c1d581ab16b100fe6b080f904c200fa07dc3951ad103e61cb842521fa35a40288773048e09cc47e89c11e45003605f8397001a1894310824704e609843bc90fd1aba03e43d58f2302660eac3328853109a366c6c98dc511a24d3a07cc76905361942006c029001a00fe0288d68801b17c405f8183077a09b430a800d23620adc8c2400d83060ef46b391b107fe0af415280f906ea474c792914511fa00fca218325109e1f1c116800c81f3345c1ab8bf2817f35a40148d67079e0144123826d04c235743aa80bf01f621ec33580f881f70f3c02882471f1e35743aa876f11fa213c1d28389070e0eac483886f11f6480c48188cf0052359c9a180fb12f625fc5ec8bef14f23adc35b8e51027649340f085af084e081207dc051048e0f3c03f8d0881f31d543b788fd109e1a842f9938b0c4e091c13983ab0266265a05fcd1900fe2fd2058c0f50a4202c205ecdfb05760f9a04ec5e10d6e244c48a8917117e23043df958b10fe13ac383407f8ede23f4481883b0f7e01f68fa81c3294901c63b283ee80db05540f8404da1a2507a00ec6b724cd001e003800300e201348cc806d003a3d74a5f85bd00fa118c3b389230046100445a80df0206158c2659407283e4ca4096837d07c501f67ae800300e200740269199297e16f4201807d013a0d1c03f941f00464d2c0dc409d80fa01c41a395930376000c7ae8403009a4664036801d0a8e1c5415782b50ce21bec9bc8051017e26ac7ac8dc51d3a0c5455d8ae316062b2c54284d306ae128203ec0031eba100c038801d009a4664a5f85bd00fa1c54338807f2206507c011934b14b20b2a03ec04d233200742de807d00ff031c2659407283e07b47bb93511d2901f60018f5d080601c4026919900da52fc011807d222a037a03ec071003a01348cc85bd08021bc43a1859b1eee15d2038c5bd0f421e6c22e85bd0f421e6c1f88f5d215a1d0cadd84110e8201f400184030b3650aca5f804d233201b40f6807f152e371400586970ef23f6c038801d112e4ac4039806680ff409c1a2929f0206203a03ec0710b7a42b43a1859b009a4664036801d0ce245bc4d340718b7a1e843cd90ad0e8656ec208859b009a4664036801d291a2652036c5bd0a6214dc8e5401d8ac61e8403e80710b7a166c341953f00da01348cc94bf0b8e008c3788b6122d61a3481b81250ae60534033801d220e0a8480c407d8b7a3d74038916b0d1a0e2c0269199206e1e841f890ad0f36000c3a195bb0822523434b8fdb0ef2117405e810480e301b4026919900fa42b429b80710e7d01f68cc85bd0e86166c00192f480e301342de87a10f32100485681ed088a1bea036d087009a46642de8401215a14dc2b1859b2b76101c0db8445039e1a0c9b0404da97e16f43d0806d009a086c0d795bb0b3e1d0c200809d082501362de81690e86166ca15806d16c2000c092804d1eba175c20185731c86019c28d807f00a235746638c6915962d9c26c8d1680db2d8403680031c8501b6038807d01f216f47ae87a10f361f6c3a195bb03c652fc07d800b0b3601b4a2784fb0d5a000c1fd867101fe100c74440ff9b8a334c6818ce100d2484c48440f980fa16f43ed87430b3650ac00180711eba041c07f840300fd01f603880f900fa032407f8f5d000604162018671101d01f60f38f5d297e16f4082807d0a7a254c110410583ce42b47ae816681f33d74a5f810501f2079c5168271215a059e843822081f304142de87a10fb61e6c3a1833d0b3614f40b340719eba16f43d0802901f2041403884232acd01c64a7807081f316f4a0385bd01f21e843cd8f5d215a1d0cadd8411291a26540c98e8e81f300a4a5f853d103e0a8c91286fb0a1e059c07f80f904460144a5f85bd06b9088e2de94c92002000c7ae89ab297e11ec56d822317c62f545df8c1109b22c720b3d4bf0b7a393403e81672b750a8e29e86f1134d09c62e2853d280d08e63d1836d2a7907de07d91e882c710a4830415d848e0042089c5cb0a3501ae3d1953c80cf158c2ce941f22323c7a032c6b700d621cc383405d879e042a01dc423269900a633780290ac6))) (q (ReplayFast.packedGroup 6 0xf3c13982610be63e3c3398247016224541e181db0ede23f4481884f119e0e9439d838705be20cc41a92e110c24a0431b829f0f06110c251429fa64a353a0ccc2470162239ca4686ad0e0e151ca52937903321d9c29e85f30d423e3c1308273079e0a7c310942b057e0b0428d8d08853f4a5c1cd830481634954a41407180e202c2129c07110e90926038929882a701c40a9422980e2561a08dc07102350826038834e840f01c4acc41fb80e228ea0f8c0712589078e03887e6836301c43d841a580e224020cace9d15b502160ca869f010a094a0cac08508a218141fd837511f6480c47e88d3000606546358c7518ca435481885a909f6501c6ae85ab18c106560ca80850f4a094400887ff17cd065675f80850f4a18141fd800318d6499447e81950d3e06c422881a4810b18141fd8003048e02140f1819511fa0dd20f1c085048e1e94001869f034a3afc0d8c00328062eca0d2d5d92569021612381b1000602140cac8bf036e53040bd900b17e104668ca8119233d05864c88c8a81f71d7c10340b79b6a02dc07d4131883e113c1df4123991e306caec8df881f7359c01483fa816f02dc6be839501f5048606b800a81f70fec6da40d788461e843b3845b03f63f9c1fe88930b821fea05bcd7d1b6a035c05b8bea81ef01c43ab83572bb229047bc87bd126a1dbc3fb80f704920cd421b813311fa241c291883b10de13f40fc80f30fce4c0c16f93ed012a06948e38b86816f34341ab83fb016e042435681210ede1ef4483843310de03ec27e87a1197a002c49a86a10ef6069c2128b5c82431d5c3a98cbd251a35da084c357061e1fda07dc7670f421e5a077c30f00fd035e6da83fb1afa1e8c227841f00a20eec6ba40b780063182045c3ff1019022617a82f921fd021e39e885a80471e6c01185dc80ef422c3d4821d00de04240b0855880b30b9c2fc844900ee243a00cc2bf010e0edc2b9887b00b205340908099003247f492082ad284217c40e681690c4248cc3bc8122810f04cc12383b70ae60afc43d8059029a048415681cd04da03bc17582bd005235d478e85cb0baa151c04c930b24820a94220887b22b21de420f862102d21d041fc8fe7086616d444d956f1a7d01c65128071010b23f43b94083a21601e2038c0710106021c512808503f6499405b876e810b020c5128771144a1d5c3aa89c280e3000c07d808b010620ec51280d700e21dbc3aa898880e301c4042808927da26bc1288a5081af20ec06b40fb9076289402882470006035e1728083109e28948fd89768117022c0418a2500520b4c0438a2500f249943b781a3016f1d5451f408ba262020c0438a25011610948e782e88117289493b802b1429020e00189a31076021404480830116091c17f89828117020c512883b010a02240288a0d1272260a041c087109e01c4512808b08461a8c47d920308ce020c05b83df0ef600441239119074a1cec1c1873728264e140cb8433041247a43c486ad0f06482452a40b780e2241c437884f010e02dc12381950e960e0c3a483a701f6449a05bc087109e022c5068ebf1449022e0f88247074a0e0c036851c810f285c0438a25016e4f72043c08b149a021c0148a5a810f28940458a4d00a201c40438a5d24ca23f441d808501124fb413689928117289404580b79d722352045c087144a01c4233800b016e285404582d106ee201c52a408b816e285450e8a0d144a01c4233800b0ed2022c04280890be24034334933b072e035c11491611f5a0c249ef40d78d4a17c4334813122824034512807108ce002c3b48083011602241cb942109563b9c25980d7046e458205bc08b0112078a043c0b7010e285416588fd11a620ec5128071010a022414f93ed193e264c4999382853f00a4045808914b6078e2f4867c816f021c50a82cb11fa234c512807108ce002c0458089149a327c2f4845b14a215fc33f4087859623f446988a5144a01c4233800b0ece021c0458089016e29341cb845b06ee1ab433e82ef0f3a1ce416a8a42816f2894038846700160bdc1cb9421053e078c18183970ece470c05b857d0eee0fe401792ff0a59078e512807108ce002c1cb94210606156c0418e4f114a20ec043808b010a02240f185a90b2a164452393ed131a0b8c16d41e3944a01c423381e300150c0e1cb91c1037e10743bb89690a590a7e2f8876701ba1bd414f858d1db50bde512807108ce116c00542ef859623f44698a2500e2119c0058767011602242b193292842177c33e8a4c85d3499452a4071944a01c43b942d58b521642169d201146101c64ec807105a60b545128a0d265a042a16aca2500ba2942169c00311fa213c1e78e35144a26bc17789ca80e3276416988fd05aa01c4512810b05d221dc52640098012060a177c38120890026173800885d328941ca82d480e310a4512810b11a6022c044867b26e60ddc50a86ad00e229543d4956685ab289408588fd11a6022c04482d50cf64dcc1bb8a150d5a0ba40388a5485d32894028824711a60ddc356808926e62854045867b05d201c44cc42e990760b96042808905fd0b56512810b05aa24ccaed42d5944a042c47e883b010a022417f8247144a014450642d3879e2762168ca250116022471c926485971dcc51242bb870a2da2157c18b25c509a6a0982e7073e106422f81f6817f028c05283df0316) (q (ReplayFast.packedGroup 6 0x22c1b6806300860cac2d6920481c721dc045c3cf01c5016603180031b6601dc6da80430856219c0858ce5191201646fb926511f6216410e808b0f5209fc49d93e525da37e202cc0430856039435182e706e60162072c86701c736cc03b8db524ca23ec42c810b0006018c6448ce5126a04cc1c28043085608748a681c5268e513c57284c11d3a0b1432b8dd48117000c433810b1912339403b8db5008610ac10e8df71ef224d43d4893b048e04cc6fc914d06f60fac33682ce80c7010c14780631b66010c00180290f520874647808b073233a2031cdb300ee36d4021842b0f52087449d800318ea022c1cc8ce680872b4401f890b00c6010c09c80e480c301840be817701c612f40d840e38fae202407181ad03ae061a072c30f02ba1992031c0e5171e000c59480f9005a018c5c340e596f62e3c5c480f90786134c18787711206233c47e884f00062ca40db8b8701ca236c199822d050e1fac41241b781f2000c5948029171a01a45c5805104da003458a40f980062ca407c8399167503e603c8daa81db03b40088461034603fc15281dc81db03ac03c8cce81d7000c1e180790022091c7bc8c70810b002c17386a3084610641f380bf0021020e2f981890bea17dc26280f8808b011436086af1c2501c670288791c0d011613a8e0c807f35a40228003007e3584191877311fa22fc04181b706d631d4a7e80490ee623f445f88fb2406240c3df88d31aba01c40428d66810735a4022803f1ac20c8c3b988fb2406240c3df88fd11a622fc75f82551e9e35740428d671aca01c6a7e86b128aa0a44076403f9ad201140148071007e0a143b384630f421dcc028802d11fa091c7af884f074a04cc1c18435191a4da201fcd69008a01c43028399007d01c60148d670006266c63a8083164a01c42d28c6b000e3182041c00318ea00a46b3808300ee1ea4215821d078d020e0018395176631d40148d670016312c1ab8f83005a3192033c6b105a101166b480eb010601141e780eb1ac2020c6b4800305a6019c35182d880cf35a43b9890710de000c6b38d61157e019c16d8be72bb24c14625406787f601141cb800305ce504c21191211aea0b9c1208feb002209942879119098e019a16dcb0f2bb22c92169c0eb010635a416982da85bf012c98f81ca85b7358400182d997ce576462f42d39ad201141fd80210485020e0758d690d3e020c6b480eb010a3582075cd6900060b4c16d80eb0052359a075c77312061efc47e883b01d60144123807d05b10b6e16983c30be63e3c30282db007e35a43b988fd109e1d9c0288247074a0e0c1d842db9ad2000c1ca8bb285b30f3c62542d59da603d2169cd6900060b4c47e884f19720144123904518bd0b4e6b491ff19710b4646a891508dd020e0418d6084fb09cc02842698a4a09f20fbc39d1e81023e142808d85ce1094351808d063a37ec1b7826b011e0c4c0498268811f0b9c21286a3011a0c741358dfb06de023c0fb408d884a023405180a504d207de0c7818b03ed0b2e03b8007061e1dbc3d095d913fa34da154d135182d0a7e44e8859070a3f640ac83d30c5e160a14cc84d20890a1603b800a843f01ac098c21d00ee001c485407780ee0e540984211939e3de4326413180ee014410887a3089e1e5c0fd92c11d9601dc20f80070262170c24992a501be206c10f83068423084403b80510f46107c2279348842301dc028800700060874108861b0c3e084c3b2874309ca15d400c81171ae9084e15691028423107c9b042078d420b6443d41fb8f32150c3cb407783f60874a5e87a3040e115410985c306fe01da103c1fb0047113c10e94bd0f46464403785c1004507ee1e78007021651b20f1c573262d01be956806e83b73c4484f817321d507660cb85a281eb3c1c502852f08720e1443788570f8611ac2369045248e03c40ea8206803b1adc2f083c30ee610b472c801d217e481448181d9119e1efc970887f24a2147c07a81fa81b3130c06c41d38aca4d7a095c7550b0900b63b988fd109e00b40288247126217c4881866b22d104063a58383075100b6001802918ee04040168051048e04ac63d8c4d03331d441ab807f29d231d2095c0b300062ed2016c003005a0a1463b402d8e0617c4108866b005a45a2080c101000617c43b4877305fa02cc335916918ee455c3ba8c4d13fa2ed2075c00d00a1026e0e9852301e6111c41381e2812b00a493292011bc100360068199046e1d9c2f98f8f04e6025423d8c5b0e9a04ac8ba40958ece3e3c018839701d5003612380b1107a239c03e95d905e2098413983cf01360b5c17d82ff001a1c1404a8d290946346c2d485ab0662347204ac3cf048e076c3b788fd109e0eac09981ab053d00361e7827304c21a847c782470162239c38386ad251a275c04a847b0532003447084250aed025604a80b111ce076c3b788fd109e0eac09981ab059649441548b5685972d44154c4251ec10a7e1e78b4b084a063c086409b848e02c441e88e700fa0f3caec83c3291a4de435687090e0e0d441ac8547001a076c3b788fd109e0e941d58387053e0bfc0d5804101361f5c9708287055218748aa82a522490a7e12380b1107a239c03e95d926f2523435687070a8e00343848351053d0aa62f986a10c4200fc1dc82c105521be2006c6a1078612bc76b84a9057e0b0428d800c853f) (ReplayFast.packedGroup 6 0x2abc203821d02ca4fa4099806f0d5616a42198095138a23f43198cf48037001400d821d0f5210a402c810b00c6499447e88fb109e2164a65807f013a24ec03a838506da464457784332976377204ec13310ee042c92f8cee80ff532c43b821d2a9200341b69191086627142d58dbb1ce6376a031c10b00ee36fa00dc0590216006a02cc10b000a31c2021c09d1d6d010626184c518b500ae17386a31e52049c4ae8349067d005635b838e801b010c6d9800d008236d405b8003005204d402c802b0ea601fc6448a4519ca30543b9846111fa240c47d884f119e22740d18df70bd2118c8cd85c115ca37542d480df09a60e3493580150abe038431c95a702561b1411683a5049e054a015c043001a01046da8db3026a000c031802b182e5764645406380b200340208db50052339417e8df480b3010c0208db5001a36cc02c83c3001610948e74041801a36cc02c80410162002a020cdb3001a010c3b988fd11f622fc469920300c6010417880e52982000c2128397252600ac0b040e59b66018c3b9890710de23ec90188fd11a6003402c8043005234dc2128397252637d4042843308ae11644e2846d24a640aa020c04100c636cc3b988fb240623f4469800d008610941cb910b0d4a4a4c60a802b182d018e03f806281630c84021407f801a483c0214063808600348988df700860c84006404180860704006cdb300820e5403f8db300c6003402080590241018e6d8800d00c636ba042c29b0ed20ff2031c059001a36cc005877311fe010c02084311b6a1d4403188fb240623f446994e928660d6c2198085072e4a4ca9691351be902160208db31b6a53a43a8877311f6480ca1989030f7e515494a81e10a420bc447e88d31d7e09342a88a070e49018e69b8d3b0d620e5c1684041801a018c058804117f236cc02c8773120e21bc48187bf2bb234dc6fb92f71fa20d5c0848433010a37d2020c0b100c600346d980590ee623f4427804301ca03a405b8051008209cc079835713be038a079c0431b660144139898f01c501060218db300b2002c3b988fd01e6240c3df819b0e163e0c2a58041005a305a020c84f10760c041d5804104ad03a600680631b6603cc07494e881e736cc02c800b0ee6241c43788fd1076010c69d8c1925ee47d4077c425072e5122074cdb30ea20164006800b0ee623f442780b100c623ec90188d3008603a41ab8d3b074a50cc21283970e7610cc113841481d336cc3a8805900161dcc47d920311fa234c0218c19286610941cb843325260aa4a1740e5870236ca058c0631b6601640068773120e21bc48187bf0006314463a8bb925ee3f441ab94a50866322c042d4e90d5a3dc46da406380c6000c64740639b660e84091838100b236cc0068dff00161dcc47d920311fa234c4278043074a1cec1c1842500c637f494981cf1b69018e6d98059001a002c1d0802d024500366d98003001a018c09180631492010c12186a3008610c46d9805900c634f4524800d1bf233a43ab9361010a42fc045c24701e5021602180631b660164351843126c236d46748d3d1bfa50d435680a080c701646d980e500c603a404595d901622f740778085240a3b3c35694351a71021602c89df0efa36cc219808481df010c02c8db300c6022caec80b117ba277c12140b19b66018c04595d901d2499447d9203120e010c0588255049a0b5407b8bcb1316007460b839701de4814219815c81df17e43b483970e9a156c14d926511fa22fc3a8819b0d5a1af435f8667099200fc25e80ef086627143de835b01f1057689a942e81f3499447d889d0ea21dfc9fc81d5045209240a9858281ef039402184310d4609641218db301d2010c21880e50d4609643a8877d00b203ce0ad816d0109022e6d980e924ca23ec901800300b2314407980f7187e028476986ad011503de07480f3000626a4121804281e701640018c511b664994483886f12061efc3a8804317720d5c11294112bba322c2198c3f01df0a6c3b48acc81d3000c6378db300c657640218db5011a2fe2031c00d00c636d40018c8900b234dc3398db30086023460a80f719ca1d9c1654063801a29146d9804324ca23ec483920301d2090c03140e99b664994483886f12061efc3be80591a6e010c60a835725ee13f4084822523f25774219843b087a1dfc35686bd1bea03cc67290232ac217e40d284250ed20a6c1cb82c52252199c511927881cb091c6d9800d00b201fc0588ebf1a6d02c66d9800d00863de475f8a4519ca1dcc05888fd107a21ac42783a5070610941218c1523ea512497b407f800631ba006c00300b236cc1ca807f1a7a31445ee80e5048e00347bc8caa80ff36cc0288db300fe1dcc47e884f00860e540018c8f04fa3e3c12380e3875604cc047c42504c2440c79183b508f501fe0478db30be609f47c7839501c60394123826100fe47f40748bcb0ee61d9c47e8b470e9903a60778db280ff03941238db3011e038c6da875100fe36cc1ca8bcb0ee623f442783a50e7600b46038c1701d200fa072c0511b65038e1ca800317721dcc47e890310761efc1c0807c811f36cc1ca80030eae0144123808f00fe3de45dc408f9b660e64647408ba86a322a031c0430862339402c8d371b66023c6da80b91da603d46444059808652f40318db300b2082c08540599b6601dc6da80e300b2)))) (q (q (ReplayFast.packedGroup 6 0x23f44698193128e106c219845705ae0b8c4e2825b0b5213ec32093d30a4e3c5469140678ea2019a035c59b0019006e02e801a80c7132c00640598c0a001200dc605000a006c0138059003610940138499013a01ac00d84250ee6003447d920311fa000c04a83f718022fdc00e926d00c61ab40a1409d80d6006c01084250c0a1aac0b2800d0006001404a8773180a30045fb88fb003a16ac9018063011e49d204ad5d90ee6241c4378c7718f6313400e92f718e6023e219808480d7006c212860526c21e8403580048037023c30280030035023e25b877311fa05ec30280030036273a045d3610f4201ae8e0845b07d20ecc3428892806748cc1b6821d00d6119c10e87a9028a00cc6de8adb06da4644219800310ee088404580dd0196043c805800d011e373c1a18dd2811f38946f58cff057631d2045d35308ce08743d48145006610ac1b6919110ee022c10c80a3299610fc20881ed27d2027c15f92c91b9622cc37b408b86da4644a5e895080ff04c411c407b805e27b203bc0d5001901d6171915080df1de40f44053800e0032027c2510da1011e6428139170900f610292190c05005e01e80170572013c0298003000a0af471b8f65042609848fe8047001617cc350820700de001c9b082332b9615cc083406f802e001401e82b9057a52047b28047001617cc10381030006014c1098e3708f601bc2ee85731ec6338c766406f800a00f400b82b9057a52047b28047009e0984001805304263e5c1238777059a0842023c7a92621005e0028075066e00140018053042600f412380172232084200bc005007a01d47c785f30d42011c0b4801700de08cc4d58ce308f501be7c7923b0be61a8403b861d007e08dc8fe874d00f605ac08393610aee1dac037858880f700fc06d8f7b0fa901de791941f046e08ca023c053007a000c123814d0ae6011c2e59001042101d601e8005001601d430d95da80eb00f4002826104e6002c029800300ea01dc00c85751e461d2c7fc4077807e192c08c853303cd01d601e80050016187caed406f89c2195429c89d6808f0014005887b007a00fc02382bf0a3501562628f8f00ed014e0028053051e015400280531f1e00f4001806f098a01d403bc13d0282023a03ac005007a18747f9406f800a014c43d804702d21a8401e803f058210944ac4055872a0012029c005072a000c142800b00a6015463a8c7b29d239cc1a685ac80ab00f40058285048e3d7c099842b043a01548a6810d254e02aca424053802e335400b800318ee0e640024047903a1cd201ec051000900ae02981b51025005e01480058006005c01e802b24ca241c43788fb240623f401980790336001402388f108723c1c297806f176a267ca78846b0f9a082409787ec80df10e493288fb10b223f4427817b1d3e497c53d816f11d1011e61d817b178d001600b803d0056499447d889d10b2480c47e884f120e1d44002803300f2002c17886a3038202440238c3b01163afa023c06f1d3e497c9cd804680df2a346368831019d00f600b8079241e00f2031cbfd2bb231ca01ec0050016005c03c87a1000e05a40378779007a018c0f58671243a419414585b90dd241fc7fb922500ea268415a829500ee1d3410083cb0822068203bc779007e1034207869d03d211d428d4075a4524ddc258863f081a44da031c7a1000a05a4005908900c617e48328e5d05161ba43b2922926ee12c47ef88b080c700fc00b80050ee623ec03c87a102d24ffc03185e101a642fc25d824700ea0f442ba855b0e8622a411583a30c86467a03ac03f028e045c0d992b680df005c1c9807880c7368456a815919a100ae00b800500f2002c037877311fa00ac03183f6805704cc00280170ee623f4450806f00f2002c1fb843100560e0c9398c7a80df0014005801700b201e2019c01700f20014005803300b3292c212816527d217343bd4033802e0014037803300f2052402c4033802e01e4037800502d2050401f800b0d4606bc2188033052e0a84914811712b2012c05e406f8006001400b807900160164031c1af006609dc151857480b34c043b688fd109e329c626904717b5005e0028d1f199e001407580170006002c3d081af00c62eec02c8a8c80c71d5c002801701d6002c3d081af0ee223ec42c8007001a0e140318a7d18121574a5d829f08660a2c610406395a601663ab8005002e03ac00587a10ee205a421291cf007a367c6dd815913fa487484440179b7e333c00280eb0006005c00583210eae01645dd8c250ede23ec483920305a9016621c819b0eae504463b8a4f23fe0e1421c88fd11f6241c427920310b221bc07a8f07140a0554aee846d0d961b3491c81df06aa092200bc017000a002c01f805911f6480c44e806319ea336c1ef800d183a49b40568cec80c722840028003001601bc3b788fb24060f7c0068073192e018c63f40739ef238ac3de406f800a002c351920d000610cc21c9385192e1d2c1ce839f126a0a8489340638b56498a023c9351ef2011c1c2875711ae21bc78d80a10872271467580f52bba491c297832903aa18b414180f103e2046c8694005821601dc6df800502164994031800d11f622746cf883115a5018e0858cce80b34994855401b8ac601ba002c563000a006c02c806300df0044039807a80c7576c20f87a90ac6292c08580771e9a) (q (ReplayFast.packedGroup 6 0x118c07f81dd266e3f9c15982ab0ef2487c39940cf819e001c09440cf8db21a7c003800d00520014001941700e601c40d180790aba01f412880cf20e20f64202833e819f1d940568e9305310316039825100f1030e1cf815681834fa40064005800a36f2023c005008d02f60028222817300140ca40b7800a2b6a058c005044102b60028dc4815700141e640a1800a498204fc00503c90276002890a813700141464097800a1f4204ac005144d02460028dee811f0014670408b800a321203ec00519ad01e60028c0280e7001463c4071800a369a034c0051a4d019e0028dce80b300145104055800a2dda028c005188d01360028c32808b001461a403d800a374a01dc0051be500b60028d06803f0014651401b800a2eb200bc005182100460028b30801f497406f400b9b96001600580290009002e0028017072e006c008826104e6002c7e4845b0ece47f43a685f32522108421a400b8016006c0088247001e00143b989030f7e23f441d806716962de45ba807d06ae53a45b9400b8016006c0088247001e1dcc483886f11fa213c03383ab0272069c56c84fd1561002e00d8011048e00140058068801f001400b800b0036000c01f800f1f1e17cc01d805104fa00b48fe8735270e4134109847b003e169400690010b9e172c01e85730032081c28d403d832e338c1f0813e803f002c00d8b10801f0014005801b000600441238261096e292c007804d075e04f2007c01b0022091c002800b000e01a2002c0050016006c0018011048e007ca368c712232131c026400b80360044136800b000e001400d801104da003c01e83ad28d900f600d801104da003c914826b04ba108c00b8fd723fa0e5c002945701024ddc0ec946c801f006c008826b04ba108c00b8fd723fa0e5c136803d28ae131c791801b002209b421183970536003c15f8054807b006c0088423002e0e5c01f826d000a402c3388071007a10cc19d82a700b100f600d801104da005c80584230ee623ec901826b000a01143c192750d5a00f42d486a305ce1ff49558105200225c2038c01b002209b400b900b0ce209ac12e84231fae47f400183970ee623ec901803f000a0adc15e805908660f74022874d0f0600f46fd9413036a041202cc4231e524e14185803d030615dc2a240558cc202143568433240a0112024c59d0019011600d8067000a025a020c191001900f60228070803b158c006401b802e010400e8767003601447c785f304fa09848fe93868037005c00e876700821dcc03380050f4206bc0d1801b1a3e27f45fd401d8082019c0108049002e0174212803f0006126400e805100761a8402a887b057e0b0401e8958803b005c3b988fb2406001402c831924ea023c00e4049802e0e5c2128563128e4ecc0c984071e9a090422b9227245207dc0a0951702a1010600b804100920e5c80582348093010400b89f3009101660028dbe809301240208017072e251c9d98f4d00b20f747e191650ed2092a024c0410bca292c001839500a244c41238261027a01240268068809301044f98016808301048988041201600fc00280411b72003400b877311f622749018903119e367c03b8dbf0b0249b41fa8db70d5a13247824041800a01045078017072a019c3b989030f7e276c50f898514322494a5286b100910106039807900a209cc13091fd048e0e5400b877311fa213c020874d0ece038c034c067000631dc6268bb5033231ea020c051048e0e5400b877311fa213c03380030082040463b8c75189a2ed40cc806880f301441ca80030182062203bc425011501a600b877312061efc467803f005a01dc034811480ef2ff4508804880e7003400b877300ce001400d8d1f1b7201cc6df87a10ece27f406b8bfa80e7005c3b988fb24061d4493780ef2865019e1e7801680bb08ec121404987861dcc48189070f7e21bca5291f909fa4bdc19a809a80770bb48a8401d800a36dc72c8dba803700146dd400ba8da001602e803b000a002c3b988fd117e0074a608247002253f425d801b08460e5c47f80670c0a1c0c039804913e6251c9f4941f00b24dec1ee824a8093006c01d80050846002c1cb877311fe007403388fd117e530412394fd097601cc00881851206233c47d8703001a035c02485e3007636a45148c7b12aa371c2ae824d115201a435783890276094a039c01100163ac41cb87030ed201dc03980d71a5101de1a5874c80e70a740088eb10ee6241c4378423079647f405281cb03f2023c236405984ce4ca200ec00500161dcc47e88bf072e006c00e801116e6091c38f860b01861da42ef9491018a098c3e4401d80360014005803b0e06007406b8dcc803b0014005839700761dcc6d18a1911f6007404a8dc111760032002c01b0076001468d86a308464d846d4875100b201e405c8ccb0cb201cc63640058c0a1d5400280598e06006c351842326c2024417383971f3e504c12180111e72091c88b947d097615d40018f1e8077006c01d8423037a0174692403b8036119c01d87a108460164830812080b3006c302813501d900ee01d801b2016374201dc46724ca23ec90188fd11a622fc00d842300b2002c7588397037a36946e494c10076091c6e180110ed2025403b4059803601640fe8433138a16a421181bd1b4a2b642d58361001a4fa45ba4095803610c43b9890710de) (ReplayFast.packedGroup 6 0x216474988a9297602b42f18046800f000c00b83ff0b5202dc00c8433000e007c028804b0115001e00b801908660ffc2d4800700fa00f43ae87c524bd006600480e4802f00247f48000801301940048017003202dc0038023070a497c426920310b216a4000820f0866498ca5d803a8047000492d807c802f00640048003000e1ea420f83cf016201542478433002e007c0168b97070a4afa00bc0550f52006420f83cf28de0dec00b8379016e17742ac805f0a6214dc07081f31de216ac038401986f6005c1bc87a905560b1423b84851d96006406d80230ab21772011c1ef0072000200cc3670f524a2c00c86610a7e14a200bc01700130de41bd87a9000200e40048022802f005c1b3837b008a013419b8096809b02dcaed804d009e46c48d682c70c323bd40699196809f02dc00383ff058a121416190391e4a47bc06985732b4a070a026c37906f6001c02682c5090a0b0c81c8f2521ea3dec0b9901b215101368d882c70c32521c77a919701aa4682022c183287e085c3508452802f02b41bd834d000600142f08017003e31dc02b808b11ce2304068887e802f0db41bd834d0006001c022804f10a6245c81e804d002e3adc2d485ab01820002027c8c30f7e50f4a2580a0808b013c022405781ce007a025c159010e4962023c0af001500fe14580ac803714ec0614007800e00a4002920f0001001e09980070002453410e842b0096071450980b8800f01543d480b50bba0ffc13d87a9016a17742a38133016e000c00385750e861d1c3a5801d21f600fc023809b003603a406b82c90562198cab180ac808f15d43a587a90bba1d0c87d87470a8e02dc8a68067009603f42ac853709820b1415991910cce10cc0568759007900fe3a192c0800f0ffc3d480b50bba04cc05b934b09820b1415f82b3007e001c8a68033029d00fe05b87a90bba4d2c09984c10ada12ec2a380470e8a1dac335863d000a015c00594fd118a222401f817107ae01ae03386b10079015e3d481330bba058c0a780ea808f1ea42ee80b7269604cc260939d0006011c02b86192bb5015e3a492e7269602dc09987a90ce2199ca2c815b2a7610340a780a7229a02f2023c56d097602dc00181330e9a12ac0f5861300163ddc00284c729fa01ac02b88bd229a480c04d80470522006a074c0470b56006a06bc1db01ae39fc0b78ea881af04cc06a8175037102d605a83ff1ec502d63d48133016e172c07485750e861d2c16e80ed016a03bc0dc80d301ae3a8a077c17502de39dc06b8e7881db1ea409980e90aea1d2c3a182dd016e172c16480ed02de426485380d7214103b687990e501ae43b2074c13301d2012c075d14d000103a609980b7098200048a6842b038a015c01993b70f52482c30c9445254e19c415986ab2322032c4d0843e80ab0874000400780060154003805280ab02dc09c80548037007c09c801a81cb464400040e384c2067a070c01d0b9601aa01fc4f9007d035e275803e81ab13b401f40d389e200fa068c4d3007d03362c385c88187161c96440bb8b0e145a006c59f001902a62d0800c813f143c006409d8b76003204cc5bf001902260c9800c80db15a400640618ad6003200cc0db0031004611e801080bb033c97d405b9d62017201cc0330071010e26181d2806f033c90e402b884a030a00cc0d107a90046149823e8013033408f40078b4a0042000c009013a161c525856300aa000c03980010ed20e5c9c394210bf255a400280b7032e00fc1e28037000e01a400c8139040611b4434886b117e20444278801207a04dc48c8060800f000404e8a4b0319000602a800300e601f41c28071013a001c06b80b713565314428813902b2214c426885500d21efc42c87c10f52107ca5d8433005605dc0fc81a9092200041b680a88057107c3d48055000601cc05b8139013a00241568099033a00ac166805b128605dc0bc803f000a07e40d484911ea23d241a6837b06da13c438580a0803310cc3b48397270e44d49634009813a292c06b8009015a010c0148067007e027c03c8055003221fc46588c1109e239c11280690006063403980b7298a01f200cc09d008600fc1d680ad0bbe17a400586a10112081ca0f862700da00640894089813a001c021802900ce02b406b86b70ac60eb401f809f001201e42f4800b04821a842ef814b0a1e17b4302910101aa1874044921b058a4682044c0891bda3ea48bf80bb223d022606980891f020bcc7c6408981120a2206ac09d0ac60eb401f809f001201548808fa7035615cc816406da80e143c3508a4b283e189c092847a8087010c3d280ad000a035c03686c100161a7ca9f80ad000a1784004807900aa01cc128860b118e215c81e8139016d01b601f80ad001201e403880fb00cb000c039404381aa035a004d00b00ce027406b8009000a001c056803f0ce2010c2d4940728560192004c0ad013a035c805806701c210cc35b80070846000c354923300da002401f8069013e0eb421c821323ca468403e842f039a0acc1cb87410fe1038606e800500da00fc005844b00e103760b3803e81af0274003803c81ab027400380050ce20eb4032c03f015a019c038809f0d6e3d1c03291e509761274340931f283d034e87f8f6b05ea4412067c007001a01c42ae91ed00f2000c039809500520014067800b0bc61e7c9a2807d08c2))) (q (ReplayFast.packedGroup 6 0x8e0678066803f1e843b285b90de6037c22e879680130024000401b800a000200cc00f0b724a842eb806e802f007ca808775001d005600286a1001d00462f48e5729e5003e0048393002e003c0029131002a091c06c80190c4e13140088023031e006c01a802705ae4542013c03d00e207442d5802c804700140048393002e005412380190c4e131421281e28023001400a824701b200241c980170032189c262842500224d641f98a56802300240028015048e03641c980170032189c262800f031e006c9ac8169017600d491d9131084a07440c18097002209148d382d70b1600b200cc749010500560019359000a0e4c898800f004210940348073007a019c1f2807d072e0064006817f114e246c0388a1b0b561d6c14884fb0f0209bc005400d86ae21bc420802a800b000c0118027001a109424c80050042001c018803308660214056801500e500ce03380692aa201c200ac067002a01a2018c0090006001c0118425004e1264010800500ce01a403980c507ca01f2017c0c7042a062c9cc4023800600f40678067001210940118007000a0084004807700e601a403e912f230610cc01f402bab6647d200dc03505da1ff434d853d1f9d00360048425001a43f400d400d884a02240fb800d001e1264004874b07220e7c02480a904d20274049868b006a10642938823043a489423e8030804f001400480268047033ca9c4021801201e200dc425011200741068425011200340fb89ef262d00661ab841b082e0b5c219883e801f02241c9800f002f4d64010400f884a1dec007801703ee003400c874b00c2105c20d8035068212fa00cc5cd0091005e00b801d0151005e9ac84250ef60e4c00480170092174c0e385271376380c0234017801e01b4289400f813a0302006c06d013e02a2004c425002e003400481bf05c210943b3845b001e19cc3ba808500b9005e00d877a8013003400c801708ba00242e08095244900260068019089e002422e845f002e05a47b180b70b82033c2128fd501be028c86594f5038e051c20780230222047200bc00d000601cc004801908be113c0678005084a02dc0b4816b004600ac2eb80168057025495040238ce2422403e815900e1005e0b480b7002e040c16f40179d3a04cc00b807c8033003403f8019001a002401186b51ee21e8405681bb0f2e00dc9bd8169152d008e00c82d70012001400785e3000601cc356867911aa008c044802580fa0f6c0384023803600641708fbd001a109420b874503f61dec912830d1109006e3d0800c80330024002800f0bc600340018073084a106420a80890e8a1e843cc85a900fa01c42ae8763115a02dc451924e801f0034046800a801b00cc007818b031e0064208801b001606bc02d86a3004256b43c5800c80370704033803300d2003c04480710032002421981c10aba00142f182f1007a016403582910b561d6c011891b24e252b4a7c823110de0d6c27f846d0e4a07fc05b4019801e022400c855d00e10066019800f031e062c01081c100120014212802b082a00943a583830e920e5c058801b001606bc71f80190542445c79192e304bd006e2f188cd122a006a015c00f01120704004800505ae0b9c00585e30056234448b8071007a0a44033401b807a01ac0348f0700f900663518021017e0f9a007c033038200240028425001e006420c952d082e0b5c17383830016178c01588d511a2245c05888cd0aba00ec0488d1b296e023a00cc433001e00cc01081c100120014212801b041a02dc0178003007a019c00c80dd010202b2018c37d1dd900be0a0807a805701ac33c401b8e9600cc0108425246e0b8c00d80a523f9006e1e581c8801f018c0198021084a003c0e3802b0436006a015c4250832105c170874b244a0274024400f8066008421280a5014600ac04e802f0132003a017c0330042029401580a3003500ae020804900da09c200dc0331e7a02741e0803d0866002c044842508361d2c3a28749072e02a402484fb1f86011c46e90f9068a199c056400d825a47a2004c0b3003600240068029006600844a2800b015a025c0c185e900ce00f4017802305ae00ac1408f7f12cd00be01e807101a216ac8f140238cf2234448b829100e1006e004800d005200cc01089450016000c03985a90036008c29f802f005602cc05685e900e202ac2ae89152b0601f414080431cca01d4915402f8b520034014894505ae02cc016c00b015a025c2f48679250a02aa011cf8b0ba600340198021084a00b4011802f0062063c015885f038e028c1e04023804600240068033008a00e4023c425083610640fa9446808b00340198021005a3e2c2e986a9084a0b8c01a8045038e0c2406c40458012003401cc18b019900b67c585d30d5210940068033004209e40528527055e0c7a011c42506c60b843548fa0801300340198021084a02240049567013202742e98527038e028c06f82e10056106c948874b073a02a482f8966803f14f4061400d884a0602004c089084a0024020804901261d1c25a86a904e20d7c79f86268013022400640078002002410f80092322001c0658039011210cc7f483ff016e000c00c4007800e422c00491912bb610cc7f483ff043a000c05b806f01120066039807d007a0aec0384017802e01c2003c009043e001a00bc0530aba0e1492f8763109a) (q (ReplayFast.packedGroup 3 0xc00d800b00020054212807123b616ac3ad892d00fa49c448d83970866105400682d7048e08bc016400b8d62002c00a8000800b00f4001c053000601cc00080230012008400a800b000a02b435785e9000e01dc034802511ce5292002c0050b52008c004800f005e00842128095003e01c410d855d000e02dc03b816902d601a403e8357113e05640998e8d20ed001600a8009001e00bc3ba8425000a004405687650b725194296866b1dfe17c400b845d012a006495086f3244a103c08180fd002643ec071815f03950046011800f0eea3f9c00a800b001200bc038807d0aba0e1400880070b1602dc0b4816b29b9) (ReplayFast.packedGroup 1 0x9000e01a4000800500060074003800f002a030404485cf01524e6444289bb0192011a002c01b0052001403c806706ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40353 : (runProg 6 (evenMask 217) (s40353,get4 s40353 0) p40353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h64 h84 h93 h102 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7102,(R u1 Z4 1)⟩,⟨Z769,(R (R Z4506 u100 100) u124 124),Z769,Z769⟩,⟨(R u84 Z1431 84),(R (R Z5265 u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),(R Z5835 u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3649,(R Z7249 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z928,(R Z4780 u76 76),Z928,Z928⟩,⟨Z1644,(R Z5385 u107 107),Z1644,Z1644⟩,⟨Z2746,(R Z6762 u52 52),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R Z7510 u52 52),(R u71 Z366 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4900 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1893 u38 38),Z5505,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2877,Z6856,Z2877,Z2877⟩⟩,⟨⟨Z606,(R (R Z4210 u38 38) u102 102),(R Z7721 u52 52),Z606⟩,⟨Z1232,(R Z5025 u107 107),Z1232,Z1232⟩,⟨(R Z2212 u44 44),(R Z5694 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6975,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,Z7145,(R u65 Z24 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4545 u38 38) u102 102) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5298,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2607 u122 122),(R Z5869 u124 124),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z284,Z3719,(R Z7276 u52 52),Z284⟩,⟨Z969,(R Z4805 u76 76),Z969,Z969⟩,⟨(R u1 Z1674 1),Z5416,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2803 126),Z6785,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3923,Z7558,(R u65 Z418 65)⟩,⟨Z1129,Z4937,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z5603 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z6881 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4270 u38 38) u102 102),(R Z7753 u28 28),(R u46 Z656 46)⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5720 u38 38) u102 102) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7009,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,Z7185,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4625,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1572,Z5321,Z1572,Z1572⟩,⟨Z2643,Z6726,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R Z7434 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1012 84),(R (R Z4841 u76 76) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5449 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2836,Z6810,Z2836,Z2836⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4014 u76 76) u107 107),(R Z7616 u52 52),(R u106 Z473 106)⟩,⟨(R u71 Z1169 71),Z4962,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5638,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z695,(R Z4334 u107 107),Z7797,Z695⟩,⟨(R Z1340 u122 122),Z5207,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u112 Z2435 112),(R (R Z5743 u38 38) u102 102),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,Z7044,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,Z7208,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R Z4734 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1597,(R Z5355 u100 100),Z1597,Z1597⟩,⟨Z2662,Z6745,Z2662,Z2662⟩⟩,⟨⟨Z334,Z3825,Z7463,Z334⟩,⟨(R u93 Z1051 93),(R (R Z4872 u76 76) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5479 u107 107) u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2857,Z6836,Z2857,Z2857⟩⟩,⟨⟨Z519,(R Z4076 u100 100),(R Z7676 u52 52),Z519⟩,⟨(R Z1207 u20 20),(R Z4997 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2099 57),(R (R (R Z5657 u38 38) u100 100) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z6941,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4447,(R Z7830 u52 52),(R u7 Z725 7)⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨(R u57 Z2509 57),(R Z5806 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R Z7116 u52 52),(R u1 Z12 1)⟩,⟨Z779,(R (R Z4524 u38 38) u102 102),Z779,Z779⟩,⟨(R u93 Z1478 93),(R Z5279 u107 107),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5855 u124 124),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3658,(R (R Z7255 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R Z4784 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1652,Z5391,Z1652,Z1652⟩,⟨Z2752,Z6766,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R Z7522 u28 28),(R u71 Z370 71)⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨Z1908,(R (R (R Z5587 u38 38) u100 100) u102 102),Z1908,Z1908⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6861 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z626,(R Z4219 u107 107),(R Z7735 u28 28),Z626⟩,⟨(R u57 Z1245 57),Z5031,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2296 46),(R Z5698 u100 100),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3242,(R Z6982 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7153,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R (R Z4549 u38 38) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u126 Z1541 126),Z5303,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u122 122),Z6713,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z3742,(R Z7292 u52 52),(R Z295 u102 102)⟩,⟨(R u84 Z1000 84),(R Z4810 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1692 65),(R Z5434 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z6790,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3939 u107 107),Z7585,(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z4944,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5607 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2925,Z6885,Z2925,Z2925⟩⟩,⟨⟨(R u46 Z667 46),Z4284,(R Z7760 u28 28),(R u46 Z667 46)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5054 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2401,Z2401⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7021,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,Z7191,(R u1 Z45 1)⟩,⟨Z869,Z4640,Z869,Z869⟩,⟨(R u93 Z1580 93),Z5326,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2647,Z6731,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z3784,(R Z7442 u52 52),(R u71 Z321 71)⟩,⟨(R u84 Z1016 84),(R (R Z4846 u76 76) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,(R Z5453 u100 100),Z1765,Z1765⟩,⟨Z2840,(R Z6816 u52 52),Z2840,Z2840⟩⟩,⟨⟨(R u106 Z485 106),(R Z4033 u76 76),Z7636,(R u106 Z485 106)⟩,⟨(R u71 Z1175 71),(R Z4979 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z5642,Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z6903,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z703 u110 110),Z4356,Z7802,(R Z703 u110 110)⟩,⟨Z1358,(R Z5213 u107 107),Z1358,Z1358⟩,⟨(R Z2453 u107 107),(R (R Z5747 u38 38) u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3352,Z7050,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3615,Z7215,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4742 u76 76) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,(R (R Z5361 u100 100) u124 124),Z1614,Z1614⟩,⟨Z2693,Z6749,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z338 7),Z3829,Z7469,(R u7 Z338 7)⟩,⟨(R u93 Z1060 93),(R Z4879 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1817 u107 107),Z5485,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2862,(R Z6840 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4099,(R Z7691 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R u84 Z1215 84),(R Z5001 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z5661 u38 38) u100 100) u102 102) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z6949 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4462 u124 124),(R Z7835 u52 52),(R u71 Z740 71)⟩,⟨Z1385,(R (R Z5249 u100 100) u107 107),Z1385,Z1385⟩,⟨(R u57 Z2518 57),(R Z5811 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3390,(R Z7080 u52 52),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R Z7129 u28 28),(R u1 Z16 1)⟩,⟨(R Z784 u48 48),(R (R Z4533 u38 38) u102 102),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u93 Z1487 93),(R (R Z5283 u107 107) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5859,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3666,Z7262,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z944 84),(R Z4793 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1656,(R Z5395 u124 124),Z1656,Z1656⟩,⟨Z2761,Z6773,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R Z7526 u28 28),(R u1 Z392 1)⟩,⟨Z1118,(R (R Z4926 u38 38) u102 102),Z1118,Z1118⟩,⟨(R Z1919 u102 102),(R Z5593 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2908,Z6866,Z2908,Z2908⟩⟩,⟨⟨Z632,Z4231,(R Z7743 u28 28),Z632⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5042,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2321 u61 61),(R Z5702 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3256,Z6987,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,Z7164,(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R Z4599 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u126 Z1546 126),Z5309,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z6717,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3750,(R Z7355 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1700 65),Z5439,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2827,Z6795,Z2827,Z2827⟩⟩,⟨⟨Z436,Z3971,(R Z7591 u28 28),Z436⟩,⟨(R u7 Z1146 7),(R Z4950 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5622 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2929,Z6889,Z2929,Z2929⟩⟩,⟨⟨Z680,(R Z4308 u124 124),(R (R Z7768 u28 28) u52 52),Z680⟩,⟨Z1322,Z5195,Z1322,Z1322⟩,⟨Z2420,(R (R Z5729 u38 38) u102 102),Z2420,Z2420⟩,⟨Z3321,(R Z7029 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7195,(R u65 Z65 65)⟩,⟨Z882,Z4683,Z882,Z882⟩,⟨Z1586,Z5344,Z1586,Z1586⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3801,(R Z7447 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1771,(R (R Z5459 u38 38) u102 102),Z1771,Z1771⟩,⟨Z2848,Z6822,Z2848,Z2848⟩⟩,⟨⟨Z496,(R (R Z4042 u76 76) u124 124),(R Z7646 u28 28),Z496⟩,⟨Z1186,Z4986,Z1186,Z1186⟩,⟨(R (R Z2054 u38 38) u48 48),Z5647,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3019 57),Z6909,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4366,(R Z7815 u52 52),(R u7 Z710 7)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2489 112),(R (R Z5751 u38 38) u102 102),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3359,(R Z7058 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R Z7225 u52 52),Z141⟩,⟨(R u84 Z905 84),(R Z4748 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5367 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6753,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),Z3837,(R Z7477 u52 52),(R u7 Z342 7)⟩,⟨Z1076,(R (R Z4892 u76 76) u124 124),Z1076,Z1076⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨Z2866,(R Z6845 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z548,(R Z4114 u124 124),Z7698,Z548⟩,⟨(R u84 Z1221 84),(R (R Z5007 u38 38) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u106 Z2171 106),(R (R Z5677 u100 100) u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6957 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4470 u38 38) u100 100) u102 102),(R Z7852 u52 52),(R u71 Z748 71)⟩,⟨Z1389,(R Z5254 u100 100),Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R Z5815 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3415,(R Z7085 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R Z7136 u28 28),(R u65 Z20 65)⟩,⟨Z798,(R (R Z4540 u38 38) u102 102),Z798,Z798⟩,⟨(R (R u93 Z1497 93) u125 125),Z5288,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2598,(R Z5864 u124 124),Z2598,Z2598⟩⟩,⟨⟨Z268,Z3691,(R Z7270 u52 52),Z268⟩,⟨(R u84 Z950 84),(R Z4798 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1663 1),Z5409,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2769 u125 125),Z6780,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z3885,Z7541,(R u1 Z401 1)⟩,⟨Z1125,Z4933,Z1125,Z1125⟩,⟨Z1923,(R Z5597 u100 100),Z1923,Z1923⟩,⟨Z2913,(R Z6872 u52 52),Z2913,Z2913⟩⟩,⟨⟨Z647,Z4251,(R Z7748 u28 28),Z647⟩,⟨(R u121 Z1276 121),Z5046,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z5706 u100 100),Z2339,Z2339⟩,⟨(R Z3260 u125 125),(R Z6996 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R Z7172 u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4611 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1560,(R Z5315 u100 100),Z1560,Z1560⟩,⟨(R Z2637 u52 52),(R Z6721 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3757,Z7416,(R u7 Z312 7)⟩,⟨(R u84 Z1008 84),(R Z4835 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1706,(R (R (R Z5443 u38 38) u100 100) u102 102),Z1706,Z1706⟩,⟨Z2831,Z6801,Z2831,Z2831⟩⟩,⟨⟨Z452,(R Z3998 u76 76),Z7605,Z452⟩,⟨(R u71 Z1161 71),(R Z4957 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5627,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z686,(R (R Z4325 u38 38) u102 102),Z7777,Z686⟩,⟨Z1331,Z5200,Z1331,Z1331⟩,⟨Z2427,(R (R Z5739 u38 38) u102 102),Z2427,Z2427⟩,⟨Z3327,Z7039,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7201,(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4706,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u93 Z1591 93),Z5349,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2658,Z6740,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3809,(R Z7452 u28 28),(R u71 Z330 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z4856 u38 38) u76 76) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1787,(R (R Z5463 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2853,Z6830,Z2853,Z2853⟩⟩,⟨⟨Z503,Z4064,Z7660,Z503⟩,⟨Z1198,(R (R (R Z4991 u38 38) u100 100) u102 102),Z1198,Z1198⟩,⟨(R (R Z2079 u100 100) u102 102),Z5651,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3029 57),(R Z6922 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4427 u38 38) u102 102),(R Z7821 u52 52),(R u7 Z719 7)⟩,⟨Z1372,(R Z5235 u100 100),Z1372,Z1372⟩,⟨(R u112 (R u108 Z2499 108) 112),(R (R Z5794 u107 107) u124 124),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3376,Z7065,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z163,Z3642,Z7241,Z163⟩,⟨Z909,(R (R Z4772 u76 76) u100 100),Z909,Z909⟩,⟨Z1638,(R (R (R Z5371 u38 38) u102 102) u124 124),Z1638,Z1638⟩,⟨(R (R Z2741 u54 54) u61 61),Z6757,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z3854,Z7494,(R u71 Z362 71)⟩,⟨Z1088,(R (R Z4896 u76 76) u124 124),Z1088,Z1088⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5501 u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2873,Z6849,Z2873,Z2873⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4193,Z7709,(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1225 84),(R (R Z5011 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2204,(R Z5683 u100 100),Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z6964,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,(R Z4496 u100 100),Z758,Z758⟩,⟨Z1393,(R (R Z5260 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u121 Z2544 121),Z5825,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3425,Z7094,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7105 u52 52),(R u1 Z5 1)⟩,⟨Z770,(R Z4512 u100 100),Z770,Z770⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z5266 u38 38) u102 102) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2556,(R Z5837 u124 124),Z2556,Z2556⟩⟩,⟨⟨Z194,Z3651,(R Z7250 u28 28),Z194⟩,⟨Z932,(R Z4781 u76 76),Z932,Z932⟩,⟨Z1646,(R Z5387 u107 107),Z1646,Z1646⟩,⟨Z2748,Z6763,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R Z7512 u28 28),(R u71 Z367 71)⟩,⟨Z1103,(R (R Z4901 u76 76) u124 124),Z1103,Z1103⟩,⟨(R Z1894 u38 38),(R Z5506 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4211 u38 38) u102 102),Z7724,(R Z620 u29 29)⟩,⟨Z1235,(R Z5026 u107 107),Z1235,Z1235⟩,⟨(R Z2213 u44 44),(R Z5695 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6976,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,Z7147,(R u65 Z25 65)⟩,⟨Z811,(R (R (R Z4546 u38 38) u102 102) u124 124),Z811,Z811⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5299,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2608 u122 122),Z5870,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z287,Z3722,Z7277,Z287⟩,⟨(R u84 Z997 84),(R Z4807 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1675 1),(R Z5417 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2807 126),Z6786,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3927 u100 100),(R Z7566 u52 52),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z4939,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5604 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2921,Z6882,Z2921,Z2921⟩⟩,⟨⟨Z657,(R (R Z4271 u38 38) u102 102),(R Z7754 u28 28),Z657⟩,⟨Z1296,Z5051,Z1296,Z1296⟩,⟨(R Z2347 u125 125),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3294 126),(R Z7014 u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7186 u52 52),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4627,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1574 u29 29),Z5322,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2644,Z6728,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z318 71),Z3780,Z7436,(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 Z1746 106),(R Z5450 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2837,Z6811,Z2837,Z2837⟩⟩,⟨⟨(R u106 Z476 106),(R Z4018 u76 76),Z7624,(R u106 Z476 106)⟩,⟨(R u71 Z1171 71),Z4963,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5639,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z6899 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4335 u107 107),Z7798,(R Z700 u110 110)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u112 Z2437 112),(R (R Z5744 u38 38) u102 102),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z7045,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,Z7210,(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R Z4738 u76 76),Z895,Z895⟩,⟨Z1598,(R Z5357 u100 100),Z1598,Z1598⟩,⟨Z2663,(R Z6746 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3826,Z7465,(R u7 Z335 7)⟩,⟨(R u93 Z1054 93),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1814 u100 100),(R Z5480 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2858,(R Z6837 u52 52),Z2858,Z2858⟩⟩,⟨⟨Z531,(R (R Z4077 u38 38) u102 102),(R Z7685 u52 52),Z531⟩,⟨(R u84 Z1209 84),(R Z4998 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5658 u38 38) u100 100) u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3034 57),Z6946,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4453,Z7831,(R u71 Z733 71)⟩,⟨Z1378,(R Z5245 u124 124),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z5807 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z7120,(R u1 Z13 1)⟩,⟨(R Z780 u48 48),(R (R Z4529 u38 38) u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u93 Z1481 93),(R Z5280 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5856,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,(R Z7256 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z941 u20 20),(R Z4786 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1653,Z5392,Z1653,Z1653⟩,⟨Z2755,(R Z6769 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z386,Z3868,(R Z7523 u28 28),Z386⟩,⟨Z1109,Z4922,Z1109,Z1109⟩,⟨Z1909,(R (R Z5589 u100 100) u107 107),Z1909,Z1909⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6862,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4221,(R (R Z7739 u28 28) u52 52),(R u93 Z628 93)⟩,⟨(R u57 Z1250 57),Z5032,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2297 46),(R Z5699 u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3246,Z6984,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7155,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z4550 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1542 126),(R Z5305 u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,Z6714,Z2613,Z2613⟩⟩,⟨⟨(R Z296 u102 102),Z3743,(R Z7297 u28 28),(R Z296 u102 102)⟩,⟨(R u84 Z1001 84),(R (R Z4811 u76 76) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1694 65),Z5435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2821 u102 102),(R Z6791 u52 52),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u65 Z428 65),Z3955,(R Z7586 u52 52),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z4946,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5619 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2926,Z6886,Z2926,Z2926⟩⟩,⟨⟨(R u46 Z670 46),Z4292,(R (R Z7761 u28 28) u52 52),(R u46 Z670 46)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5055,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,(R (R Z5726 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7192 u28 28),(R u65 Z62 65)⟩,⟨Z871,(R Z4644 u124 124),Z871,Z871⟩,⟨(R u93 Z1581 93),(R Z5340 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2648,Z6732,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R Z7444 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1767,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1767,Z1767⟩,⟨Z2842,Z6818,Z2842,Z2842⟩⟩,⟨⟨(R u106 Z486 106),(R Z4035 u76 76),(R Z7641 u52 52),(R u106 Z486 106)⟩,⟨Z1177,(R (R Z4980 u38 38) u102 102),Z1177,Z1177⟩,⟨Z2049,Z5643,Z2049,Z2049⟩,⟨(R u121 Z2963 121),Z6905,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4359,(R Z7806 u52 52),(R Z704 u110 110)⟩,⟨Z1361,Z5214,Z1361,Z1361⟩,⟨(R u112 (R u108 Z2485 108) 112),(R (R (R Z5748 u38 38) u102 102) u124 124),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3353,(R Z7051 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,Z7219,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4745 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5362 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2696 84),Z6750,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z339 7),Z3830,Z7471,(R u7 Z339 7)⟩,⟨(R u93 Z1064 93),(R Z4880 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1819,(R Z5486 u124 124),Z1819,Z1819⟩,⟨Z2863,(R Z6841 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4105,(R Z7692 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1217,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1217,Z1217⟩,⟨(R u121 Z2128 121),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u107 107) u124 124),Z6952,(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z742 71),Z4465,(R Z7840 u52 52),(R u71 Z742 71)⟩,⟨Z1386,(R Z5250 u100 100),Z1386,Z1386⟩,⟨(R u57 Z2521 57),(R (R Z5812 u107 107) u124 124),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3401,Z7082,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R Z7130 u28 28),(R u1 Z17 1)⟩,⟨Z787,(R (R Z4534 u38 38) u102 102),Z787,Z787⟩,⟨(R u93 Z1490 93),(R Z5284 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2589,Z5861,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3668,Z7265,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R Z4794 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1657,Z5396,Z1657,Z1657⟩,⟨Z2764,Z6774,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z395 1),Z3882,(R (R Z7529 u28 28) u52 52),(R u1 Z395 1)⟩,⟨Z1121,(R Z4928 u107 107),Z1121,Z1121⟩,⟨(R Z1920 u102 102),(R Z5594 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2909,(R Z6867 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u93 Z635 93),Z4239,(R Z7745 u28 28),(R u93 Z635 93)⟩,⟨(R u121 Z1270 121),Z5043,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,(R (R Z5703 u100 100) u124 124),Z2332,Z2332⟩,⟨Z3257,(R Z6990 u52 52),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R Z7165 u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R Z4602 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1553,(R Z5310 u124 124),Z1553,Z1553⟩,⟨Z2633,Z6718,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),Z3752,Z7378,(R u7 Z305 7)⟩,⟨(R u84 Z1005 84),(R Z4832 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1701 65),Z5440,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,(R Z6796 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z440,(R Z3982 u76 76),(R Z7592 u28 28),Z440⟩,⟨(R u7 Z1148 7),Z4951,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R Z5623 u107 107) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2930,Z6890,Z2930,Z2930⟩⟩,⟨⟨Z681,Z4310,Z7769,Z681⟩,⟨Z1325,(R Z5196 u100 100),Z1325,Z1325⟩,⟨(R Z2423 u48 48),(R (R (R Z5730 u38 38) u102 102) u124 124),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3323,Z7030,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,Z7197,(R u65 Z66 65)⟩,⟨Z883,(R Z4686 u124 124),Z883,Z883⟩,⟨Z1588,Z5346,Z1588,Z1588⟩,⟨Z2655,Z6737,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R Z7448 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1021 84),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1773,(R (R Z5460 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2850,Z6824,Z2850,Z2850⟩⟩,⟨⟨Z497,(R Z4046 u76 76),(R Z7647 u28 28),Z497⟩,⟨Z1191,Z4987,Z1191,Z1191⟩,⟨(R Z2055 u48 48),(R Z5648 u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3020 57),Z6910,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4367,(R Z7817 u52 52),(R u7 Z713 7)⟩,⟨(R Z1365 u28 28),Z5219,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2490 112),(R (R (R Z5752 u38 38) u102 102) u124 124),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3372,Z7059,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z156,Z3627,Z7226,Z156⟩,⟨(R u84 Z906 84),(R (R Z4749 u76 76) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1633,(R (R Z5368 u38 38) u102 102),Z1633,Z1633⟩,⟨Z2719,(R Z6754 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z3839,(R Z7481 u52 52),(R u7 Z343 7)⟩,⟨Z1077,(R Z4893 u76 76),Z1077,Z1077⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5497 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2868,(R (R Z6846 u28 28) u52 52),Z2868,Z2868⟩⟩,⟨⟨Z551,(R Z4116 u124 124),(R Z7703 u52 52),Z551⟩,⟨Z1222,(R (R Z5008 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6958,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4472 u38 38) u100 100) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1390,(R (R Z5256 u100 100) u124 124),Z1390,Z1390⟩,⟨(R u121 Z2538 121),(R (R Z5816 u107 107) u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3418,Z7088,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,Z7138,(R u65 Z21 65)⟩,⟨(R u112 Z799 112),(R (R Z4542 u38 38) u102 102),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5289,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2599,Z5865,Z2599,Z2599⟩⟩,⟨⟨(R Z269 u38 38),Z3696,Z7271,(R Z269 u38 38)⟩,⟨(R u84 Z952 84),(R (R Z4801 u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1666 1),Z5411,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2770 u125 125),Z6782,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z3886,Z7547,(R u1 Z402 1)⟩,⟨Z1126,Z4934,Z1126,Z1126⟩,⟨Z1977,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1977,Z1977⟩,⟨Z2914,Z6875,Z2914,Z2914⟩⟩,⟨⟨Z652,(R Z4265 u100 100),(R Z7749 u28 28),Z652⟩,⟨(R u121 Z1277 121),Z5047,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5707 u100 100) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3261 u125 125),(R (R Z6999 u28 28) u52 52),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7173,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4614 u107 107) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1562,(R (R Z5316 u38 38) u102 102),Z1562,Z1562⟩,⟨(R Z2638 u52 52),Z6723,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,Z7418,(R u7 Z314 7)⟩,⟨(R u84 Z1009 84),(R (R Z4836 u76 76) u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1712,(R (R Z5445 u100 100) u107 107),Z1712,Z1712⟩,⟨Z2832,(R Z6804 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z454,(R (R Z4002 u76 76) u100 100),Z7607,Z454⟩,⟨(R u71 Z1163 71),Z4958,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5628,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z689,(R (R Z4326 u38 38) u102 102),(R Z7780 u52 52),Z689⟩,⟨(R Z1336 u122 122),Z5202,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2429 112),(R (R Z5740 u38 38) u102 102),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,Z7041,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7203,(R u65 Z70 65)⟩,⟨(R Z888 u20 20),Z4711,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5350 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2659,Z6741,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3822,Z7454,(R u71 Z331 71)⟩,⟨Z1046,(R (R (R (R Z4857 u38 38) u76 76) u102 102) u124 124),Z1046,Z1046⟩,⟨Z1788,(R Z5475 u107 107),Z1788,Z1788⟩,⟨Z2854,Z6831,Z2854,Z2854⟩⟩,⟨⟨Z509,Z4069,(R Z7665 u52 52),Z509⟩,⟨Z1202,(R (R Z4993 u100 100) u107 107),Z1202,Z1202⟩,⟨Z2083,(R Z5652 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6925,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4428 u38 38) u102 102),Z7824,(R u7 Z720 7)⟩,⟨Z1373,(R (R Z5236 u38 38) u102 102),Z1373,Z1373⟩,⟨(R u112 Z2500 112),(R Z5803 u107 107),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3378,(R Z7066 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3644,Z7243,(R Z164 u20 20)⟩,⟨Z910,(R (R (R Z4773 u38 38) u76 76) u102 102),Z910,Z910⟩,⟨Z1639,(R (R Z5372 u38 38) u102 102),Z1639,Z1639⟩,⟨(R (R Z2743 u54 54) u61 61),Z6758,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3858,Z7496,(R u71 Z363 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4897 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨Z2874,Z6851,Z2874,Z2874⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4205 u100 100),Z7713,(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1226 84),(R Z5021 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2207,(R Z5684 u100 100),Z2207,Z2207⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6969 u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z759,(R Z4501 u100 100),Z759,Z759⟩,⟨Z1421,(R (R Z5262 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u121 Z2547 121),Z5827,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3427,(R Z7097 u28 28),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7106,(R u1 Z6 1)⟩,⟨Z772,(R (R (R Z4518 u38 38) u102 102) u107 107),Z772,Z772⟩,⟨(R u93 Z1475 93),(R (R Z5267 u38 38) u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2560,Z5853,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3653,(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R (R Z4782 u76 76) u124 124),Z935,Z935⟩,⟨Z1649,(R (R Z5388 u107 107) u124 124),Z1649,Z1649⟩,⟨Z2749,Z6764,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z368 71),Z3863,Z7515,(R u71 Z368 71)⟩,⟨Z1105,(R Z4902 u76 76),Z1105,Z1105⟩,⟨(R Z1895 u38 38),Z5507,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨Z621,(R (R Z4212 u38 38) u102 102),(R Z7732 u52 52),Z621⟩,⟨(R u57 Z1239 57),(R (R Z5027 u107 107) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2214 u44 44),(R (R Z5696 u100 100) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6977,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z7149,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4547 u38 38) u102 102) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5300,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2610 u122 122),(R Z5871 u124 124),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z290,Z3735,(R Z7281 u52 52),Z290⟩,⟨(R u84 Z998 84),(R Z4808 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1680,(R Z5431 u100 100),Z1680,Z1680⟩,⟨(R u126 Z2809 126),Z6787,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3930 u38 38) u102 102),(R Z7576 u52 52),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z4940 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5605 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2923,(R Z6883 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z663,(R (R Z4272 u38 38) u102 102),(R (R Z7757 u28 28) u52 52),Z663⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5052 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z5722 u38 38) u102 102) u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7017,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z7188,(R u1 Z42 1)⟩,⟨Z859,Z4628,Z859,Z859⟩,⟨Z1578,Z5324,Z1578,Z1578⟩,⟨Z2645,(R Z6729 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z3782,Z7437,(R u71 Z319 71)⟩,⟨(R u84 Z1014 84),(R (R Z4844 u76 76) u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u106 Z1758 106),(R Z5451 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2838,Z6813,Z2838,Z2838⟩⟩,⟨⟨Z483,(R Z4026 u76 76),(R Z7632 u52 52),Z483⟩,⟨(R u71 Z1172 71),(R Z4964 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z5640,Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z701 u110 110),Z4338,Z7800,(R Z701 u110 110)⟩,⟨Z1352,(R Z5210 u100 100),Z1352,Z1352⟩,⟨Z2441,(R (R (R Z5745 u38 38) u102 102) u124 124),Z2441,Z2441⟩,⟨Z3341,Z7046,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R Z7213 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z4739 u76 76) u100 100),Z897,Z897⟩,⟨Z1604,(R Z5358 u100 100),Z1604,Z1604⟩,⟨Z2664,Z6747,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3827,(R Z7466 u52 52),(R u7 Z336 7)⟩,⟨Z1056,(R Z4877 u76 76),Z1056,Z1056⟩,⟨(R (R Z1815 u100 100) u107 107),Z5482,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2859,Z6838,Z2859,Z2859⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4080 u38 38) u102 102),(R Z7689 u28 28),(R Z540 u76 76)⟩,⟨Z1212,(R Z4999 u100 100),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5659 u38 38) u100 100) u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3055 121),Z6947,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4455,(R Z7832 u52 52),(R u71 Z736 71)⟩,⟨Z1379,Z5246,Z1379,Z1379⟩,⟨(R u57 Z2515 57),(R Z5808 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3386,Z7077,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3447,Z7121,(R u1 Z14 1)⟩,⟨(R Z782 u48 48),(R (R Z4531 u38 38) u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u93 Z1484 93),(R Z5281 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5857,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,Z7257,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R (R (R Z4788 u38 38) u76 76) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1654,Z5393,Z1654,Z1654⟩,⟨Z2757,Z6770,Z2757,Z2757⟩⟩,⟨⟨Z387,Z3875,(R Z7524 u28 28),Z387⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨Z1911,(R Z5590 u100 100),Z1911,Z1911⟩,⟨Z2905,Z6863,Z2905,Z2905⟩⟩,⟨⟨Z629,Z4223,(R Z7741 u28 28),Z629⟩,⟨(R u57 Z1251 57),Z5033,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2304 46),(R (R Z5700 u100 100) u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3254,Z6985,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7156 u52 52),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z4590 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1544 126),Z5307,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2626,Z6715,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u102 102),Z3746,Z7300,(R Z297 u102 102)⟩,⟨(R u84 Z1002 84),(R Z4812 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z6792,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z3963,(R Z7589 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z4947,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5620 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2927,Z6887,Z2927,Z2927⟩⟩,⟨⟨(R Z673 u30 30),Z4301,(R Z7762 u28 28),(R Z673 u30 30)⟩,⟨Z1316,(R Z5056 u124 124),Z1316,Z1316⟩,⟨Z2417,(R (R Z5727 u38 38) u102 102),Z2417,Z2417⟩,⟨Z3318,(R Z7025 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,Z7193,(R u65 Z63 65)⟩,⟨Z873,Z4679,Z873,Z873⟩,⟨(R u93 Z1582 93),(R (R Z5341 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2649,Z6733,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z324 71),Z3787,(R Z7445 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1018 84),(R (R Z4848 u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1768,(R (R Z5456 u38 38) u102 102),Z1768,Z1768⟩,⟨Z2843,(R Z6819 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z487 u76 76),(R Z4038 u76 76),(R Z7644 u28 28),(R Z487 u76 76)⟩,⟨Z1182,(R Z4982 u107 107),Z1182,Z1182⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5645 u124 124),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6906,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z705,(R Z4362 u124 124),Z7809,Z705⟩,⟨(R Z1362 u28 28),Z5216,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R (R Z5749 u38 38) u102 102),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3355,Z7052,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3617,Z7220,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R Z4746 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5364 u38 38) u102 102) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2699 84),Z6751,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z340 7),Z3833,(R Z7472 u52 52),(R u7 Z340 7)⟩,⟨(R u93 Z1067 93),(R Z4890 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2864,(R Z6842 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z545 u107 107),Z4107,(R (R Z7695 u28 28) u52 52),(R Z545 u107 107)⟩,⟨(R u84 Z1219 84),(R (R Z5004 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5675 u100 100) u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6953,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4466,(R Z7846 u52 52),(R u71 Z745 71)⟩,⟨Z1387,(R Z5252 u100 100),Z1387,Z1387⟩,⟨(R u57 Z2522 57),(R Z5813 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3410,Z7083,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R Z7132 u28 28),(R u1 Z18 1)⟩,⟨(R u112 Z788 112),(R (R Z4535 u38 38) u102 102),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5286,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2590,(R Z5862 u124 124),Z2590,Z2590⟩⟩,⟨⟨Z247,Z3670,Z7267,Z247⟩,⟨(R u84 Z947 84),(R Z4796 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1658,Z5405,Z1658,Z1658⟩,⟨(R Z2766 u125 125),Z6776,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z3883,(R Z7530 u28 28),(R u1 Z396 1)⟩,⟨Z1123,Z4929,Z1123,Z1123⟩,⟨(R Z1921 u102 102),(R Z5595 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2910,Z6868,Z2910,Z2910⟩⟩,⟨⟨(R u93 Z641 93),(R Z4246 u124 124),(R (R Z7746 u28 28) u52 52),(R u93 Z641 93)⟩,⟨(R u121 Z1271 121),Z5044,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R Z5704 u100 100),Z2334,Z2334⟩,⟨(R Z3258 u125 125),(R Z6994 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7166,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4609 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1558,(R Z5312 u124 124),Z1558,Z1558⟩,⟨(R Z2634 u52 52),Z6719,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3754,Z7406,(R u7 Z306 7)⟩,⟨(R u84 Z1006 84),(R Z4833 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1703 65),(R Z5441 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,Z6798,Z2829,Z2829⟩⟩,⟨⟨Z443,(R Z3986 u76 76),(R Z7594 u28 28),Z443⟩,⟨(R u7 Z1149 7),(R Z4954 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5624 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,(R Z4321 u100 100),Z7771,Z683⟩,⟨Z1326,(R (R Z5197 u38 38) u102 102),Z1326,Z1326⟩,⟨(R Z2425 u48 48),(R (R Z5731 u38 38) u102 102),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3325,(R Z7036 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,Z7199,(R u65 Z67 65)⟩,⟨Z884,Z4691,Z884,Z884⟩,⟨Z1589,Z5347,Z1589,Z1589⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R Z7450 u28 28),(R u71 Z328 71)⟩,⟨(R u84 Z1022 84),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1779,(R (R Z5461 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2851,(R Z6827 u52 52),Z2851,Z2851⟩⟩,⟨⟨Z499,Z4053,(R (R Z7650 u28 28) u52 52),Z499⟩,⟨Z1196,Z4988,Z1196,Z1196⟩,⟨(R u112 Z2064 112),Z5649,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3021 57),Z6912,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4425 u38 38) u102 102),Z7818,(R u7 Z714 7)⟩,⟨(R Z1366 u28 28),(R Z5220 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z5790 u107 107),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3373,Z7061,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,Z3632,Z7227,Z159⟩,⟨Z907,(R Z4768 u76 76),Z907,Z907⟩,⟨Z1634,(R (R Z5369 u38 38) u102 102),Z1634,Z1634⟩,⟨Z2735,Z6755,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z3840,(R Z7488 u52 52),(R u7 Z344 7)⟩,⟨Z1079,(R Z4894 u76 76),Z1079,Z1079⟩,⟨(R (R Z1842 u44 44) u52 52),Z5498,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2869,(R Z6847 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z557,Z4118,Z7705,Z557⟩,⟨Z1223,(R (R Z5009 u38 38) u102 102),Z1223,Z1223⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5681 u100 100),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z6959,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4484 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1391,(R Z5257 u100 100),Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z5823,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7140,(R u65 Z22 65)⟩,⟨(R u112 Z800 112),(R (R Z4543 u38 38) u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5290 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2602,(R Z5866 u124 124),Z2602,Z2602⟩⟩,⟨⟨(R Z270 u38 38),Z3716,Z7273,(R Z270 u38 38)⟩,⟨Z958,(R (R (R Z4802 u38 38) u76 76) u102 102),Z958,Z958⟩,⟨(R u1 Z1668 1),(R Z5413 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2771 u125 125),(R Z6783 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z410,(R Z3895 u76 76),(R Z7550 u52 52),Z410⟩,⟨Z1127,(R Z4935 u124 124),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R (R Z5600 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,(R Z6876 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z653,(R Z4266 u100 100),(R Z7751 u28 28),Z653⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5048,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7000 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4618 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1563,(R Z5318 u107 107),Z1563,Z1563⟩,⟨Z2640,Z6724,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z315 7),Z3775,(R Z7421 u52 52),(R u7 Z315 7)⟩,⟨(R u84 Z1010 84),(R Z4837 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1715,(R Z5446 u100 100),Z1715,Z1715⟩,⟨Z2833,Z6805,Z2833,Z2833⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4005 u38 38) u76 76) u102 102),Z7609,(R Z462 u42 42)⟩,⟨(R u71 Z1165 71),Z4960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5629,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z690,(R (R Z4327 u38 38) u102 102),(R Z7789 u52 52),Z690⟩,⟨(R Z1337 u122 122),Z5205,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u112 Z2430 112),(R (R (R Z5741 u38 38) u102 102) u124 124),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7042,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,Z7204,(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z4719,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u93 Z1594 93),Z5351,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2660,Z6742,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R Z7459 u52 52),(R u71 Z332 71)⟩,⟨(R Z1048 u29 29),(R (R (R Z4858 u38 38) u76 76) u102 102),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1791,(R Z5476 u107 107),Z1791,Z1791⟩,⟨Z2855,Z6832,Z2855,Z2855⟩⟩,⟨⟨Z514,Z4071,Z7668,Z514⟩,⟨(R Z1203 u20 20),(R Z4994 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z6936 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4434 u107 107),(R Z7825 u52 52),(R u7 Z722 7)⟩,⟨Z1374,Z5239,Z1374,Z1374⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z5804 u107 107),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3380,Z7071,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3645,(R Z7246 u52 52),(R Z166 u20 20)⟩,⟨Z915,(R Z4778 u76 76),Z915,Z915⟩,⟨Z1640,(R Z5382 u107 107),Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),Z6759,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R Z7502 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4898 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1883,Z5503,Z1883,Z1883⟩,⟨Z2875,(R Z6854 u52 52),Z2875,Z2875⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4206 u100 100),(R Z7716 u52 52),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1227 84),(R Z5023 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2209,(R (R Z5685 u100 100) u124 124),Z2209,Z2209⟩,⟨Z3211,Z6971,Z3211,Z3211⟩⟩,⟨⟨Z761,(R Z4503 u100 100),Z761,Z761⟩,⟨(R u84 Z1422 84),(R (R Z5263 u38 38) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z5829,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3428,Z7099,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7107,(R u1 Z7 1)⟩,⟨Z775,(R (R Z4521 u38 38) u102 102),Z775,Z775⟩,⟨(R u93 Z1476 93),(R Z5277 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2570,Z5854,Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,(R Z7254 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),(R Z4783 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1650,(R Z5389 u107 107),Z1650,Z1650⟩,⟨Z2751,Z6765,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R Z7520 u52 52),(R u71 Z369 71)⟩,⟨Z1106,(R (R Z4903 u76 76) u124 124),Z1106,Z1106⟩,⟨Z1897,(R Z5508 u124 124),Z1897,Z1897⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6860,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4218 u107 107),(R Z7734 u28 28),(R Z625 u29 29)⟩,⟨(R u57 Z1244 57),Z5030,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z5697 u100 100),Z2295,Z2295⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6980 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,Z7152,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4548 u38 38) u102 102) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1539 126),Z5302,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2611 u122 122),(R Z5872 u124 124),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z294,Z3741,(R Z7285 u52 52),Z294⟩,⟨(R u84 Z999 84),(R Z4809 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1689 65),(R (R Z5432 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6788,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3931 u38 38) u102 102),Z7581,(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R (R Z4941 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5606 u38 38) u102 102) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2924,Z6884,Z2924,Z2924⟩⟩,⟨⟨(R u46 Z665 46),(R Z4278 u107 107),(R Z7758 u28 28),(R u46 Z665 46)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5053,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,⟨(R u126 Z3305 126),(R Z7020 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7189,(R u1 Z43 1)⟩,⟨Z864,Z4639,Z864,Z864⟩,⟨(R Z1579 u29 29),(R Z5325 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2646,Z6730,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),Z3783,Z7439,(R u71 Z320 71)⟩,⟨(R u84 Z1015 84),(R (R Z4845 u76 76) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5452 u100 100) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2839,Z6815,Z2839,Z2839⟩⟩,⟨⟨(R u106 Z484 106),(R Z4030 u76 76),(R Z7633 u28 28),(R u106 Z484 106)⟩,⟨(R u71 Z1174 71),Z4965,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5641 u124 124),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6902,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z702 u110 110),Z4347,(R Z7801 u52 52),(R Z702 u110 110)⟩,⟨Z1355,(R (R Z5211 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2443,(R (R Z5746 u38 38) u102 102),Z2443,Z2443⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3614,Z7214,(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R (R (R Z4740 u38 38) u76 76) u102 102),Z899,Z899⟩,⟨Z1606,(R Z5360 u100 100),Z1606,Z1606⟩,⟨Z2665,Z6748,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3828,Z7467,(R u7 Z337 7)⟩,⟨(R u93 Z1058 93),(R Z4878 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5484,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2860,(R Z6839 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4086 u107 107),(R Z7690 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1213 84),(R (R Z5000 u100 100) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5660 u38 38) u100 100) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3057 121),Z6948,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4457,Z7834,(R u71 Z739 71)⟩,⟨Z1384,(R (R (R Z5247 u38 38) u100 100) u102 102),Z1384,Z1384⟩,⟨(R u57 Z2516 57),(R Z5810 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3388,Z7079,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R Z7126 u52 52),(R u1 Z15 1)⟩,⟨(R Z783 u48 48),(R (R Z4532 u38 38) u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u93 Z1485 93),(R Z5282 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5858 u124 124),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,Z7258,(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R Z4790 u76 76) u107 107),Z943,Z943⟩,⟨Z1655,Z5394,Z1655,Z1655⟩,⟨Z2758,Z6772,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R Z7525 u28 28),(R u1 Z389 1)⟩,⟨Z1114,(R Z4925 u100 100),Z1114,Z1114⟩,⟨Z1914,(R Z5592 u100 100),Z1914,Z1914⟩,⟨Z2907,Z6864,Z2907,Z2907⟩⟩,⟨⟨(R u93 Z631 93),Z4224,(R Z7742 u28 28),(R u93 Z631 93)⟩,⟨(R u121 Z1265 121),(R Z5034 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R Z5701 u100 100),Z2310,Z2310⟩,⟨Z3255,Z6986,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7157,(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z4598 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z1545 126),(R Z5308 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2629,Z6716,Z2629,Z2629⟩⟩,⟨⟨(R Z298 u102 102),Z3749,(R Z7351 u52 52),(R Z298 u102 102)⟩,⟨(R u84 Z1003 84),(R (R Z4826 u76 76) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,Z6794,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R Z3967 u124 124),(R Z7590 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z4949,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5621 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2928,Z6888,Z2928,Z2928⟩⟩,⟨⟨Z679,Z4303,(R (R Z7766 u28 28) u52 52),Z679⟩,⟨Z1317,Z5193,Z1317,Z1317⟩,⟨Z2418,(R (R Z5728 u38 38) u102 102),Z2418,Z2418⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7194,(R u65 Z64 65)⟩,⟨Z881,Z4681,Z881,Z881⟩,⟨(R u93 Z1583 93),(R Z5343 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3789,(R Z7446 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1770,(R (R Z5458 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2847,Z6821,Z2847,Z2847⟩⟩,⟨⟨Z493,(R Z4039 u76 76),(R Z7645 u28 28),Z493⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨(R Z2053 u38 38),Z5646,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3018,(R Z6907 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),Z4365,(R Z7810 u52 52),(R u7 Z707 7)⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R (R (R Z5750 u38 38) u102 102) u124 124),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,Z7222,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R Z4747 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5365 u38 38) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u84 Z2705 84),Z6752,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z341 7),Z3835,Z7473,(R u7 Z341 7)⟩,⟨Z1072,(R Z4891 u76 76),Z1072,Z1072⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨Z2865,(R Z6843 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z547,Z4111,(R Z7696 u28 28),Z547⟩,⟨(R u84 Z1220 84),(R (R Z5006 u38 38) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5676 u100 100) u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6954,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4469 u38 38) u100 100) u102 102),(R Z7848 u52 52),(R u71 Z746 71)⟩,⟨Z1388,(R Z5253 u100 100),Z1388,Z1388⟩,⟨(R u57 Z2524 57),(R (R Z5814 u107 107) u124 124),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3413,Z7084,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R (R Z7135 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u112 Z794 112),(R (R Z4539 u38 38) u102 102),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5287,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2596,Z5863,Z2596,Z2596⟩⟩,⟨⟨Z261,Z3689,Z7269,Z261⟩,⟨(R u84 Z948 84),(R (R Z4797 u76 76) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1659,Z5407,Z1659,Z1659⟩,⟨(R Z2767 u125 125),Z6779,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,Z7539,(R u1 Z398 1)⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨(R Z1922 u102 102),(R (R Z5596 u100 100) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2911,Z6869,Z2911,Z2911⟩⟩,⟨⟨(R u93 Z644 93),(R Z4248 u124 124),(R Z7747 u28 28),(R u93 Z644 93)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5045 u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,(R (R Z5705 u100 100) u124 124),Z2336,Z2336⟩,⟨(R Z3259 u125 125),(R Z6995 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7170 u52 52),Z35⟩,⟨(R u65 Z843 65),(R Z4610 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1559,Z5314,Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z6720,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3756,Z7415,(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),(R Z4834 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1704 65),Z5442,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z6799,Z2830,Z2830⟩⟩,⟨⟨Z446,(R Z3990 u76 76),(R (R Z7595 u28 28) u52 52),Z446⟩,⟨(R u71 Z1158 71),(R (R Z4955 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5626,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z684,(R Z4323 u100 100),(R Z7774 u52 52),Z684⟩,⟨Z1328,(R Z5199 u107 107),Z1328,Z1328⟩,⟨(R Z2426 u48 48),(R (R Z5738 u38 38) u102 102),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3326,Z7037,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R Z7200 u52 52),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z4702 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u93 Z1590 93),Z5348,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2657,Z6739,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R (R Z7451 u28 28) u52 52),(R u71 Z329 71)⟩,⟨Z1023,(R (R (R Z4855 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨Z1782,(R (R (R Z5462 u38 38) u102 102) u124 124),Z1782,Z1782⟩,⟨Z2852,(R Z6829 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z500,Z4055,(R Z7651 u28 28),Z500⟩,⟨Z1197,Z4990,Z1197,Z1197⟩,⟨(R u112 Z2076 112),(R Z5650 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3022 57),(R Z6915 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4426 u38 38) u102 102),Z7820,(R u7 Z716 7)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5792 u107 107),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3375,Z7063,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,(R Z7238 u28 28),(R Z162 u20 20)⟩,⟨Z908,(R Z4769 u76 76),Z908,Z908⟩,⟨Z1637,(R (R Z5370 u38 38) u102 102),Z1637,Z1637⟩,⟨(R (R Z2740 u54 54) u61 61),Z6756,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3841,(R Z7491 u28 28),(R u71 Z361 71)⟩,⟨Z1082,(R Z4895 u76 76),Z1082,Z1082⟩,⟨(R (R Z1843 u44 44) u52 52),Z5500,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2872,Z6848,Z2872,Z2872⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4191,Z7707,(R (R Z569 u28 28) u44 44)⟩,⟨Z1224,(R (R (R Z5010 u38 38) u102 102) u124 124),Z1224,Z1224⟩,⟨Z2202,(R Z5682 u100 100),Z2202,Z2202⟩,⟨(R u126 Z3203 126),Z6960,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z754,(R Z4492 u100 100),Z754,Z754⟩,⟨Z1392,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1392,Z1392⟩,⟨(R u121 Z2542 121),Z5824,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7142,(R u65 Z23 65)⟩,⟨(R u112 Z804 112),(R (R Z4544 u38 38) u102 102),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5291,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2605,(R Z5868 u124 124),Z2605,Z2605⟩⟩,⟨⟨(R Z271 u38 38),Z3718,Z7275,(R Z271 u38 38)⟩,⟨Z961,(R (R Z4804 u76 76) u107 107),Z961,Z961⟩,⟨(R u1 Z1672 1),(R Z5415 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2800 126),Z6784,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3915,Z7551,(R u65 Z415 65)⟩,⟨Z1128,Z4936,Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R (R Z5602 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,Z6877,Z2917,Z2917⟩⟩,⟨⟨Z654,(R (R Z4269 u38 38) u102 102),(R (R Z7752 u28 28) u52 52),Z654⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5049 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5719 u38 38) u102 102) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u126 Z3292 126),Z7002,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7181,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4619 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1571,Z5319,Z1571,Z1571⟩,⟨Z2642,Z6725,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),Z3776,Z7427,(R u7 Z316 7)⟩,⟨(R u84 Z1011 84),(R (R (R (R Z4838 u38 38) u76 76) u100 100) u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1728,(R Z5448 u100 100),Z1728,Z1728⟩,⟨Z2834,(R Z6808 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4006 u38 38) u76 76) u102 102),Z7613,(R Z465 u42 42)⟩,⟨(R u71 Z1167 71),Z4961,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5630 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z692,(R (R Z4328 u38 38) u102 102),(R Z7796 u52 52),Z692⟩,⟨(R Z1339 u122 122),(R Z5206 u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u112 Z2431 112),(R (R Z5742 u38 38) u102 102),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,(R Z7043 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R Z7205 u28 28),Z88⟩,⟨(R u84 Z892 84),Z4726,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u93 Z1595 93),(R (R (R Z5352 u38 38) u100 100) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2661,Z6743,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z3824,Z7461,(R u71 Z333 71)⟩,⟨(R Z1049 u29 29),(R (R Z4870 u76 76) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1803,(R Z5478 u107 107),Z1803,Z1803⟩,⟨Z2856,Z6834,Z2856,Z2856⟩⟩,⟨⟨Z515,(R Z4075 u100 100),(R Z7671 u52 52),Z515⟩,⟨(R Z1205 u20 20),(R Z4996 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2097 57),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4440,Z7826,(R u7 Z723 7)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨Z2507,(R (R Z5805 u107 107) u124 124),Z2507,Z2507⟩,⟨Z3382,(R Z7072 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3647,(R Z7248 u28 28),(R u84 Z179 84)⟩,⟨Z917,(R Z4779 u76 76),Z917,Z917⟩,⟨Z1643,(R Z5384 u107 107),Z1643,Z1643⟩,⟨(R Z2745 u61 61),Z6761,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z3860,Z7505,(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4899 u76 76) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,(R Z5504 u124 124),Z1885,Z1885⟩,⟨Z2876,Z6855,Z2876,Z2876⟩⟩,⟨⟨Z599,(R Z4207 u100 100),Z7717,Z599⟩,⟨Z1228,(R Z5024 u107 107),Z1228,Z1228⟩,⟨(R Z2210 u44 44),(R Z5693 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z764,(R Z4504 u100 100),Z764,Z764⟩,⟨(R u84 Z1425 84),(R (R Z5264 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),Z5832,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3433,Z7100,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40353 ok40353)
