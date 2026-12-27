import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s24028 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944576715079738) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 1053941275965259828) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 7453205258689818394636) (lf 117111747289221) (lf 117111747289221)) (lf 16175194289)) (node (node (lf 900799099506311300) (lf 4295295000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 1026922977675739194) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495237412451287052) (lf 7453250300183650320406) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3473693)) (node (node (lf 1319057) (lf 85766202376220) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 109959216676936) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 90166933258276) (lf 66526426882121) (lf 66526426882121)) (lf 3473749)) (node (node (lf 32437673631771) (lf 8053588008) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023605) (lf 7231844327605877866504) (lf 66524816023605) (lf 66524816023605)) (lf 62129454243941) (lf 9060024344))) (node (node (node (lf 1138823) (lf 131948912050187) (lf 1138823) (lf 1138823)) (node (lf 29139809902627) (lf 1026919677932896308) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768159698950) (lf 7305766414088694906892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1949886)) (node (node (lf 42334217805837) (lf 109955995058200) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1026932871938015296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 8781559988681230073878) (lf 7449862223) (lf 7449862223)) (lf 3244331)) (node (node (lf 83418980732527781374738436) (lf 900805693153017884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941055115281) (lf 116556286443604) (lf 26941055115281) (lf 26941055115281)) (node (lf 1558297154224275530) (lf 1071947978161717286) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211615)) (node (node (lf 6862900449933387776138) (lf 128650914381864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466222637226) (lf 792708304966385672) (lf 104466222637226) (lf 104466222637226)) (lf 66528037642313) (lf 9060679704))) (node (node (node (lf 1409392645) (lf 112159515148364) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 125351036977206) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 6125039689778361270292) (lf 57730333745161) (lf 57730333745161)) (lf 3227913)) (node (node (lf 647199) (lf 954873077803057176) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 131948912230464) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646737) (lf 7305793443383040573466) (lf 1646737) (lf 1646737)) (lf 3408183)) (node (node (lf 84023517438318590189256710) (lf 94561624227880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 128650914381926) (lf 3959873587) (lf 3959873587)) (node (lf 14832738461) (lf 96764003024944) (lf 14832738461) (lf 14832738461)) (lf 3309929)) (node (node (lf 86322065875085) (lf 981879282807078956) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 972852292611670024) (lf 12819325087) (lf 12819325087)) (lf 1071986469458493610) (lf 119855827861544))) (node (node (node (lf 73735) (lf 128650914381835) (lf 73735) (lf 73735)) (node (lf 95668720124038) (lf 102260353269818) (lf 95668720124038) (lf 95668720124038)) (node (lf 99740291179273090748661770) (lf 81370169147412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227925)) (node (node (lf 7600842271574581133446) (lf 125352379449368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 131949449314368) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237829) (lf 972865486348288032) (lf 121510599237829) (lf 121510599237829)) (lf 3227975)) (node (node (lf 48932092846103) (lf 125351036895272) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835947558) (lf 666607515399782408) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1603336999258325028) (lf 972888576092618808) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547)) (node (node (lf 4228128799) (lf 1053936878858616876) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 666609716973174796) (lf 55530505183301) (lf 55530505183301)) (lf 61030076833871) (lf 98965375156276)))) (node (node (node (node (lf 155659) (lf 109960223064128) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 7822320306140008218676) (lf 10805829789) (lf 10805829789)) (node (lf 8412634141899923931268) (lf 7010510422517748121612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811059)) (node (node (lf 1138699) (lf 8053391384) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 918844280247222336) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 891795194289520662) (lf 112713566560397) (lf 112713566560397)) (lf 3211553)) (node (node (lf 1812111379) (lf 837755300651417628) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 112158239801420) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 765703199876530214) (lf 48933972287513) (lf 48933972287513)) (lf 3424599)) (node (node (lf 85231410240267290920763402) (lf 109959216431144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023593) (lf 6125057697579801018376) (lf 66524816023593) (lf 66524816023593)) (lf 66528037642343) (lf 102263909990424))) (node (node (node (lf 1204363) (lf 8053587979) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1053941275965571124) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263121064070) (lf 972854492306014220) (lf 113263121064070) (lf 113263121064070)) (lf 3162371)) (node (node (lf 81000834017453136196747268) (lf 102262634922008) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 112158239719488) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 720660606532976666) (lf 13893198023) (lf 13893198023)) (lf 3440941)) (node (node (lf 99516339626117) (lf 8412670146501176623132) (lf 99516339626117) (lf 99516339626117)) (node (lf 91880723694654925561987088) (lf 125352379449430) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14765744282) (lf 7305793449980110340134) (lf 14765744282) (lf 14765744282)) (lf 3514795)) (node (node (lf 1286173) (lf 8633886968994110799916) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 891787497708126216) (lf 104466155389082) (lf 104466155389082)) (lf 108807456308923179341512744) (lf 810733704162213916))) (node (node (node (lf 4630814725) (lf 9329115222) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 8053588022) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125765) (lf 7453205263087864905748) (lf 119310502125765) (lf 119310502125765)) (lf 3195149)) (node (node (lf 1302673) (lf 1080973869248479256) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 1053962166686400576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 7305649331493499338784) (lf 6107603027) (lf 6107603027)) (lf 3391803)) (node (node (lf 86871553228934) (lf 94564845453352) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387137825643986964) (lf 5682227753418909384712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810649) (lf 972874283515314224) (lf 1810649) (lf 1810649)) (lf 3441003)) (node (node (lf 103914654638221) (lf 1080958476085624876) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592289) (lf 5682263784414951669772) (lf 4362592289) (lf 4362592289)) (lf 15906726117) (lf 8053391371))) (node (node (node (lf 1122439) (lf 131950724448368) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 1053944574500143162) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461699) (lf 81370840547348) (lf 129206509461699) (lf 129206509461699)) (lf 3277079)) (node (node (lf 3288473613) (lf 85766202261532) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 954873080219074632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120960574849172) (lf 7969876233336327274528) (lf 120960574849172) (lf 120960574849172)) (lf 3457353)) (node (node (lf 31337759285257) (lf 1026922976333217832) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 666607518621007880) (lf 35737953558581) (lf 35737953558581)) (node (lf 15839568036) (lf 6980091960) (lf 15839568036) (lf 15839568036)) (lf 3408249)) (node (node (lf 6375596059) (lf 1026919677798301748) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 7453160222693544607756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13503521126143398363182) (lf 981883684142137396)))) (node (node (node (node (lf 548883) (lf 9328836672) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 900818889574252596) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (lf 8121032761)) (node (node (lf 614411) (lf 94566053412888) (lf 614411) (lf 614411)) (node (lf 89464347826477860678565896) (lf 1026930672914726976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906480269) (lf 82470351863830) (lf 15906480269) (lf 15906480269)) (lf 3211559)) (node (node (lf 10403111059) (lf 85767678853148) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 1053954471044661324) (lf 11745452199) (lf 11745452199)) (node (lf 12691760790363645214744) (lf 792724800862027814) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3342681)) (node (node (lf 102815008792731) (lf 116556286296104) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 738665112659066888) (lf 34638576050203) (lf 34638576050203)) (lf 66527500754985) (lf 112159514787864))) (node (node (node (lf 1597587) (lf 981894679258415176) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1080962874669400116) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 7969669061156398088212) (lf 57729259987013) (lf 57729259987013)) (lf 3260675)) (node (node (lf 7526974222789667537028) (lf 5771886616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 116555078336576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695945) (lf 747682204297248794) (lf 1695945) (lf 1695945)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 85769960734748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97318457409680) (lf 1026940569861783642) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853205) (lf 909820588183715882) (lf 14832853205) (lf 14832853205)) (lf 3457381)) (node (node (lf 18143888187405) (lf 94563771793452) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 7305766411889671651336) (lf 12685058221) (lf 12685058221)) (lf 61030076604459) (lf 954848892238331932))) (node (node (node (lf 13221568645) (lf 125353654534244) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 116556286296118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 747678905762365460) (lf 14564270277) (lf 14564270277)) (lf 3162383)) (node (node (lf 1433739) (lf 1026937269984591896) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1053967664244621376) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 747685506053357600) (lf 6107586627) (lf 6107586627)) (lf 3522875)) (node (node (lf 13745439023113) (lf 98960341893160) (lf 13745439023113) (lf 13745439023113)) (node (lf 12617949332) (lf 6272523563778688778248) (lf 12617949332) (lf 12617949332)) (node (lf 6913040483) (lf 909834881834975288) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 900814491527741484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033730115) (lf 6272559594774731063308) (lf 5033730115) (lf 5033730115)) (lf 16175177933) (lf 94567328645164))) (node (node (node (lf 1122313) (lf 900805692213133336) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 900822188109135930) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 7305631311597431685142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3490073)) (node (node (lf 9731940489) (lf 7822194192156302082076) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 1080973869248593992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 972865487422292000) (lf 48934106488855) (lf 48934106488855)) (lf 3391821)) (node (node (lf 48930482233353) (lf 112155286831144) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558569) (lf 7231799291609604079624) (lf 35737953558569) (lf 35737953558569)) (node (lf 61029942616135) (lf 7969885260326791331908) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 10805829787) (lf 837768492509249588) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 6272586616372495335436) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090799) (lf 98965375615028)))) (node (node (node (node (lf 1138821) (lf 125353654517824) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 8412670159695316156468) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 891789696731381772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941693)) (node (node (lf 1663115) (lf 98961818288152) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 109959216431168) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 7969876227838769135638) (lf 6375989323) (lf 6375989323)) (lf 3326247)) (node (node (lf 46731190542357) (lf 1053928081825726492) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 116556286312532) (lf 16040452263) (lf 16040452263)) (node (lf 14564368585) (lf 909818389160460326) (lf 14564368585) (lf 14564368585)) (lf 3473755)) (node (node (lf 120409073885339) (lf 1080989262411497512) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 747672311913824264) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 62129454227497) (lf 125353654517784))) (node (node (node (lf 872488965) (lf 109960491892808) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 112155286831158) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 693635710233821204) (lf 57729259986953) (lf 57729259986953)) (lf 3547567)) (node (node (lf 253969) (lf 128649974513688) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 119852807929920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174915785) (lf 7453250302382673575962) (lf 16174915785) (lf 16174915785)) (lf 3473717)) (node (node (lf 7822230220957683957892) (lf 1053928081826037788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131953275027600) (lf 1080989262411513956) (lf 131953275027600) (lf 131953275027600)) (node (lf 1810637) (lf 891806191687614506) (lf 1810637) (lf 1810637)) (lf 3408231)) (node (node (lf 1279039888305586188) (lf 900814488306450476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 882780300735184904) (lf 1564735) (lf 1564735)) (lf 131407546245323) (lf 3624206347))) (node (node (node (lf 11074183301) (lf 131950724382822) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 8053899318) (lf 95668720124038) (lf 95668720124038)) (node (lf 972888033719779464) (lf 882786895388934164) (lf 972888033719779464) (lf 972888033719779464)) (lf 3293455)) (node (node (lf 1695879) (lf 128649974693912) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 131948912361536) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531272257522516036) (lf 792721502327144480) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3547567)) (node (node (lf 31338296188951) (lf 1080962874132037672) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 5682263782215928414216) (lf 34638441930791) (lf 34638441930791)) (node (lf 57731139264581) (lf 972886377069330488) (lf 57731139264581) (lf 57731139264581)) (lf 3359091)) (node (node (lf 8117414157133615890572) (lf 94566053756972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (lf 15906480301) (lf 94567329103916))) (node (node (node (lf 79791760605864921497911300) (lf 94560953106456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 954865383637680186) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 747680005273993238) (lf 1679437) (lf 1679437)) (lf 3326235)) (node (node (lf 10805715081) (lf 7822230220953321111580) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1026930673049174088) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 792723698129174564) (lf 1777753) (lf 1777753)) (lf 3539277)) (node (node (lf 84628054252196339615170568) (lf 125351036977192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136297) (lf 7305604282303086018568) (lf 66524279136297) (lf 66524279136297)) (node (lf 61029808136231) (lf 107759119614020) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 12819095707) (lf 98961818386484) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 6125039685380314759180) (lf 125908377215173) (lf 125908377215173)) (lf 16040943791) (lf 9329115190))))) (node (node (node (node (node (lf 155653) (lf 102263642062906) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 1080962874132135988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182341) (lf 738667308461096972) (lf 125908377182341) (lf 125908377182341)) (lf 16175177905)) (node (node (lf 900799099506311300) (lf 109955994943512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061833) (lf 102262635282490) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980293) (lf 792716001547780118) (lf 13758980293) (lf 13758980293)) (lf 3490077)) (node (node (lf 1450129) (lf 954848888547098652) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 1053952272021405768) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 1071946878650089508) (lf 48934106505241) (lf 48934106505241)) (lf 3490133)) (node (node (lf 32437539397651) (lf 1026930672914726952) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279119913) (lf 7305631303900850290696) (lf 66524279119913) (lf 66524279119913)) (lf 66527500755045) (lf 9328459800))) (node (node (node (lf 1204359) (lf 131950724382784) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 8634103146174271488052) (lf 29140078338083) (lf 29140078338083)) (node (lf 927851487757353094) (lf 7305793435686459179020) (lf 927851487757353094) (lf 927851487757353094)) (lf 991345)) (node (node (lf 80999653353768227677749252) (lf 5771804696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 112157031759936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 972859989864153110) (lf 1695947) (lf 1695947)) (lf 3309867)) (node (node (lf 99516339626131) (lf 900805695434719260) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 1053958869091172436) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224209946) (lf 7305766428382346068006) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277151)) (node (node (lf 8043492070650799079562) (lf 131949449314344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222637210) (lf 792708308187611144) (lf 104466222637210) (lf 104466222637210)) (lf 66528037642281) (lf 8053260299))) (node (node (node (lf 2483134469) (lf 116557293224020) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 6845628470) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123534404) (lf 6272613642368306118676) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 109956934729752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8053768256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974417) (lf 7453376403172240179226) (lf 1974417) (lf 1974417)) (lf 3424567)) (node (node (lf 84023517546408279848181766) (lf 94562295316520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 131949449314406) (lf 1482805) (lf 1482805)) (node (lf 12913148743045081579550) (lf 1071953475719856176) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342697)) (node (node (lf 103914386186389) (lf 1026915279751872556) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015844126878) (lf 972852293282758664) (lf 105015844126878) (lf 105015844126878)) (lf 129758144315562) (lf 9060532264))) (node (node (node (lf 188423) (lf 128652189565034) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 981886979388473402) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 81370840236052) (lf 129206375243971) (lf 129206375243971)) (lf 3162391)) (node (node (lf 1187857) (lf 8053899288) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 918844283200045128) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 87967910002720) (lf 119311307415701) (lf 119311307415701)) (lf 3260743)) (node (node (lf 18143619751945) (lf 131948911968296) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579666835947542) (lf 7010429355525432049672) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1603338648727093284) (lf 111057654333496) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539315)) (node (node (lf 6375612447) (lf 1080958476622889004) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 666609717644263436) (lf 55531042054213) (lf 55531042054213)) (lf 61030076833839) (lf 900818890580885556)))) (node (node (node (node (lf 286731) (lf 112155286831115) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 900818887292551220) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 7453232280287582666764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 679987)) (node (node (lf 106507) (lf 94562295316504) (lf 106507) (lf 106507)) (node (lf 89464347826477860678582308) (lf 954873077803057216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15906480325) (lf 909809593067438102) (lf 15906480325) (lf 15906480325)) (lf 3244321)) (node (node (lf 1812127763) (lf 900805692213428252) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 981896877006602316) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 7010528451209908797478) (lf 66526426865689) (lf 66526426865689)) (lf 3178841)) (node (node (lf 85232590831888008332066826) (lf 112158239719464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023577) (lf 6272631650169745866760) (lf 66524816023577) (lf 66524816023577)) (lf 62129454243913) (lf 9328656408))) (node (node (node (lf 1335435) (lf 9329115200) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1080962874132447284) (lf 55528894308389) (lf 55528894308389)) (node (lf 113263053914246) (lf 5903633724897170210836) (lf 113263053914246) (lf 113263053914246)) (lf 3187075)) (node (node (lf 95118293082253) (lf 109955995140120) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 116554004594752) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 7305631313796454940698) (lf 16040714443) (lf 16040714443)) (lf 3457325)) (node (node (lf 117108525670533) (lf 954848889755303964) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 8053899350) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960977551514) (lf 7453376409769309945894) (lf 120960977551514) (lf 120960977551514)) (lf 3375461)) (node (node (lf 18143888236565) (lf 8855247897879028072492) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 909801896486043656) (lf 12685107381) (lf 12685107381)) (lf 108807751456828358694338600) (lf 85766202163211))) (node (node (node (lf 9463472261) (lf 1053962168901124186) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1080973869248479286) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 7969714097152671875092) (lf 110514274869385) (lf 110514274869385)) (lf 3244301)) (node (node (lf 1433745) (lf 109959216431128) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 1080983764853276736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 6494001599448057430048) (lf 6107619411) (lf 6107619411)) (lf 3440955)) (node (node (lf 10134634630) (lf 1080958476085461032) (lf 10134634630) (lf 10134634630)) (node (lf 1387139475112755220) (lf 5903588682303826657288) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1810593) (lf 891817184522125368) (lf 1810593) (lf 1810593)) (lf 3457387)) (node (node (lf 121506840682637) (lf 94566053576748) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362477601) (lf 5903624713299868942348) (lf 4362477601) (lf 4362477601)) (lf 15906726093) (lf 9329115176))) (node (node (node (lf 1237127) (lf 810733698323546136) (lf 1237127) (lf 1237127)) (node (lf 31339370061863) (lf 1080966172667019322) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314800843) (lf 7305604289999667413014) (lf 129207314800843) (lf 129207314800843)) (lf 3293463)) (node (node (lf 2214731785) (lf 85768752398364) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 981894675970048072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990910679573102740) (lf 882793494874718240) (lf 990910679573102740) (lf 990910679573102740)) (lf 3195211)) (node (node (lf 48929945329673) (lf 102261426962472) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813353) (lf 5903633718300100444168) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369535652) (lf 130849266450488) (lf 15369535652) (lf 15369535652)) (lf 3424633)) (node (node (lf 4228112407) (lf 1080962874132054068) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 675616916899020812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13503516619794991923246) (lf 1053941278180196404)))) (node (node (node (node (lf 548899) (lf 119852807749643) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8633995059783214399540) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 792710503989641228) (lf 56629748359235) (lf 56629748359235)) (lf 66527500640313)) (node (node (lf 1155211) (lf 98959670804504) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 109958008471616) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1071939182068695062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227943)) (node (node (lf 84672462880915) (lf 981870486714056732) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 1080976068808933452) (lf 12819226795) (lf 12819226795)) (node (lf 103972048106303450790821912) (lf 855775192826708006) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3359067)) (node (node (lf 120407194837147) (lf 8053768232) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 6494001586253917896712) (lf 32439015923739) (lf 32439015923739)) (lf 57731273269289) (lf 116557561364504))) (node (node (node (lf 1597603) (lf 109960491745352) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 102258876825654) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 5903651739295679725588) (lf 40136939708425) (lf 40136939708425)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 119852807749656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 1053958868151468096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174932169) (lf 7010510430214329516058) (lf 16174932169) (lf 16174932169)) (lf 3375413)) (node (node (lf 954848892909928580) (lf 981870488727535644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 131953275027628) (lf 119854821326938) (lf 131953275027628) (lf 131953275027628)) (node (lf 14832853197) (lf 93465468141610) (lf 14832853197) (lf 14832853197)) (lf 3506533)) (node (node (lf 1279039888305635348) (lf 94566053494828) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058205) (lf 7305793433487435923464) (lf 12685058205) (lf 12685058205)) (lf 1630363545429098570) (lf 981870490002604060))) (node (node (node (lf 10000375941) (lf 125353386246244) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 8053768246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 747678908983590932) (lf 13490495625) (lf 13490495625)) (lf 3211535)) (node (node (lf 1695883) (lf 1080980466318344216) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 1080989262411497536) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586579) (lf 7305676353091263610912) (lf 6107586579) (lf 6107586579)) (lf 3244351)) (node (node (lf 31337759301653) (lf 900818886352863272) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148048020) (lf 6493884492663606050824) (lf 12148048020) (lf 12148048020)) (node (lf 7181475939) (lf 972885277557686328) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 8117414157133615939732) (lf 918828888829296684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 6493920523659648335884) (lf 5033746499) (lf 5033746499)) (lf 16175177901) (lf 981879286095626284))) (node (node (node (lf 40134926082057) (lf 981870486713761816) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 7822338323837052616762) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478226456714) (lf 7453205264187376533526) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3162395)) (node (node (lf 10805715085) (lf 8633850931400998748188) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 109959216545864) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 6494001601647080685604) (lf 52232641372183) (lf 52232641372183)) (lf 3440973)) (node (node (lf 48932092911641) (lf 116553870213160) (lf 48932092911641) (lf 48932092911641)) (node (lf 35737953558553) (lf 7969669054559328321544) (lf 35737953558553) (lf 35737953558553)) (node (lf 61029942616103) (lf 891820485338775620) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)) (node (node (lf 10805829783) (lf 900818886352961588) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 693631312187310092) (lf 125908377182403) (lf 125908377182403)) (lf 16175194319) (lf 9060220982)))) (node (node (node (node (lf 1204357) (lf 6845628427) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 954862085102796852) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 972854491232010252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1810621)) (node (node (lf 1155085) (lf 1026919677798285336) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 954875276826345536) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 882787997316579350) (lf 7449731147) (lf 7449731147)) (lf 3408169)) (node (node (lf 46732801155093) (lf 1080949679992602652) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 981901275053113428) (lf 16040583343) (lf 16040583343)) (node (lf 14564360392) (lf 972868784883171366) (lf 14564360392) (lf 14564360392)) (lf 3490139)) (node (node (lf 120407194820755) (lf 125352379449384) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559979) (lf 6494019600652427411464) (lf 105016045559979) (lf 105016045559979)) (lf 66527500738633) (lf 9060532248))) (node (node (node (lf 1409359877) (lf 981896878281670732) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 116553870213174) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 7305604288900155785236) (lf 57730333745221) (lf 57730333745221)) (lf 3383707)) (node (node (lf 385041) (lf 131948912050200) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 125351037157440) (lf 1417261) (lf 1417261)) (node (lf 1974477) (lf 891797393312776218) (lf 1974477) (lf 1974477)) (lf 3506485)) (node (node (lf 954862087519248516) (lf 85769960865820) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 131953275011216) (lf 125352379465828) (lf 131953275011216) (lf 131953275011216)) (node (lf 1810589) (lf 972870984980430890) (lf 1810589) (lf 1810589)) (lf 3457383)) (node (node (lf 88521223397525) (lf 918828887084367916) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 7969885227341442498568) (lf 35738356244535) (lf 35738356244535)) (lf 131407411765419) (lf 4295294983))) (node (node (node (lf 13221666949) (lf 8053899275) (lf 13221666949) (lf 13221666949)) (node (lf 95668720124038) (lf 128650914381878) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 891794094777892884) (lf 1663051) (lf 1663051)) (lf 3326223)) (node (node (lf 1433759) (lf 131948912230424) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 8053899328) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522515988) (lf 855771894291824672) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195205)) (node (node (lf 48930482233367) (lf 98964099989544) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638441930775) (lf 5903624711100845686792) (lf 34638441930775) (lf 34638441930775)) (node (lf 57731139018789) (lf 108857959956536) (lf 57731139018789) (lf 57731139018789)) (lf 3391859)) (node (node (lf 1302559) (lf 981879284820557868) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (lf 8855504637150434525356) (lf 98965106638900))) (node (node (node (lf 79791760605869319544422404) (lf 98959536488472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 102262635151418) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 7010510428015306260502) (lf 42336231399437) (lf 42336231399437)) (lf 3375389)) (node (node (lf 11879456905) (lf 8412526031313100505116) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8855464086054305038408) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 792723701350400036) (lf 48934106603593) (lf 48934106603593)) (lf 3375445)) (node (node (lf 84628054252200188107210760) (lf 6845628456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136281) (lf 6125039683181291503624) (lf 66524279136281) (lf 66524279136281)) (node (lf 13208364209916567371846) (lf 972886377472131142) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3383707)) (node (node (lf 12819095703) (lf 981883680853590068) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 6272613637970259607564) (lf 117111478853765) (lf 117111478853765)) (lf 1080995317913600174) (lf 102263910039610))))) (node (node (node (node (node (lf 286725) (lf 102262634921995) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 98964100087860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167502018) (lf 6494001588452941152268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507124990128)) (node (node (lf 109960357789828) (lf 5771690008) (lf 109960357789828) (lf 109960357789828)) (node (lf 57728186064937) (lf 1053944575440011322) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906480331) (lf 855766396733685782) (lf 15906480331) (lf 15906480331)) (lf 3522845)) (node (node (lf 1204243) (lf 1053928081825644572) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1080973869785677896) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 891802893152731172) (lf 66526426882073) (lf 66526426882073)) (lf 3539285)) (node (node (lf 50031738724379) (lf 109958008471592) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119897) (lf 7969714090555602108424) (lf 66524279119897) (lf 66524279119897)) (lf 57731273498697) (lf 94567328481304))) (node (node (node (lf 1335431) (lf 8053587975) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 8855464075059188760628) (lf 29140078370853) (lf 29140078370853)) (node (lf 927851487757353094) (lf 891789699013197836) (lf 927851487757353094) (lf 927851487757353094)) (lf 991297)) (node (node (lf 81000833945388945089052676) (lf 8053506072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 1053954470104891456) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695943) (lf 6125039693076896153626) (lf 1695943) (lf 1695943)) (lf 3375405)) (node (node (lf 117108525670547) (lf 8633995046589074866204) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 1080980466855444564) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 7453340380972290916390) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 810742495222071340) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 855758700152291336) (lf 855787295844155546) (lf 855787295844155546)) (lf 62129453998121) (lf 9329115160))) (node (node (node (lf 4630618117) (lf 9060679766) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 128649974513718) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532535098123517960) (lf 720657307998093332) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3293449)) (node (node (lf 1187979) (lf 981894675969933336) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 1026940568519524416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080977173958426768) (lf 891797395594592282) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3522871)) (node (node (lf 84023517546408279781031942) (lf 918828887084204072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112869924) (lf 1080992561483350122) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1576312102422429726) (lf 7453376415266868084784) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3359083)) (node (node (lf 103914386186381) (lf 94564845617196) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356228145) (lf 74773770780680) (lf 35738356228145) (lf 35738356228145)) (lf 130857655943338) (lf 9328967720))) (node (node (node (lf 319495) (lf 131950456012912) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 1026922976333267002) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 7969876226739257507860) (lf 129207314784459) (lf 129207314784459)) (lf 3211543)) (node (node (lf 1140957193) (lf 128650914381848) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 954873077937373256) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960776315076) (lf 7305766425083811184672) (lf 120960776315076) (lf 120960776315076)) (lf 3293511)) (node (node (lf 31338296188949) (lf 8053506088) (lf 31338296188949) (lf 31338296188949)) (node (lf 11437233557518980268054) (lf 7969660047360073564168) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 130307497435301) (lf 118753564753976) (lf 130307497435301) (lf 130307497435301)) (lf 3252619)) (node (node (lf 2080595991) (lf 98960341909556) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (lf 13503521126143666995246) (lf 918833289358835764)))) (node (node (node (node (lf 548875) (lf 112159514787904) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 8412616116499787612212) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172895966150788) (lf 747674510937079820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 203416228479026)) (node (node (lf 221195) (lf 900814488306286616) (lf 221195) (lf 221195)) (node (lf 89464347826474012186542088) (lf 109956934729792) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13758931085) (lf 972859988790149142) (lf 13758931085) (lf 13758931085)) (lf 3277089)) (node (node (lf 10134659219) (lf 918820090991345692) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 1026932873280389196) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 792724797640802342) (lf 66526426767385) (lf 66526426767385)) (lf 3227993)) (node (node (lf 85232590957989897410068490) (lf 1026937269984591912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279021593) (lf 6493992579054663139336) (lf 66524279021593) (lf 66524279021593)) (lf 62129454243881) (lf 109960223064088))) (node (node (node (lf 1597579) (lf 918844284475113544) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 98964100399156) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 675621311724306452) (lf 1646665) (lf 1646665)) (lf 3195139)) (node (node (lf 112711552966797) (lf 112155286831128) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 981901273039798336) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 7453205266386399789082) (lf 16040714439) (lf 16040714439)) (lf 3178801)) (node (node (lf 117110136348821) (lf 8634031075386093895708) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491159056) (lf 128650914381910) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 120960977551514) (lf 891803992664358950) (lf 120960977551514) (lf 120960977551514)) (lf 3391845)) (node (node (lf 18143888236557) (lf 810742498980167724) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 972852292208754696) (lf 12685107373) (lf 12685107373)) (lf 108807751488355205487591464) (lf 85771235622940))) (node (node (node (lf 10000343173) (lf 119854821228555) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 109959216431158) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 720657310548230164) (lf 14564270279) (lf 14564270279)) (lf 3260685)) (node (node (lf 1695889) (lf 112158239719448) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 119854821228608) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 747685502832132128) (lf 5839151171) (lf 5839151171)) (lf 3473723)) (node (node (lf 10604437638) (lf 94566053412904) (lf 10604437638) (lf 10604437638)) (node (lf 103915996881045) (lf 6051162634893771505672) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777825) (lf 972881979022753848) (lf 1777825) (lf 1777825)) (lf 3162479)) (node (node (lf 103914386137229) (lf 900814489246040108) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 6051198665889813790732) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 837764098019508268))) (node (node (node (lf 1368199) (lf 85765531074584) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 102262634971194) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 720658407509721110) (lf 129207314768067) (lf 129207314768067)) (lf 3326231)) (node (node (lf 3288473609) (lf 85769960357916) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 1026930672914841672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 7453376406470775062560) (lf 52232775721031) (lf 52232775721031)) (lf 3342667)) (node (node (lf 48932092846101) (lf 102262634922024) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 675614714654539784) (lf 31339772813337) (lf 31339772813337)) (node (lf 129757741613220) (lf 130849266532408) (lf 129757741613220) (lf 129757741613220)) (lf 3449251)) (node (node (lf 6375596055) (lf 98964100005940) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 5903651734897633214476) (lf 117111478853827) (lf 117111478853827)) (lf 16175194347) (lf 98965107179572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 918833288083767348) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 7305703363693911605260) (lf 56630687899719) (lf 56630687899719)) (lf 1693419987324829752)) (node (node (lf 1269899) (lf 98960341893144) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 1053952271081603136) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 855766399552307222) (lf 1695823) (lf 1695823)) (lf 3260711)) (node (node (lf 1220629) (lf 1026906483658850332) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 1026937269984608340) (lf 16040452267) (lf 16040452267)) (node (lf 12691900403601495359512) (lf 882796790993584166) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3391835)) (node (node (lf 102814874558611) (lf 119854821228584) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 747672308692598792) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66528037642341) (lf 9060401176))) (node (node (node (lf 7158066364012550996100) (lf 1080973870792310856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 102262634922038) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 6125012668180596998164) (lf 57730333745223) (lf 57730333745223)) (lf 3326211)) (node (node (lf 7527046286980976582794) (lf 125351036977176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 1080980466318344256) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1974479) (lf 7305658335394219212826) (lf 1974479) (lf 1974479)) (lf 3391797)) (node (node (lf 954862087519248530) (lf 8634103132980131954716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026328720) (lf 1053962167626055770) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832853149) (lf 1071950177184972842) (lf 14832853149) (lf 14832853149)) (lf 3539301)) (node (node (lf 1279039888305635340) (lf 837764092986343468) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 7969876220142187741192) (lf 12684992669) (lf 12684992669)) (lf 1630363545429098538) (lf 85769960259595))) (node (node (node (lf 11074117765) (lf 125352379449355) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 119854821228598) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502109321) (lf 792714905257377812) (lf 119310502109321) (lf 119310502109321)) (lf 3244303)) (node (node (lf 1302663) (lf 116556286296088) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 125352379449408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7453250305681208459296) (lf 1744981) (lf 1744981)) (lf 3309887)) (node (node (lf 48929945346069) (lf 98961818288168) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366241058964) (lf 630578721601978376) (lf 103366241058964) (lf 103366241058964)) (node (lf 7181492323) (lf 107759119401016) (lf 7181492323) (lf 7181492323)) (lf 3342703)) (node (node (lf 8117414157133615939724) (lf 918828890037256236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277955) (lf 666609714423037964) (lf 13356277955) (lf 13356277955)) (lf 15906676941) (lf 1053936880133685292))) (node (node (node (lf 79790579942186610048679940) (lf 1026906483658555416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 918836586618650682) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 7969714098252183502870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195163)) (node (node (lf 11879456909) (lf 774704905868115996) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8855419050058031251528) (lf 3288719403) (lf 3288719403)) (node (lf 12617969311018801217558) (lf 747687701855387684) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3457357)) (node (node (lf 48932092846089) (lf 5771886632) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524816023607) (lf 675614717875765256) (lf 66524816023607) (lf 66524816023607)) (node (lf 57731273252903) (lf 8781541999571487998020) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 12819112095) (lf 918833285130879028) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 7305604284502109274124) (lf 117111747322053) (lf 117111747322053)) (lf 16175194287) (lf 4295409675)))) (node (node (node (node (lf 1335429) (lf 9328967744) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 98964100268084) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 76972793724940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15839494332)) (node (node (lf 42333143965709) (lf 98964099989528) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831861283) (lf 112155958018112) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 891795195900248086) (lf 6375989319) (lf 6375989319)) (lf 3457321)) (node (node (lf 46732801187861) (lf 85769960554524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8855464092651374805076) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 91265773797414) (lf 1794139) (lf 1794139)) (lf 3539291)) (node (node (lf 120409073901723) (lf 131948912361512) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 7305676339897124077576) (lf 105016045559963) (lf 105016045559963)) (lf 66527500738601) (lf 9328967704))) (node (node (node (lf 2483101701) (lf 1053954472319729740) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 5771886646) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 7453178241490100633620) (lf 48933166948361) (lf 48933166948361)) (lf 3178761)) (node (node (lf 647185) (lf 8053587992) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 6845808704) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679505) (lf 972862187813404698) (lf 1679505) (lf 1679505)) (lf 3522869)) (node (node (lf 47832447000599) (lf 1053928082765594652) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 1053967665184194660) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 909823886718599216) (lf 14832804045) (lf 14832804045)) (lf 3539303)) (node (node (lf 88521223397517) (lf 954857684640202796) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 891787499318853640) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 130857723322570) (lf 9060220968))) (node (node (node (lf 13221798021) (lf 9329115238) (lf 13221798021) (lf 13221798021)) (node (lf 11208507526) (lf 131949449314358) (lf 11208507526) (lf 11208507526)) (node (lf 58829979623499) (lf 909808493555810324) (lf 58829979623499) (lf 58829979623499)) (lf 3178773)) (node (node (lf 1695903) (lf 8053768216) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 1080992560946430016) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 882793492458700832) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162439)) (node (node (lf 31337759301641) (lf 102258474139688) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772698647) (lf 6124985639985762959368) (lf 31339772698647) (lf 31339772698647)) (node (lf 1603338648727339076) (lf 108858631045176) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424627)) (node (node (lf 2214846491) (lf 1026915281094344748) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 7453151215494289850380) (lf 46734143692867) (lf 46734143692867)) (lf 1957999) (lf 98965106720820))) (node (node (node (lf 79791760605869320014209030) (lf 3624206360) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 981886981401952314) (lf 31338833158153) (lf 31338833158153)) (node (lf 182524098199620) (lf 7969741119849947774998) (lf 182524098199620) (lf 182524098199620)) (lf 3391773)) (node (node (lf 1187977) (lf 8633886960198017777692) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 1026930674257133640) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 882795691481956388) (lf 66526426882133) (lf 66526426882133)) (lf 3391829)) (node (node (lf 84628054252200188107194376) (lf 128649974513704) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953542185) (lf 6493974564656153624584) (lf 35737953542185) (lf 35737953542185)) (node (lf 13208364209916567371814) (lf 972886378143219782) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 112159246352395)) (node (node (lf 855771900802187414) (lf 1026919677798383668) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907571875973) (lf 720652909951582220) (lf 125907571875973) (lf 125907571875973)) (lf 1974385) (lf 918836587893719098))))) (node (node (node (node (node (lf 548869) (lf 102263910498362) (lf 548869) (lf 548869)) (node (lf 10625612834976808763408) (lf 7527172400960118521908) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 747674507715854348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091)) (node (node (lf 109960827576454) (lf 131948911853592) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727649128457) (lf 1080966173204283450) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 882787994900561942) (lf 13758980237) (lf 13758980237)) (lf 3178785)) (node (node (lf 1543675923) (lf 85769960472604) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 954875279242330188) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 972867686445547556) (lf 66526426865737) (lf 66526426865737)) (lf 3359063)) (node (node (lf 50031738707987) (lf 1080973869248479272) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953443865) (lf 720650714149552136) (lf 35737953443865) (lf 35737953443865)) (lf 57731273498665) (lf 98965375057944))) (node (node (node (lf 1597575) (lf 9060679744) (lf 1597575) (lf 1597575)) (node (lf 24741763391493) (lf 1026919679140855860) (lf 24741763391493) (lf 24741763391493)) (node (lf 109964519030918) (lf 909804097522712588) (lf 109964519030918) (lf 109964519030918)) (lf 925761)) (node (node (lf 81000834017446539126980612) (lf 102258876825624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1080976068271767616) (lf 129204361732267) (lf 129204361732267)) (node (lf 1958095) (lf 6272613645666841002010) (lf 1958095) (lf 1958095)) (lf 3391789)) (node (node (lf 117110136283283) (lf 918820093944234012) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 119854821228630) (lf 62126769446953) (lf 62126769446953)) (node (lf 14765744330) (lf 855775195645329446) (lf 14765744330) (lf 14765744330)) (lf 3342687)) (node (node (lf 8043618171440365453450) (lf 810742496698466348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643761306) (lf 882780298319167496) (lf 103366643761306) (lf 103366643761306)) (lf 66527500509225) (lf 85771235426332))) (node (node (node (lf 4630683653) (lf 8053768203) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 131948912050230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 7305631310497920057364) (lf 13490512069) (lf 13490512069)) (lf 3326217)) (node (node (lf 1187975) (lf 1053952271081603096) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 119853613269056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 972862188887408666) (lf 5839167571) (lf 5839167571)) (lf 3359035)) (node (node (lf 86871553228934) (lf 94563771711528) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387139475112869908) (lf 5460866824533992112136) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1576312102153994270) (lf 891809490222497840) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3391851)) (node (node (lf 88521223348365) (lf 1053936877918748716) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 5534689831825006821388) (lf 35738356162593) (lf 35738356162593)) (lf 16175177963) (lf 9060679720))) (node (node (node (lf 581639) (lf 131949449314315) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 102261427011642) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 891794096388620308) (lf 120410416439491) (lf 120410416439491)) (lf 3227927)) (node (node (lf 2214731789) (lf 131949449314328) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8412670170690432434248) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960776315028) (lf 7305793446681575456800) (lf 120960776315028) (lf 120960776315028)) (lf 3342663)) (node (node (lf 48930482233365) (lf 102258876825640) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579666835849238) (lf 666607517949919240) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 15839568068) (lf 118754235842616) (lf 15839568068) (lf 15839568068)) (lf 3375481)) (node (node (lf 4228112411) (lf 98961818304564) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 675616913677795340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 110620845065368920025317422) (lf 954862086377865268)))) (node (node (node (node (lf 286739) (lf 116553870213131) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 900818888366293044) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 765688906225369100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8121032793)) (node (node (lf 352267) (lf 94563771711512) (lf 352267) (lf 352267)) (node (lf 89464347826477860678582280) (lf 981894675969933376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832738445) (lf 82469680775190) (lf 14832738445) (lf 14832738445)) (lf 3162407)) (node (node (lf 10403094675) (lf 954848888547180572) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 112158239932492) (lf 16040468655) (lf 16040468655)) (node (lf 12691900403601495457864) (lf 7453277330577507614758) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3277145)) (node (node (lf 87421711769747) (lf 1080980466318344232) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 738665109437841416) (lf 1531963) (lf 1531963)) (lf 66527500755017) (lf 109960491499544))) (node (node (node (lf 1335443) (lf 109960491614280) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1053941276905127988) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 7010438369321756573716) (lf 48933166964805) (lf 48933166964805)) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 116553870213144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 1026937269984591936) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695949) (lf 7305649328194964455450) (lf 1695949) (lf 1695949)) (lf 3244337)) (node (node (lf 117110136283269) (lf 954848890963263516) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 131949449314390) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810651) (lf 972868785957175334) (lf 1810651) (lf 1810651)) (lf 3424613)) (node (node (lf 15944730714125) (lf 94562295398444) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 74773770469384) (lf 12685107357) (lf 12685107357)) (lf 1925227) (lf 900805696709787676))) (node (node (node (lf 11074084997) (lf 119856096542810) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 112158239719478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 6494001592850987663380) (lf 13490512009) (lf 13490512009)) (lf 3293453)) (node (node (lf 1302667) (lf 116554004594712) (lf 1302667) (lf 1302667)) (node (lf 103915728511147) (lf 125351171489856) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839151123) (lf 7305658338692754096160) (lf 5839151123) (lf 5839151123)) (lf 3506491)) (node (node (lf 18143619768341) (lf 98959670804520) (lf 18143619768341) (lf 18143619768341)) (node (lf 12617949348) (lf 6124949611188743929864) (lf 12617949348) (lf 12617949348)) (node (lf 14765719712) (lf 104460584468536) (lf 14765719712) (lf 14765719712)) (lf 3244399)) (node (node (lf 6936696433977169445004) (lf 8855337969871575646252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294659) (lf 6124985642184786214924) (lf 4765294659) (lf 4765294659)) (lf 16175177957) (lf 94562295316491))) (node (node (node (lf 1630343) (lf 85766202163224) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 7822320309438543102010) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 7231844335302459260950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3408153)) (node (node (lf 3288604689) (lf 774704902110019612) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 1053952271081717832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 891800694129475616) (lf 52232775720983) (lf 52232775720983)) (lf 3375437)) (node (node (lf 31338296188937) (lf 109955995140136) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279136309) (lf 7010438362724686807048) (lf 66524279136309) (lf 66524279136309)) (node (lf 129757741613220) (lf 972881980096708670) (lf 129757741613220) (lf 129757741613220)) (lf 3473785)) (node (node (lf 6375858207) (lf 837768491032854580) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 6125012663782550487052) (lf 125907571876035) (lf 125907571876035)) (lf 132507192090831) (lf 98964099989515)))) (node (node (node (node (lf 1106053) (lf 125351036977163) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 954862082821095476) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 792710507210866700) (lf 56630687948871) (lf 56630687948871)) (lf 1941725)) (node (node (lf 1400971) (lf 900818886352863256) (lf 1400971) (lf 1400971)) (node (lf 58826892337187) (lf 1080973869248479296) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 7305793441184017317910) (lf 5302214727) (lf 5302214727)) (lf 3309863)) (node (node (lf 29139004497941) (lf 85768752594972) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 1080980466318360660) (lf 12819226791) (lf 12819226791)) (node (lf 12691900403601361141784) (lf 891803990382542886) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3440987)) (node (node (lf 120407060603027) (lf 125351171489832) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 7010510420318724866056) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 62129454227529) (lf 119856096296984))) (node (node (node (lf 1089541) (lf 109960223457352) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 109955995140150) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 6272586620770541846548) (lf 48933166964745) (lf 48933166964745)) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 6845628440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 116556286296128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679561) (lf 7305676349792728727578) (lf 1679561) (lf 1679561)) (lf 3424565)) (node (node (lf 954862087049461892) (lf 1026906485001322524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961229026328720) (lf 1080983765390327898) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810645) (lf 7969876238833885413418) (lf 1810645) (lf 1810645)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 837764096744439852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 851282596235411612) (lf 882780300064096264) (lf 851282596235411612) (lf 851282596235411612)) (lf 1630361895557480490) (lf 85771236081692))) (node (node (node (lf 13221601413) (lf 125353654681700) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 125352379449398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 855765297222058004) (lf 14564270217) (lf 14564270217)) (lf 3260687)) (node (node (lf 1433735) (lf 6845808664) (lf 1433735) (lf 1433735)) (node (lf 130303739125925) (lf 128649974825024) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 7305703374689027883040) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 18143619768329) (lf 981883680853491752) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366241058964) (lf 5534689829625983565832) (lf 103366241058964) (lf 103366241058964)) (node (lf 1876069) (lf 909835981346619448) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 954857687056285740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 94566053412875))) (node (node (node (lf 79791760533807327459983364) (lf 85769960259608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 954865381355978810) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 720658410730946582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244315)) (node (node (lf 1187981) (lf 810733699129049116) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 981894677983346760) (lf 3288719399) (lf 3288719399)) (node (lf 12617996333166656798742) (lf 747687705076613156) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3490125)) (node (node (lf 84628054252200188107210772) (lf 119852807749672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 5903651732698609958920) (lf 31339772715033) (lf 31339772715033)) (node (lf 61029808365607) (lf 972885278631592004) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 10671579287) (lf 954862082686713908) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 7453178237092054122508) (lf 125907840344261) (lf 125907840344261)) (lf 16040943823) (lf 9060679734)))) (node (node (node (node (lf 1597573) (lf 128652189450304) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 981883682867068980) (lf 24741763391523) (lf 24741763391523)) (node (lf 98531217821735768226848774) (lf 1071933684510556172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958079)) (node (node (lf 42333143932933) (lf 4295409688) (lf 42333143932933) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 981896874993221696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 891795196571336726) (lf 7449731143) (lf 7449731143)) (lf 3162411)) (node (node (lf 83417800140907063963435012) (lf 7822320292945868685340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 1026937271326900308) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 91266444886054) (lf 52232909840411) (lf 52232909840411)) (lf 3162463)) (node (node (lf 120409073868947) (lf 8053899304) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7453250292487068925960) (lf 105015911211163) (lf 105015911211163)) (lf 57731139051561) (lf 128652189450264))) (node (node (node (lf 4630585349) (lf 112159246712908) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 119852807749686) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 7969687075554907602964) (lf 57729259970569) (lf 57729259970569)) (lf 3211529)) (node (node (lf 385031) (lf 918844280247222296) (lf 385031) (lf 385031)) (node (lf 26941055131661) (lf 128649974693952) (lf 26941055131661) (lf 26941055131661)) (node (lf 1974473) (lf 84669375119386) (lf 1974473) (lf 1974473)) (lf 3359031)) (node (node (lf 84022336846697872777953286) (lf 1080949680529866780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 1080989262948466788) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 972874282441310256) (lf 14832803997) (lf 14832803997)) (lf 3228009)) (node (node (lf 103914654638235) (lf 94563771875372) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 891787499989942280) (lf 12819325103) (lf 12819325103)) (lf 130857723322538) (lf 4295294987))) (node (node (node (lf 1105927) (lf 128651921129578) (lf 1105927) (lf 1105927)) (node (lf 11678310534) (lf 900822184887844922) (lf 11678310534) (lf 11678310534)) (node (lf 99739700883462732043010058) (lf 972858889278521364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195157)) (node (node (lf 1695919) (lf 119854821228568) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 128650914381888) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522401300) (lf 909815090625576992) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211591)) (node (node (lf 48929945346057) (lf 4295409704) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 6493920521460625080328) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727339044) (lf 1071965570347876408) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473779)) (node (node (lf 2214846487) (lf 94566053888044) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 7969660049559096819724) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929895) (lf 98960341893131))) (node (node (node (lf 79174032212100) (lf 102258474024984) (lf 79174032212100) (lf 79174032212100)) (node (lf 57728185999397) (lf 1026922976467779642) (lf 57728185999397) (lf 57728185999397)) (node (lf 182524098199564) (lf 747680008495218710) (lf 182524098199564) (lf 182524098199564)) (lf 3440925)) (node (node (lf 11879587985) (lf 810733702887145500) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1080973869248725064) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 891802890870915108) (lf 48934106603545) (lf 48934106603545)) (lf 3424597)) (node (node (lf 1269787) (lf 131948912050216) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 720650710928326664) (lf 35737953542169) (lf 35737953542169)) (node (lf 13208337187768711561254) (lf 108858631241798) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 85771235328024)) (node (node (lf 1318945) (lf 98962892128308) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 7305631306099873546252) (lf 125908377247941) (lf 125908377247941)) (lf 62129856913457) (lf 981886982677020730))))))
set_option maxRecDepth 524288 in
private def p24028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d523a1c6d70e851c9e36b87268e231b5c38847258e4a1d4a3a0c7250e811c8e3a887228e1f1d44387468d8ea21a32316c7770c591b6e3bb86da8c1b1d8c306475f8ec218323acc75f0c1918d63ac860c802b18d400a46318c620052316c62d002918a631480149bc701946f14dfd8216018c6fe418983ba06226e3c0971b8d372604b8dc89b73025c6dc446f813211ba05bc093016d02ce04980b288e302642384475813211d212ec06d04b9096e036825a84bf01b412f42b9812e0ae2158c09705610ace04b82b2856b025c15a42b7812e0ada0a6c06b0299021e03480868163024c05840af812602ba05ac0930169052e035814a829301ac0a4408380d2020a0d1c0950345068604a81a0834f02540d3442780de109a214c06f0851108e1ec84229b3f013c6cf4da380a2368a130c06d04c139de172861c9ceb0c6c71446418c821d9434582049ce705c41024e7183e637c60358df08313023408481ab031139be2e5861c9cdb1ae4355c7570d55385e0768e169cd712446cd41d18baa18720a3c06b03e6051a0e7c1d10c36073a624cc49035a06ac5ee4c49980206bc6244e3b85f203bc1e383288d8b01ac0f986c483cf079c032835f1c7510ae037842a8da7199c36943a5875a0e92734c5ed0c41399e08084c48dab1c9436a46ed8dae1bb2339c7750ce5362e04b8d8a8caf01a402780828187195c0614e65809e369a6dbc04f1b6d398e08184a501c101fe012801d00fd1b160a3801b0d8939861e382029cbf1b7431e4e5d8cea1b7a72dc57b1cb31d6c39c46e18dc2030a6f1c2fd1bc5395e0818e548dd71ddc3754e55812e0c240704473813211ca328c061018619443ba863d00f200141244e0b8186382c0a04477813211da729c06d06160382007c35f001d394606683389c9f00e4053462f81da12742ba862e8cb7196c061462f850e10e4030862e9c6f055c71b4e4d8ca2030a124c24904a11d6e3bc875b0c19392e0308267007a01d2709c15701d609b417b800e9bdf1d4434682048d2f018401f843f00ed19ae1e3832c801f018433587250d2e093c00780051bdd19ae03086450cd6384a370c6e104a9392615d83309c8f199c33b4df9802a030c6fc862c8dcf1b5c3734e459baa38aa721c05505aa390610c823e8ca7194c0614e3f8c4a299271ece230c9538ee085813e853f0e4414f425980da096271cc08f053d1b263bc86c89c6f018407581df040604fc333868a8d4701a402686c48c9f1a8c392864e9c6b2464312893c9c0b024c07a82dd1c0938ce35c869d8eae1a72718c0c901aa384212cc30b04b11c563bc87148ed71db43b546598cb2030a37ec7790df938be19f83469c5b0cfc1cb4e2b867e0d12714c4a701c118ce07886329bbb03240678ddc9c4f061470ec33f1c391a7e3ba869e8d271d943494e258d16388e3b286409c2f01941368e169c43055c1014e1f80c6030c70581449c3b0d146e983968d8f1dec3634e17807601d2324c7770c9137866f0832a9c13157c6f3c60d1bce1caa702c055015d1b8670486928d1f019470b46338126012c057462b8d1e1a5c31586330c7a1b9470246558caa030a317c0c30ca21954315862f0c7a1b84702ce0500f1386e3b286e09c331a5c39286e49c2f08541284e1587a613cc2104e1380ea000c09f4e11809a01fa707c0991c1b128c0704e079c0e030a333c7650ccd382e3338e098eca1952703c6571b5e04fa358c6330d613816003841a8cc71dd43314e0380c600f407581571c0301d46efc0c31bbe18f26ffc447081137ae6f5868e9bfb079409f4dfb8eea1a3a6f9cdf30cc519d63bb86748dbb1dd436e4df98eee194a0d2c095034937de06483309beb030c3288df38c561a1c1024df1821a051a334c6690ea21a526f7c13f00ea37b63318deb8eea18f26f4c6890cbf1ddc32f4de78ef61d626f2c6330d2d1d1e3bc874684931a5c06186330cb10906120801d0491378e10a824e9bc3030c3568ddf8eea19426eec053015d376e036831704b3085c12c408580d202126ecc01f006608fa6cbc0511b2d1b1607c807e87eb0fd429e84e48c7318e43624dd39ba61b1a6ebc185036537563b486b58ef21ad235fc77b0d7d374e3bd86b29ba3132426d475d827a0d8a389c75d0c1919fe33f86ff8eda1bfa338c7130ef619ea31bc6370ce11c6e0398ba88c7718ec38985208d9f1c6c39486ce9b9f1bec6e6c77b0e251c1e3bd87069b9719fc35bc76d0d6d372618982b09b8f0c441594dc589f6370e26384d89b83006c01884069b7f08641d34dbd87460e9c6ddc09704320c4c1594db984320b4c1584db780d203ec03f4d9d87b236726dac32b0d1e1dd43564db3875a0e9a212c06f0849020603480f9010136c63718daf8ea219a26d6c3ab069d36ae06980d90069108e03784a9084536a6034810108ae02026d3c0f91b4b01a403f4da381f201a422a80808e3f1dd438f4da1821a04ca6cfc06901f6020a6cec099095211ba6cdc54b0c39365604c83d71b293666252806f088e0f542124d9380d2364a6cbc06901fa114c0404d958906128c2374d93894a113c2114d91847a08d401a4d8f8a820ed430e4d8d8a8218726c5c315056936263b4872d8ef21cb26c3c5d91b0b14e430e4d8388ba1492258c4b1098203826c0c34107760e52130c21b062209824b1c3750712258a221c4150885) (q (ReplayFast.packedGroup 6 0x3e3e1e98df89f1b00ac12d4f8b8bba188274dc5c71d351d7e3af8f898e0613627c3c7030ebd3e162e7861c9f07092c6584c39988a30e40d68bd49f0314642724f7f8abe3df639886b89ef70cf408b83469d3f0cf41a3449b893617a439286589887031474f4c378aa6157a3f3c097186e1f9c0d681af18851f9e61b8093012e2f440d58bfa8f63026404a85310a591e4e3d887e70f0e04743c947e78232045c3f347b18efe1ea408d87b09ef3026404a852f0a553dde26384ff09b53dd62a9829908ba16da7b9c4db1ee30d1c7b7c6bd0e09393e04980290032025472781ce9edb132c6c14ea5819e3a927b5c03900e91b3614c83990b6a1d2c3664f698e6215727b3c2291e4930de0498097012a2fc465381b1186d3b5624b8ed49d37026404b8e9a9ecb1b243604e3d85be0cd265ec6250f591d4601c80771c7a1d4260dcc5f197a06bc60d4f639e360ed4058462980ca08443144f61850e2e8c68f4f5f860607bc32a4f5d81ea0b440594f5b83f20e7c0d04f5981fe3d5e0fa80e09eab12b42144f5386120b347a8c21905613ce60fa8f3897473d445d182711a213d46142826b05062e627a7c59b0b2a2bfa57dc5890b1e160c57d4f4d8aa615827a5cf3701c202541d34f498c462b727a3c62716893d163138b369e87188c56546ff8dfe1d227a0cbdf02be2f1a79fc5150e22191a79ec51f08bd3cee02c81369e730c341e14e7b808e39ea79bc0970626038279ac5cb0b7d3cce26b85109e63041c0858bc89c17018c7054f2f857e085471c4f2d893e15c420d4f2b83ee04440a44f2983f20e7c18983c29e4f0e7c6e4433b81ea02ca199c33b01960cca792c5510abd38262a88e089e4714dc30e4f218a6e139209dc10f034104d609d801b02693c7e18a8db89e3b171c30e440f8bae1872202c405003e103a78dc0f701653c661eb84069e2f1af41a24f158a62139a789c6fd0e5a157430384d89e230fe42754f0f87fe15b26e9cdd31c5d3c361558db29e171bfc3654f098a6611942934f078a6a3c160cc85289e0704ac2744f01875a187277fc4bb08e13bf63108efb8bea17cc7744ef98bea0382105c20b0412038242dc12d06a9206e42d862510353bde19282c69deb04740db467b8d8e19ea779c2ab0b7d3bc619f83989ddf0c54776c21905653bae048808f1dcd1dae3b587489dd3130c0704ee78aa616da772c4c90a493b8e03286e51c36379432a800b04a13b86048849b0e513b7e04980f301c13b7600d823e9db70f5422484249cb339642be4ed980ae02c276bc6490dbd3b561e984391da7106c72f80789da3018c27987571b620512767c1b101450ef617c83c707793b3601f80ed050e10fc03c46d585f20f1c32c86d507793b2e074847b008a029a764c53b03b13b1e01f84330836397c03b4ec5809602c2761c30f0c02129c2fd4ec18bb2124a75fc1f702913af60f5835f027d3aee08781f10376068275cc24107660d441204eb78b92170a151c2fd042a0e441af82a29d6b115c0434eb38c020ce2758c53f0c393abe170861c9d5b12dc0414eab87660d3a6f5cdeb04a1079e1af81e70cd2093a754c2e11b353a9e1af81071bc619a409f4e4f826e14fc0ea476d85c6393a290c7130e2e1482151c76d05453866186833084a738641294ea580520522751ce3d01493a862e585c29d3f00646d24e9d8b8e3a6e2f685c09d330c3c1984e97889e020a74ac0db0419190632080769d27180c30e4e91879e1062747c64100e939d60fd806b1ce93a3610280a50c921a2270cce19083d3a2e330864a9d1306b41024e878e46151a195c03901ca0caa742c33f07293a0e2638e789d0300cc2044db585ee15cc2ff8db504a11a4612886910d321b6c373874307d6107427e85aa9cff13cc0a24e7d8da2183273dc4d70241391e0a08e47031539e631a86b28edb1db43504e778aea0f3c20d4e63894a10aa727c4910165393618d82ed895a0382174c2ed0c320ba270ac44f0cad384e02a80f305ca07240574e11871e0f0a6f7c0a31bde1932701c6390c191dee07b848d01651de61ea840a8c9f1734177432b8146193c15043298656189c19441cb8392072c30e42e785ce39da3bbc6bf0d651dd60268da48edb1a4c6f1476582ae37f212ac2550ec7386420d424980ca0922370c0650dc118be17b862e8c57019c315476183be380a14fc08f053d19ae17c866a8eaf126470a475580de398a3a9c1df1c251d460458e4e80f3018403c407580c201d203dc06100f501de030807680fb018403e424f80ca093a053c08b014d02a604580a88543023c150418b811a062a0c6c08d03191076033841c8837019c20d40a38116028a230c09108c1106603384188843019c210441f80ce107a129c06504a5095e032825684a30194128425580ca09520a2c0630289050603181408287018c0a1413f80c604fa22fc09108bd029604580a48547023c151474d80d63842389c76d0e251c263b687088d871db4361472f8eda1cba378c7790de11a9e3bc86a68cfb1de433e473f8eca1cfa386c7650e1919863b286608e531dd472646298eea18a236cc7750e991b4636c86d08d7b1b6435e46858db21a12381c7290e051bde39486f68d071ca4341474b8eae1d2a39dc7570e751bd63ab86f48dd31d5c37447318eae1cc231ac77b0c691d163bd87448e6f1dec39b46d78dae) (ReplayFast.packedGroup 6 0x3b40638017015e0aec19442e5887e1234673405f80de01ac6388107022a3fbc0368ccf1c2e18f431f865f0c9203b401d842d00be048408f84d506860b9467383df07ba02945dd8bff19a6390c664862901221df42438cec85cb01bc0138017080e11e424680a517fd0366037806b01b2077c0f18c9c81b3036444d84e102c603ac01d868b1c463fc403a420781ae031c19840d9913613840b180eb01ae0354063806f0046081410381a9036203645fa81a105ca0eb41ce8c21078e0cc460a42e581aa06a4011806f09c2226c06c8bf5034614bc0d8842d0c3a35ec611843f184903660d480c7002e02c429c848d090e0b9421680d885cb031c0d48017015e06ac0b180eb00760354037806d00d6017c01182d905ca0eb40d08cc3195e32dc6608cb518d60f447258107177618fa19bc4bb066d2ea60d88ba89777023c10a862c9753039c0524677808206bc09046618cc219da5b3c1b11d19226e034806f17511e0602080e7195513863c084e100de01a46be8ba881b3187406c80c70922356c262478180de01b464d8ceb087e34b4675803f087e326c6b28b6701aa01bc03587810a9215346a380eb03c6316c644861d1ae62ef41a68dad07623f2444d8bbb1a0a32ec0d68c189ae701ac0378c8901d6005c01281a9076a0ecc682823f1f91351e0378cee8ea70d7c3a94d0582ae3a3a3c0cceb087e326c6b2806f00d6327c2a68cef02ae035c063806f0f0209b41338d471a0a180c71e40a78586029a675c06f09c2326c6b2806d1a5201ac64b854d19ce055c67582750f0133ae2708c9b00de35ca64dc4390866138464d8d650866138421c854d1d0e055c6754e8789c210cc21c8b67193613cc3ca4c9b80d6326a6bcce870dc531a606b80c71d5e0cc25dfc1bf04191f0614c8d8089c310b45b3806f004e005c2708d7b18d2101c2418bbf18b61f04745861c8f8301a40378ba91fe2355c65d852b0a3e1f02382c7050d7a0d2a5dfc42d18d201a46b28d79177e2d826bccff5085a3ff4634c0691aca01bc2718ff716c12efe013801718d2101a270c42d004e005c6b284e1177d35c6076826d05ee1ca4705863d000601d25d9c43508762eca6b2c06f19ba01bc0348ba9175a10d45d74c6798ce35c42208d7298cf10f46334bb7886610e421b8d7696cf2d9c5db8d79086e35927f6c215049135fe7be85629af32d9c6bc8bb68d1f0bf43474d7b81b2031c2458fed098935e60378d7b088235fa5dfc539080d2ede5b38bb697732efc2178bb89ab7031c00b8f631e362f162e9861c9777031c00b8ff2976b2ed45dd4bc184c63f0a5dec023002e04c25dbc06900de2ef45e0843517892d9e5b3842d00de01a401380171ab62ef45e28431176d31a62718d78976f31a45db4d799ff6138c6bc4d5b9ab610cc21f806f1afd356e6ad8b669af3009c00b840b0baa101a634c4e318d1356e0378d5b085a10e47ff84e31af13ffe6bc8ffd804e005c6344d7d975e10c45d34bb5976a10c45e14c698816101c2ea8ffa98cf10fc6be4b6796ce01bc6334b6796ce10e46344b6780d22d9a7fdc023002e04dc5be81329ff30c0c0074ff798b63fd621c8c6299bb337422084371ab933766ac84391acd321e643815719b93fce0e680ae9fe301bc0368d1704ea3572745c0d50046005c0e1889b075604e2655c1b11d152fd65fa8cab035e2ffa5fac1b103562fd27f7c06f00d631c40a88c469fdb009c00b85d10b9e10225bbc0d9004e3fa222fc3d308bd2d661158e2a96932d245a5cb5b168e06b45ac4b4996922d2c0d78b76969306c40d58b489fd708bc2b14e8b814a3a2c0904fe98ba2171c2384fe7849631e2769c013000a3b4a7f2c3e91fc71b6c31f4fe18aa215727e9c06b00d23f4a763c3cf1d8d3f7e73c83449fbb1cd47924fdb867a08ac7044fd796d605845bf4fd39f9e3f4c7eb8b611fb305645ab4fd780d601a40b28fd5829e2db27e9c06b1f9e01a45b58b5b02a62dfa7e8c023002e04cc1d981369f9f3f3c0b7815702c630b27e7cfcf188a05746154fcf82a205a4636414584ae19a40a24d8d875618725bec3b31b192dee5bd826f16f9332e13a82871995315629a861c96bf046c71786bb0e063dda3cdcc5516be09d4627478d8f361e3420a87949f9b09b41338cf89f9708e41a74fc980de01a45d4826719fd3f1e6d28fc5803a096a1dec1e107793f0e17b82488c5718ac1284fc1879e10bc20c4fbf84223ef618282509433012c50c4fbb9b56109266cc4ad0849334666c826d19a121ae43b886f070221aa7dcc4891f6f0f5c2374fb585f603a432a4fb3875e36320c6c51f03193ec60f2810b02893ebe17e8256943303c404148fb870e0dfc4ad48d1880601642b6489b838604ea38cc74b0e31156635986bd0c6a1dcc2ac861490eb226c4688875023624a2468c117023a234244dc89b11f6046450c46718ce206d27cfc0a11f3d3eb602680849f570f8c7d4c5530ab93e9e1f0859b0ab93c7e75b8f1f0b793e962c285510aba11f437bc6f70e653c662b4856700ba3c627d1c5df0aaa16ca7d0c3b50bb202b417743fd87de0ff401a4f9f837219fc26e4f9d84520c7c1654f9b827a324272cc5df0aaa39627cccb951a2a10cc68b4f9786f2092c68f4f9590ba16343e54f178aa6157c39acf170e693e4e04980970bae08e41784deb9bd601e27c8c6cb072d))) (q (ReplayFast.packedGroup 6 0x24d619e836906891bd637a847e924b0cf41b4822f0689241680283dd0e6a23ce4fb862514350f761ee8d048e6b401478389b12032407449288f31272241449a891907ca08bc2a8833d06d21cd42b0501d88b63c1c80e90210aa6249c1f2847d120e24c419e84c70eb140867838936a03b189448a88ef121b24348108900a0333c1c509c8f70c4a23fa4d8d005142626c422d8f7f167a2c441f289e1014240727bfcf7f0c4a2a944e3852f202f0f9405090189eff189456849b1a00a284c08e845b1efe405c4d88aa907ca11f435c870109ba182c2638349045e26fa4d8c45b204e0f9423e86b90e02137430584c7068e0d241b4822f136111f637a847ca04f154c4ea822f204b293c19e8369068a1acc31a84c71611405e22d900514263dfc58689dd1447028408e901714ae3a7c2978a229eff0474312852f1452154c77a83e5203202844e289af0b063cbc7be8fa89deb2a8c51c89bb0b063cbc1178f7e9453047452089c315423cbc0508a238d761a0c77a4a1388b640944d4ca131352288c51483e50142154424086f30e5e15742c18a2ea04b026422d86f7144e154c50a83e5135a028424086ef0e8a16cc2ee86210c0a0efc1e084a302061fb407046f78c4a27d44fe89a513fe02841f2858309021bdc7d4502380aa02da810c22f067a0dbc39a8c70a03f0cf41b78344a03b14bc80c501b898e136a80cc4810df21a1477acef502fe14a280bca5706d22b521eec033003e0f7280ac4ab01c13b1676282b287bb0f5c1ee501380aa02c2768c3811da14046297861c9ecf3d9c48b500f81ee02c2806c70309bd402e1b58980a01315cc1b0500787721882802c52f1e01400e0cf8528a0030f946e14fff87b212a42384f038b4e163c4cb4d47813200d40988d46880314f42008f029ffb043c0984ffb9d76153a7fbc8370fee0da402f4ebd904e1fcc75e88088d9f1b3c1cc4ff5945e18945004ff38062007c09b4ff18e963b9a7f7c01f04893f361c0836f14813f2e08a83469f93189456e4fbd8e061cca7d2c4ab062a3e927dac3d70acd3ebe18a86209f4b0ae401984769f2f07dc08881a29f271da435a86fd068e182c26d46ff8dfe136a7c0c10306713d9e12583649b9f13247728dcf09b13d8e1be838113413b161848ec49ec310542bd4f5f8aaa18d27adc7130e9216da7acc3e31b893a560658e949e9f0da474f4f2f86de3a7a78fc7130e913c160f880e08da31b441cc4ed38d923602768c36f14893b3e1b78385070621f2762c3150c093af61b7805e9d5f16047ee4def80e23d82668c0e71bdd036607780d88efb039c3be4ccb99963342753c08b1f693a3e2c88f969d1b0f847d24e8b80ca3d7a739c0eb1ce53a1e0f68ed09b6b07ac75341e78606079a5ddc26f1b6919de2e68bba814f042433b40438086029a633c2711f992ede5db8c669c97186478f418d83d2063247dc38b11f539262c18f4e9c870c347ac4e3d80823b3a14fc2ff053d19ae077866a8eaf019c3ab4e3b8a6e3e02295c5350a5538e62988f04975301045d44e178b023c926e3c31904b536e607b8f628edb03dc3b64d7d8b9216f21cdc313073535ee1d88f929ae7174c2e385d11ae6033405a80b319de007c23a4d738ba6171c2e8847308e233bc00f80b69acb128c2394d5b88e2351e1eb84e88a5706642954d05894611c2677c6171e0933b6046808f1de133ae06580cd056600cc23842c9845e0b22672c21704b5337608d8f7699af0eac1d04cd38b0e3d9a667c30b04bd1a6e396869a999300bc00d82449987085c12e4cc18b9215a265dc3ab074510761e7841c996f03dc05a4cb5857a38ea657c4ab062a16ec2fd462b9da618aa655c2151f5d327602c813898e30f947a64b578a6e139a0b6c16d16ad165e2cb8c70930b32742c485a3130932764c4858d1601326e64d89f3070a22aa64dc3810716225a638c5a50b42266a635c5810b2e16545804afb95fa2bec57c4c6988ae2862618c0f11d8930960268da0984708641214c218a5e14a260cc3d5084d2ffe10d8dc6978b0ec47e54bc18b96118c2de4bbd8a760ed45e24bbb85560baa5b2cb6502ba30c25b3c5791f7903660d880d8913706f4058478d899213623bec04116cd1a861088bc08c5308742b144e18a9218721cdc39b1b710f7611f856c80bf138403483dd0c52017c0a881551759017e314805f00d601a45b68437191918a61ee84e1022a15347e943dd885a1e3402f432983da0b96279814080bf017c44d806f19b90b8e2418d95040f3c54203405f8a9a017a06cc2c30145017e44d84e100de036402f8cd7040e0b941718329018e005c058853b18d10ca617282e3091e31a2172c06f018e005c05982e519dd081e037803b17fe03941ee83290c96028c15d8206865301bc5ff80e500da333c08a8fef00760ca21eec06f17fe03940358c7100da333c08a8fef0076035c06a80c7004606a45fa81a1071e18a467281eb0606003c1338cc906620aec16683dd19a518a601180d503420e3c06b80c700de3d6c6698e4907bb01b40378ccf042a0bf40728e390d420ca6711807504ea33ba02fc4e100de01ac06c8c71020e01b4667811511363fbc06a80231c2e0bdc31e869f0cc63af4672805f03520ca45ff8bf51eb60684669838f1e5d0ca6270889b01b201bc02f81a9022a3fbc0368ccf1c2e191435882f704da) (q (ReplayFast.packedGroup 6 0x2a6c51d90550e2a1da430a859d12e51c5622e83af0e2a1d1c7738293074e2aac0bf8f6c9e933c1c7a4836720a218945018ab515962b744e4822f0992154c7ef8a46a0a3188c1b34f4986ce3c1c31290511e9141be312862313914146311862520c20ebc5658a47099241ac83790510c2941be1bd88baa0d716744bf4ab98992131c55c50618c4641663128ab4a0af0f9482c504d968a189c56f4f618bbe3d82821c5db0c393fde7fb87eca0832814774c627146132862a78709896e146a37fc553045e0cf482143678a760ebc30e86ff0bb61bfc820905f06ce1c244f08b1116820f9426c87010e62334c4d04709875e373c41f906d075e3eac83084b51dd10d9e82f900920da052458c89d716462adc5838a5116421174826836702fe360c38b872f19a626421b3cb2114a22c8c78383af074633ac1d383b90c3e00cc14984751dce23543a4813d0d861c2427a8ca10af20d9a820cf07166a2c6c5938b0b1666131c814858713291bfe7838479209e415c82f86ff20822b7c2a9906aa0830d0c3139040a0d7272c5248ae115b608bc19e8e179bce385a37fcf0708f2415c82f904f20c641ac31386ff15bd41ae835906d875e0f040c883a2a0d7413c43283af1f56419e1d79066a0d30efc82e46ff875e3eac4138a0515c22b6c2ef86ff0322419e830905ca0af2b343139056a0b30f8c5715041968a278c82c8a5d0aa64102832d0411249418e55b8627164941861df8faf07413fde7fb8826a0bf13242658b189013017c404505d897a12bc07047198e32360a82dc05d081200cc1214d4d959a0df44ca48fb9a9a224c47d8a04a0b328c44928a5c8dff36f41d383550526045437f500da01a1caa82bcb37209e2c2a82ac37506f622ba829c33d06de18d43af85590ece0d142ad86149fbf0cf41b78fdea0a31da481dc72d0dfa30dc81d84daa09f17447d9504d86ea0dcc46a4f6f9ede1372815d02b1e99412e19e836d0e694126381878c9cf328e454e89f509960cf473c902e8c7718ec395429180e60a427c3cf8709b91c8e06187230a85411e37e8f76a0130ebc0179008a08b08bc19e84cb1cf224d2821c6350e5630da820c33d1cf140fe08d834692ab132c4a7c33d0e2521ee43d894f027a255281ec22f063e0b1281dc115043a0d5237fc6ff0aa616d281ccf4f0eb540de1178f16a06b1ad433750338aaa177c818c24b0af90bb603782ec9e4b1614792502f915a26ec51c836d1e5f08bc47840158e4e00526e7c45d07ca1e346e7870102fe1d2c79783a6a05b27041148976a0573734395502987ca284a7b9c33d09923dca813c4c70ebd20d602f8834a04b197c36f500d9b9a4032810c129047a0d5247cc33d044a23e20ebd01900ae075a39ac11b0e6940762e7856ea033074c0eb80f3016540362648d82920740341ba8902a01b253c1c489e4a017326c50888cb06fe2a62449cd4d112622541ba889c8fc7017c3f14fcba01a402a7d5c095005633aa6a6cecf1f963eaa69fcc8d1a362eb469f8ce10ea6353280bcf2b074528be5178a1508ba287a806c0d70565402e1d78035201306546755005812a024c0eb4fcb87020da41bf88a49f57402c5244f89864e29227bfc309056537a60908de904093df61ff8f7187ae11c27a7c60b1f9613a2789c22506893bd62ea8fb29c6b0f5c23a4d8980a602ba6b9c5d31e0111ce2518fb508e1009e01384729a8f00c400f813099df0e244aa4ceb874e0e8c18982b2982b0cf41b6834487bb362430a402787ba38e429890030976128c2388033004e007c6a34b778a62017402c84e894531894559469b8d360a2a509ca131f51288e1f18fab14273e2439949b1899226a62638b2687bb0f74239492d845e08ac4a1490d87ca373a47ec11b09b523e61b5834491e70f947894473894612ec23946f9803e3692301c0a103710f7622d83dd0ba6173c2e8860319de1be447c86f7125d1be647986f714a22c1c4eb8b1f13622ada37bc625137a2abc5588a3b045e160c19e836f1fb91bce5ed84f317c1180e1ee85d10b9e174c30b845b19de180c3798e351efe2c4459e901713c11bce4d488fc8c070f742e88cef0b9e180c37986f70df224dc4938907123a08bc6388f7d12691be6312890d12291bde2e986f719de23d237bc5d30c4a33bc47746f399de284a301c3dd0c2e24e45bb83b90ba23ffc2e78d730ba6116c30186f30dee1be42a9822f202e409455446f994462c3237bc11d0c4a28a42a990171de91bce08e86f313ba27544d989df1396154c1f2833d1e9e0da435c86b30e621d2c35f8fa9201216ca379c6251259180e2e885cf0ba6185c7b886f7142a289c5028a2d01420f942a984810a521bcc37786f902fe1cbc3a28685036a3ea42d983cb0ae2180c60a4b778ba22ddc2e98619013218841d084ab0bea33ac0704f718dee26b2797c2931dcd3a0e806873292730674294492d823a272c4e289af137e3cbc2aa833d1d050f7625d83dc92570cf473c8f4e92531554482c33d0c69240e1bd889491e30cf41a247359ee233721eed0051e0e0f7439a890511e224b44958903121e24a447c822f0aaa24d435c87310abe160c4974905a00a0f7439a8939120926c611780a1126a1bd435c493988b624e455789bd153628ec11780a1067a1bd435c834506d625ca49cc45b0c4a2c7c58389d7045e028437a86b914a2) (ReplayFast.packedGroup 6 0x372e2f685be8afb08ac75741b39b9606ca126c24d0af941f62dd8470a0f7345c83cc4f31a3941de1a083bb06c141d62eb856c9de7173477940d980820362834c14f20d12b260568ac8a0430ecc8104fa58b763e92787c5d51e1d19de1d68676808703a40214e3d81ce38f20cbc535032d41ce1d58350a0e314c4272449b8122126a703c0631c0d1b560f086d48ec715e43b18b66a0d3077c6e7506780b63704099467f840219fa82ac04d0105414e28c854ea0a30474717504987621872822c05b080d410e6eb8dcb1c5d40ee5228a5a9df317cc77c467f8992046426d867f1bad29163128a44a06f2d9462f8bad02a23232817c05700b6073a815c0930132124a5dacbb717691e963d2882b06fe1fc2078c0f10165405e1f9856680bf189402f482f8a0a143441750098cea18fa7fbc50b0a0e230a7f5c4c909b93f567ea895f1fbf0dec4404fd5871a0de444f4d4d9a9a287a7d3c9fb070625da0ecc3b303b207540918fa6858b0a641624fcb8b222a4a4a9c95309fa141c5464b7f9f9e2dfc7ea8b609f931af43b986149f570fcc2744fa7812a00d2749c0991d253db606280d10661065e0cb85289e930c2415a4efd86120ac276ec051010937de06d8df69d9f086415b4b6596ca05a40a98b729d8300bc76e4ebd80ba159a749c3d7006939e6251846e9b9f041c0a04d61876635820c7c18f03a607cc089487f872221fa6d5c535157e14a423881971b5526a682f89a9163535fe0c985289ae30ebc4e64d619b22048c1a84c67807601da457c8af171e319c67a4c9b993627e41c18974851708941454d3f844a38aa5c9c5c30be20ac23bdc0570ef522be4578b9299df01946b84c9b870233ba457c27904c62e52447c8af111d2e8e5d78ba19a8209b468f41258a7e00d409284e6972734346338ba095eb2bd458ccb1906e20dcc4444b19914a0e1c4b24af5949226041bb88bc90fb0e2c1ba838910f92bc65d18289050a09cc5c94aef8b9a187254dca9b1a1a09d45d04ac98a823b0255fc5350a4d2a6e13782871729292e46988fa94573c1c77a8a138b9a0aac2df85c309563ed42374a018b9a0ed44e6c53b0c39240e265852491b31a7c34348d39d9e240a447c88f156d22be45784fd115e142c45848c78a0a234a457caab0a0a22ba451ca2b1402142427f8af291332c9447384ff165d223e56184ff11790ab625d8025111e0ab2449c5070a1a233a447ca4b096e224c44c89cd0a1a223a44cc5010a0a2232449c8c711262bbc28688d8912723242cd850d1132224c50988a29193189454648c78a0214144648c9b118e228444b85951425292e1d78837096e188c3128a97158213ec55a49539516140455542ad804a13e415684b712a50ab677e82ac94572c6446a850315d1254e83189531403232c27d88dc938322f431388e692a7418c27f8b2f10f7189c56147db9afe0d1237fca8d146e04f44554367827a322a012c87b0fb60d9c37f904f1c7240240128a0120da05247678c8d0c4a28a401389c112a63582514ca45117204f455f49538aa6117473c487b86ce14643ed86ff209e0094767887b0c4a18543b4872d0d6a40bc4a98a95138e0f847f549538aa63e9c4a949c1945227024a9c9b9142628da43dc3670a3200942cd87e38b3a18944b747db86ce1bfc0128a01201241b40a487db1206359c4818c8d0b3a21ea3edc51912061f6c30a87690e5a18947fa8a9b13e61f762a98fa68fb7166c2ce89528dff1f6c37f802506ce14ec1d7861d0bb61f7425b8ebd07021f8a4e7c5830b2a28aa3edc53b075e410c37f802514020d9c25b87db0fbb0ebc7d5906d20d20ab237fc53b075e410c0128835004a0d9c28c8e390fba273c311862515822b2c52389c909961bfa4e7c5530b3616544e78af115ea2a5c8228a4a939f166c2ca89ce906b188c7e447e38c4620d23eec3670a32280401287db075e3eac564471585261c523edc7db0fc60dd43ee4bffa056360a38ac45b0b6d10064ef822f14590fc6117822b1299009650083671b9e0fc429d83af004a0e8c1d0901717fe139c27281bb11f63a4c6cb8d3e804b14ec27380250376153a012c3c1077e0ebc67580251dcd0fc66e7853b06ce0ebc30e85db1e920ab629d83af1f5641b41d08715055a139420083f11f951c5638a905c9e9314ec1b383af0c3a176c6e78efd87820efc29d83af1f5641740128ceb0a9e06ec5ab4dcf86ce373c50085191fee0ebc7d5906d1dfa41b41d783671b9e14645008ff7077e3b9e25a84c31e953b462a985b29b9f0d9c28c8a01075e3eac29d861d0bb63fdc564d06d20cd2a7e2c28b4294030d9c1d78837825a0d4202fc05f106d22b63b486148e2b00941594559827a32321b3cf4906ce3c1c38a88ad153e18945008ac9138e29141178ed1067a13241a286bb0ab2412254fc7150c4a3c1c6e789a5138226bc2648a9e9b9f3c1c1d78a290992373c54d8a9f209e28e254fc55320a52a6e82789f4945327ec51f8a9b06de284e19e9036915b0d9c51483671e923c1c38a85530c4a27dc55689bd045e2aac2658fdf14751c56312904f1e0e1c544568ac9154a29141f2878d0e061dc450986150b3a25f2509c37b117122b61d7904f1e0e284c2648dcf14722a7c81d87690c2a0dec4564a9fa09e16744b84a13a09e2a7c1f28a9b1572284a54dc59d12ed1c568278aad1566)))) (q (q (ReplayFast.packedGroup 6 0x1e4422e879f21e61e721c8c0990126025462488fb195a06c45fb418781a218440448093012a20ac0c381cf10b21ebc2d387a6830f034441587f90b9e1f2c87987b10686184404480cf018a02640148019012e025409883911ae2212c31287d10f1620543fd881f08ba0a644348cd51972020c0a48811030e2e7c640813d1c6d1e763cc85830f391e4e25f851a81a3022440e8591068618440498095003200a409b81cf0f26034c068802d00561e9c12d8c350aea10ac17748fb8132024c04a8c49187920760448625103921a61fc8e3a90631ec428c88308f9714f41ff902a8c23022430887ca90b314dc28c8f108c23022430888188f0f21643c3885907161f8242cc381070a1e2a42bc6250fc1212e312880c906714645ab46118b9e43cc25d8f790112033c0628099012e083429d8d710c3a0ed43128611102a1fec406881f0fa2117414c8d309057022440cc6250fff20642c1881c8ff302243e5c6250c46208a3e2c7b10042024c0168029003200ac09981370a6a0762198c275050e313a160c5d91b1d0226044802d003200ac0148fbb097e20ca0c1ccdb02ae3212044c7cb0306218c160827500c2034c06880cf0042031404c80930112025c04a882b1f1a1fe419888071d4a0f0c1dd8d0b196630246928c7b1a460a7414d80e50072079408584971f1d0cc616087cb05120cc404b80951b650cc601080cf01a603140688f8d0f960cc45d047779a7e39b41624183a1e6215c2c3885c830306040c18df8874b1ffc14c884a87230ed47274361835e2fe2160c2c11eda1f142eb8d7b0126025c3fc885d0f961fc447d882b04960e4419e83a5075a0ee41788361043a1dda419cf9510d10e4606880cf078600ac12d87f910561fc4403885d06d20eec6a542c198860b02177cbf518750b063e2839110b20bbc3ab82c085df024c04b85d705dd0b0600c802b047e1f64049809710660b045a682bd16a50b0615f82c117190e46621882b0ff2034404b802b012a217412d83910752201a1c8c391077615d45cb4391812e02545ce839116f10bbe1d682ee90b3034406783c290a32f342ad8bd8874b025c04a83a48eaf025c04a83ab074d06363ab8e5d031920ce5a88b8b05862e6a1c8c39117611f163e288570b0e1f2a3e2c8510f8a167c2cc8833097e216287cc5d50acd43de265845d129e1d242d950f580620aac7798eb71b6612ac0cf846ea1e7025c04c8eb68cef0aac1d6867705e203d405850f19b5a41cc02c90d6a1df188c56050ed87ca3ea2168c2d10c6543ae3138a04a1d3188c5014a258c4622ea510c6251129273e4e78a210b12289239ec625157518e631c873ca1cf1b743854e5f9cbe421a872c55121c7379c2ae50e19cbe01ea76cc0f7091a3b6286fc55112094376497811b11fd436e3138ad4a1b30a641cc50d785560abc1214e339a3e32441af8d4e851738cc1454eb1876a3ac286ac22b06d60cf478b4e81803a3a02869c053016d4346125834106c13d862c58f60a19f271456b829914cd030e03080ed05ea030a866c3af0741432e298861c9bd3041c0ef8de8a19314bc29d81a29fcb14fc27240f1809603c2654c0551e3518ee264855307ca157422e863a97e73f945f981af1951431e0878528a0ef14fc2744fe583622fca5f7c1b103562fba6a5cd4b0aea344a12ac57506060952688c03f07a211ec7f280e500f133ee18a82b899e7092c83b4277894a10a2135c27719e609ac6a082631a3d33ce679827b04d23432679ccf904de33d213bc277050a09fc1398cf284ef09ac13282771a2122be57888ae84d733ec67b826b1a01431629e84eaa1870f842ae460b8c1613d2860c1010a9d30ee61d8bda986b30d45e74c47884e310600f8082987f2f7c61f81ad189530ee62381ad187530d661a81ad18811d8e5ec8bcf17b6127c10883cf085e1d8a5f9cbfd03562fca85ec997217a266c4d18581133d42fe4cd895b045e25324ccc2250452289a4cbd0bf218226642c48996a183160c2ca899ca17f16442ce85a3167142f685e8b3f0b1a2cea85ec5870b322d0a7c6cf8d01c130361368c0ca16300f485850bb850e01f285cc03d00ed2dce85c8b7302b605645d64b73a1722db40b98b72a17305c40b781571919028e01c80a2a16f042c0a04dd58216062a1c1c5010b4e0e0c30a8dd51e2542d628f8544a16714dc2a750b184f201d2857c03900ed42b606480dd098942ae2518f70a153174c2e889d101422b8a7ecc1a1003642a21cbc341072d05960b281ff1f9e3f645bf50a980621022853c2f506593ad607e8eb4a14b05340a580c90036020a3a1c4a907b210aa2d4c5731f7e1a643a185a8a1473b8c20d800d801a004c12450a18b9216fa2f5c4a10bd5427e086814aa13b0c6412f509b83f6053284cc4a30a4d425e08e8e9e93ab0cf41b787348eef1ddc49a49d387560d524a2c94513a616444ea509593aa18944dd47218a86062c33a87209d0b0a4c74245ef894617bc2de509388da149a116c22d1c553a4e02e8e92974301c454d8ba0a123147c658508f8af215cc6ae4e0d83e202540808e0ca11b07c40d0508b8ba21764199463187a201243185009807604240d580eb0316402403b508983da13bc6e74fc1893a3f02843c49707a61062842c10903ba062a841c5bd056939ce0f18e72a10307940a04e7f83da39fa83fc5ed0c09) (q (ReplayFast.packedGroup 6 0x7e45e38bc909de3cc484046f380fe2f3c13a864503b6108c216844d088e2f6401f887f17ca1bcc17e8bd10b7620aa379caf100fe2f3c03281db1c0202345e481f703f21bca43fc275060a1942415c4b71ffd19165f0849d0c8a2f6a400c44d08451bce0078bd68d3f0d7c5eb464597c212643a18bdc895b03bc0768bcb006e2d1a172c1db03f607e45e38f3105ca2f82196c2fb06590a7e07690b084ff01ec21f843917b236645ed421b83e607c45e38dfd179101fe03f8b53168d01fe03f81f3179612b410d807f03e62f2c075806117c207dc5e481fb17ae2d440ed80c901b601d431e86451c461a7c358825b04c2083c10b8bd1179a32d4415829f17a6128415d83350c022f9210dc0db007a200203fcb53178e2d1c428807f01b6096c5e581f517ae07c45e48b51043621fc5e8407f968e2d44075815700fe2f945a78217179a00f403a863d0cc61bcc0ed81f904fe3cc40a0407f96a201fa5a9c0c901b63f1a5a8c0c901b6096c00e82171b4a2d345a3428985122f525a7c0db04b521fe1d4887e969b2f341408be2969713b46bc8fc095e32f7c7a0817103e62f2a54dc53709d121462568791979607cc5e3876182ba2f52256c16f17a901fe06480db04b6098410b8bd1179a023c18086f3095a01fc5a346f39f1642745f246c58ec2184e130808f17a10cb62ff832c856b01bc01080e11e6e0c5c1868bd1179e2f4c047821515e203b415a8fc2883f15c421c90e1083d12b60fa8bcb0f222f8213fc0330de612b4215403797c609fc75a8bdf006e2d2c5eb8bd50c261b145e3835b12c909fe5f18bd504fe2a6a2d4c35f1bc61a6437384f1083900de5e78be301f22d345f2803717a636dc0438da5179a01441348eb517be113c3b14037806e2f6c5f185ff04de03e40438e65085a112c5e688510b512d365e780f9169a2f4c01b8bdb0d23113c043403797c609bc75a8bdf1b2e2f641e784350aea0bdc07c8da51cca00dc5e6885104221a425a6c30f01f23aca5a5cda7062e3f12578c0210aea15cc5ed8e4d17c92a6e7328bcc828b17fc5f140098012002c0a2494584ae19a47d848fb97ca215e2508be09097055c41ec149178d20ee21c8be2906304045e5482f80d203ec070482d871e06a40d0482b811e0bfc32a481f85ee0bf45e98e5717a120761ec8d92903315d45f1481181fa01fa406c49d17c10f160f68be08103006c040428385060f14853480199ca2f323fec08f1fd91d3e07e874f085a195a3a7cbe30bfe0c1424f85790ffe1ff43a785e88fff09bc5f147fd8af2127c70d86930836004c5b347eb890642aa124c0ef03c609222f3c02117c517962e88604856b02e42b9826f0d1e1a6436b82b50b621ff45ee42b58bfe15cc17b85e4849317fc2b9826f05ee0924047808d00162f445e48bbb04a20e7c18982bb0d320ad436b85af0bcd092617b8065049219643508de1041e08543928bcd05762f442f3839b1e4e37242d78cea8ca315cc3f586508ffb076c06087fd02022f2c0f18be08ffb12a403785ff0ae609bc17b8f3717a208543478bbb0d3237ec15e86d70c7a2f342f385af1ffe120c5ec8ecd1c2a2d1a3fcc1ef17c11fae000800b1bd5003e5e38f41001d01e637286451e5a001c03c47e997c61f9e1348db717991f966e98e2c8fab0b743bd47d380b204ca3e8cbf318711f3614382791a0d1f2e3e58b8519c2057463a47cb9fae057c0ba8c6c8f8b057c0b5817118551ece0758e208f6314d46bf47af990e05bc0ae8c6e8f530f3c796414383be13c40a1475181ca1d423d3c1f10a511e7e02981388f3b016c09c479b8c4a25ea328c30504ea19423ccca910f2f189457e479189421d823c7c4871ffd06760ce8cba8f17004420c42678f12340468f8267175d1e263c4827504d22e3a3c4ccf505022e5213ec27d19ee0a245c4427d84fa09fc5cc47858f0a1e245a9826f169d1e2613a828718091e1660b8c0d16a918465788a9b1745136e6658b7b170d0e9675a88ae872305446da43318f360cc45b4826d18a50cc6198826f16b90bbe4a8892d12f105967e78b7f02ca2d6c0a98b6a83b303ec04341879e321012068c12d076614fc8024089898e13f426d402180421fe2041c4c90232136a010c0d100321844049802b004200b4041853b03b1020e041885701110346041808910ae022430880d10f8a18943d687e70eae1fec0c390f31af6207c14c87d081a302240688818830f1ffc04440d18976020c3088029003243cc0c3813101a1061e87984bb0c2235ec0c382ef197a0222177c7570c22026404a82ef128a1f543c287cd08ba061465682010fa10bbe3ab86110132024c177839101420e943c4880108ba300410087fa874b18440498095030a0a645f6879f0402207a1c8c7fd053220f2177c757012e025417787fd0f220614653820110190bbe04c8093012e02540508c1117e211740c28800830f1d5c04980970f2e1ecc41d87d301420e945fd8201102903463f487a90fca1fac22e839081071fe41a18611011200a400c80d10f62061c0d481310722020c3c585d10f9612e43cc859b0f1d020e3fc80d1003200a41a18187035204c430883910f3a034c0628093005a025408b8c3f09761464212808305de1e9c3d7843916951ebe418845d10591e9e3fc80890c4a3a6c40f479d8f62022425d878b097e20ba3c5c0890f2e) (ReplayFast.packedGroup 6 0xde07e806517b62f8c07d8bcf0aea00dc5f2802100d2002403f819517a609bc2538d9701c22f6418a831b08622f445eb8eb517be16a441e4195806e2f945f1802100d2063603f801281f700dc5f288111b8d00de5f180370ae22f6c032c0fd0d2100de5f180371b2e3ad45ef8065179e03ec5e682690ec503ee01b8bdb093e2f8c6cb8bd908620f3c20d86e51bca079c0328bcf01fa01a403f874f17a603ec5e887e90d1d03ee72a8309059a12cc19a406584c22f445f18ccf19862f4c1748bcd04f60af44a44037894a2f8c01b806517a60a145ea4065806e2f8c010807f01f6394c3f48bce806f2f8c010807f00ca2f3c01b8bd301f6394a01bc065179e2f845f185ff0042076c01b8bcb00d201fc0c68bd7062e11520c6c4a10cd617a436c86ac80cb2f8c01081db006e2f2c5f081e3031a2f5c0ca8bd3095a17fc032866a832b2f845f1802103b601a403f80fb1caa2f4434786990dae17ac2d8881d17b906362508be3004200dc5e5807f04922f4c186882e80cb01945f1802100d2002435786ad0d263b841288fbf17ba083c5e683d9009e00d20a1c04f010904fe03f81031ca5003e5e381eb001d001e0038bc7004212b45e9807f00e2000c3aa8bdb08722f8427987950962230a003c0eb027e2f2a001cb4701d62f2c2568bd3017a002403f830f06160c245f28bcf17a215cc13a868f00062f6c21c8007029204fa001cb470d3e03ac5e58bc7000604fe2a68f40800712b45e9830b179e0c345eb835f04ea0c3c5f2857306122f443478dfb0c7a1a546d780b9027e000c03d842d087e30645ec406388723cb2014c43f1105004e0818254801b0c6418d8bcf0ea62f5a004c87f17b620345f08009128a2f3a004c063001a2f4c43f8bdb00262f942bc80290d3e2f1c0f684f3083a041457880091c3d018e34f8bc706ba2f52014c87f17b61a7c5e3810506120c345e88bd706be19a473f4013801a2f4c34f8bc703da21fc5ed84f300262f2420e810500fe0c3c37980291c3e018c1af8bcb17ae03fc1e18195041900a60098bc9006200bc047809117a200a45ee4063801a2f4c18786f30d3e2f1c0f6887f17b613cc20e81051c16387c0ab835f168e09fc5eb400d8d3e2f1c0f6887f17b613cc031841d020a006c256818d168e00dc5e5800d17ca067c705865b02b61b9c5ef81430109067e017808f01222f445ee819f0b7633ea006c4ad0d3e2f1c0f6887f17b613cc20e85790ffe00320cfc013179221fc5ed869f178e04141c7839f17ae0d7c73f86d307790636256869f178e07b443f8bdb09e610741368819001900a625585bb0572067c23b400d9dc600342104013831a004c5f28023005201fc187821102060382108c013094e2f920c6cbd3095a1a7c5e381e5083a023403188fb0cb61c9c5f0887f17b61a7c5e384f303ca151a009c945179e1a7c5e381e5011a21fc5ed841d0af2127c009818d17a612b43508211168e0d7c3fe8bd6831b004c43f8bdb128a2f3c34f8bc706120c345e88bd7042a0d7c1728be0802721fc5ed8945179e15e434f8bc7020a008c014807f0026038c57880e106be128c5eb8be117ba38440c6401390fe2f6c24f8945179e15e434f8bc703ca0234031841d0cb2196c6f286e70422095c5e987ff0d422d9c5a38013000a108409e8e0084af1a7c5e38945179e21fc5ed849f03ca107404680630cb21c942bc85e90bfa3e02108c87f17b6127c34f8bc703ca107404680630cb61b9c32c8de5128a2f3c2bc81051c0e1b8412b87ff002608445e9841b179a10b40398d9f168d2bc643f8bdb0d3e2f1c0828023005201fc07180e109462f847438bdc928b00bc12e48fb90fe20345ed47fd861a0c4c5e98bd1095a09b43fe487f8062398a428c54d179519a63348caa905701fc3aa481f863223ea143c28717c51a8625685790d421d3c5e647e780fe0ad45f1479197aa09cc5f146f3804600a403f80e31c511a7e03f814c88ab03f4070441d883a0bcc017825a883b008c5e7830517ca01fc253881e85cb0c142798579128909fe18d806900fe03ec2f383390be6038212ac30f1c51086e075817100ed001e34c8dfb0dce18f420d800700f5079e07e808683b701fc17982fb105e2f4a0ecc27517c5050e216845517c639dc5ec407f80fe2f3c0f38b4717c6076c5e987e703ce2d1c01b8bcb03b22f7c13f866d04aa2f1c0a18bdb089e086a0a1c15b00fe2f3c0a182e50d3d09560ed8bd303ce2d1c20e8be300fe2f3c06481fb1b6e2f5c5e68da50606084400f825504a107660ed8bd303ce2d1c22b81d8883b1a6413fc6e704362f8c0f38b4700fe2f3c2168457089e114c5ef8bdb17b215d420e84ed17c1076e5f181e7168e00dc5e5807f179e076c13782f701de086c216844f17b615d440690a284ab15d46c98bda8437079c5a380c9010d079e5f1807f179e09d437980eb179607cc0f881f5178e2f245eb835f04aa086c0f38daf000a190c13f42558de603ac3c8425386be09d42ba843909e6095400982528de7191403f8bcf04ea076c3798bdb0aea10e4851830317ae20ac1728ded00f91bce42886f2905707d40fd8bcb02ae2f1a379c6f317ba02445f0864501ba20ac5ef887f0d2e3b6c5ec487f812201fc5e781db0c7a388c38f8e8b17ae07e485a8bc8905701fc5e7827517c2110403e863d1c46198c7458bd703f6))) (q (ReplayFast.packedGroup 6 0xef445145eb90fa2c622f4c59b1e05179e1ea84e881e703cc44d45b181ce3a222d6c1e5216d028e15f80a280cb128c0324315862a16ec77645a988621ea22cbc31704bd10862a8858309fa10822aec3d51bfd15662e98eb08a8f0dcc259c3bb093512b62ec8fb2884310846e1428f8b22092c147449b86821d7224ac5d91d6111de83887eb0a4d11962ec8f0088ab129c00344298a0a1562210cf690e0110762c9824b1a59106e1f284c702323e7a1f5d0c109890f1669a8c1f057e350a1b4c369140628c41ba89ea86d30da4523838114b90da61b4836f15c1060e0c18ba4877b0ef42808892877b0ef4282850b15c90ef646084fd11850d7e125813d06c90d262c69032866b016c2718dc1026d0cb619f83488623333463c815717290c2e0c282010776375c33d83968613117438c85b2860b06141cb42f78b963eca176c5c90ad909461a0875a849f093c12842e583be081215cc1671cf50ade0b19008856b045c08d890e855f0cfc3ed42898b063f72143c527034d0a1600e802f02650a0e5068a0707ca2822060c0f3016902f6288870b0e1a1b743458419018202f41024281893a13b420c90e70a2109fe36f863f083202f403b427d8502156c03d8fe307d509ee21e8e731c4a086a139c4991e7909be8688639206109a608781a284cf014c8074265821e07c40d1425b80a602c212cc11706da05dc81a8e9e84af1dac30a42558b860bc42558fb8849f099c139827c800b00142cb824f0b36163c59c424f8b2e093c59f425184ce09f413882651721093e2ab8597153d092601982b1056e0c545e04211805e006c12141eb8b9a0aac1d682f083cf17446c241db87ca15720ecc22b1e2d067e3128ac6832b026403683192029063649f81171461002681b8009031a30b40b58b6c831b057c0aa8b6082db174c2ec84c4828b2dcc3e5413f8a664122091c3b310b503ee2e482af07fa159a03fc10b1c8d01f627e900080f30f6c31440638a7e139c2289076806f006c0919018801f173415585c2801b04bc5bb89d280171194750400996ca05840ba816c800f0c6c7ab400595f639246358b048003001c5e9800105ea2f4417b8261179d00063228000800713042114001800200145e78003006e2d1c6ed8b4c80071a7c5e38037168e1d840068001000a2f3c005800301c600dc5a3806100123802002c69f178e000c01b8b47001e000434f8bc700160f14002400d8d3e0032002c00717a61e4434f8bc70006038c0668037168e018439486551c0233bc31e8693000a01f4128842d082a10a45ed400b811e02345e88f291791001e081800280031a7c5e3800301c600dc5a38bd703d600045e980ff1796055c0038063179d001e34f8bc7006e2d1c001800117a603fc5e58259179a1b1401b8b4704b22d32000c037168e0a1c00180e3006e2d1c030869f178e2f5c0f580010caa199c3948687000e2f3c1af8078800f00dc5a38007001300f45e682170006032c12d40078d3e2f1c5eb81eb006e2d1c030800301c60004004807f000e3802000cbd70d3e2f1c00180cb011e00040058bd101f62f3410c8145027e18f46fd818d19ca2f3a0c6c35f049d051600180cb006e2d1c136825b179d04fe00180e3006e2d1c004807f00ea001e080800681f71a7c5e38bd7006e2d1c13c8613179e0d7c3dc40798d3e2f1c0f5800301c600dc5a38061001201fc080810317962f4c3b283c70daa2f2441687b280c707647fc400f82ae20c2006c3c5178d000e006807917b601bc0018063179e0bdc01b8b47095a018403f84a5001e2f8c01080e1062a2f4404780fb0caa388c7668d9917b103ee007807917b601bc252807f17c60084070831b01f5003e5f1800f17ba2f9403c8bdb094a00340018063179e0bdc01b8b4704da12b4030807f0bfe15cc15a849b01f71fe45eb400f97ca003403c8bdb0006018c5e782f7006e2d1c13684ad001e2f5c211842d17c61fe4328400f80f22f6c252800d006e2d1c0018063179e09b43f3400d97c2000c0318bcf05ee12b401b8b4704da1a7c006800f17ae01e45ed806f00fe128424c8be517ba0c6c707400d8d3e2f1c03c8bdb00de000c01b8b4700fe215c5f28be109322f74707800d10a101e607d80c100f103ee01b8b47000612b40318bcf05ee09b440c818d17c501e60018063179e00dc5a38be30aea206c3178be080c7018c001831917ca0514179831117a20c5c5eb84ad006e2d1c40f80790d5a0a0c5ea4079811e12b401b8b4700c21fe4394406380da000c01b8b4700fe383c5ee807917b60a1c031407980da01fc25285e701c1018e01b8b47107601b45f183d3000612b401b8b4700fe008407084a717ca15c42ff807900c61ac43a086e7065a16b43238bd5071642ea001cbd300062f8a032c4830989001e4258bca800701fc0108003000e2f3c036813f094a2f6c2b8801317c9001e001802100fe15cc2ba8be517b60c3c1764003806e2d1c001806d179e09d43e14003806e2d1c144806517ca008401b807f000e2f3c07d8e5501c22f44001830d011e1a3c5eb869310ae3a2c5f04007804200dc5a3800900fe394c0cf8bdb04b22f340038194833f0c2c010882a832b00dc5a3803d1daa128c5ee40fb860a008401b8b4700fe037c24a80fb031a1d545ed418d887218aa07dc037168e002403f80078292001a032c0210319) (q (ReplayFast.packedGroup 6 0xe5e3fb8a70872b06140418f0b072d0bc61a08e7d072902b62ec80ad05e110862108a890c4a2b8a3afc591130510862108af70c4a2a3a1c9c55308ba13241f287b320021d7c38083931fe11086210873395d2189454544218f320f943998a991526108454647338e6618942cf48038b8e17b42de473387ca18945808fe10e661c0c1de878c8fef189452f47f3814206da3f6c5511cf90a0e5088a09141e0a0c506842114151ef6312890a8f43100c46884e88cdf2ba482b8afc89b7005c8498034871714cc73743718b8e41fa165c2cb11960dcc52642cb86ea0e2c45042538aaa3d820b7cb7502de31da0edc15d02b22e1a0e9c4c704a1060e2e685be82ef142c08c85a4828b028416541378a3242ca06bc5871fb503562c38fe0818f14bc78e40b98a6213a2037c4db03621e12036c51d08dd01ae24e825280d3074c6dc81ce80bf1cc40ed4023817201da00bc06d0c4a0dc403680170c4a1e8200bc06d00de01ac011801700d2017c26a81370c4a1fb4422811b185a316c2798c6080bf01b4312805f1086146442287f700d601bc09e8c89191a13b4647406980da18940a28843018e3f4c08a88451eee1c043988023002e04cc29d8069043a3f443de886503ce3c747c2883f10be31c44294069818e01b406b80d500d601a46d687f70786200c1dd8182818f1fcc42281450fe6210c063811502ee04f43fb417789fe07fc0bb90470cdd031e06a80c7041a206e1d98350828b017c06a80c700d601a40a2820d0a3204b4004414580be01ac034851902891f1e096907680bf01b43e3805e90331ebc5d347c780da18941b8c06d0fee0dc43e347f38c4a01b22bcc57919fd1ef6313806c86731ebc5b88159170101b63f980d7018e01b403487bd067218422bcc5791a0520262e9904886b70f94210435986b60d6463f47f3897e1fca1aec35d1a4d1fce41388090fe60de43de48118756079a2cfc81110322cec2cf8b009033164c2c38afc902326244cd8585133d20362ea83ff0acd0fde1fb90f889d714fc2754089823202223ffc25d0ffb085c2b447f9812a3c123f4cc1d0362338a3f3c62f21ad1f6e3ed8a970c462a623edc6250c4e2c123e5c3271a811f0e56a8627167d1ee61d683a08e6f1cdc2bf47b388ba24323d4c7530f4b0c7c19389e28f3b188c56947958a6e13aa3c8c62312fd1e1e26b82808ed7132c55647658eca295c4b0838914811d963b2899b06e22b523b2c37906ea25e23b1ca5d15c20eec54347618c4a25c23a9c9a3129a0c944c0474f95a641ac570456d993a1e742b64741801e12ac779472781ba11ba392c0c901960f0c31042a989c604d20a9c5cd055216fa0a8c151174a054c5b1415182a2057462b4169985e32140b48b6e8c9f0eb4155864e8e3713f4463470b895641f2377c4ef0b591b96722861486bb0d7464a46b180a21032357c0a117d51a3e01d80eb02c601d22f7c08f05ea19522d2c3e51d06076a148c11d098e0f947c34263876a0eb448483b111fe24c4131892f123a23b41be8b5f10ed098e30d826309d20ed41d888ff075a242419f891d126204543478e2f0d660a4449e87250b4a24ca240c2cf0ca10a461da83b10d1e0a4449f84bf1246351c43b89310bde109449d841511da3eb438d43458de615446f34291876a189c48e4263876a247435784bf07620ed447f891d11da0df41488927075a242419f893112461c2c4998d9504c60b3c74e893d08ba1c9435986e5126e0fcc213893b082a355a131c3b507620eb4484870b04c61ac449e4263876a0a4449383b1075a242438589331b2a248c47f891d11da0df41ed833f1262117439286b30dde1b941a28481126e087404d83f305d2109c49d8261082a34ac1318d448e4b132c7af893a8e17247447f87250d66169638585a48e4b248c47f891d11da0df449886e5126e0fcc213893b082a21dc76e871a819b033406e820c8e1b12ac7db470b8776241a379c5850aa2430a2d2c6c71c5a05fc6104291876a24741d886f3076a0a442d289368d5f189c49f45a587620ed447f83ad12120cfc476822b097624fc757893a85230ed41d68909123a0ec447f870b11da3c3c10e8e2b096e1ae449184bb0d3a24fc35785a5052221da385c3b5123a0ec4379c8ff06fa23b2372c37d16b10f260c28e2f0d661aec36386831c5a0f246eb41b3836638ba370c1850d211b664fd88f7030a27ba36bc6911eca19ea36acfc91c5d1b4e485811711551b1648d8a03022e22ea358c6190bda36542de46af91da0c9c49f46ad8062007c09c46a18a9e07cc34c469f81ca3daa34cd0c1041a153a0beca7d1c5e1aec31b817d00e6265234ac62512651a4e34990dd0232045c50d469391aa21dc08e889c831b0634473469187760e5a0ecc33f03b11a3e435868f11fe0e2c47b468f90d60e141bf891c860718642b642ff86060bfc6844687850e14b22d8c1dd0b6111de298847688ab040422a42b783ba0ada13dc03f04f519ee1b88cf28187023c06146298a5e42622f7c5c70bdd006e017801a855b155c15640258aae0092136c26d0c51117e24b845e827f176409f466b82063a62334c0e5215d05560aa90888cb713b47e0465983564212328c5c71b95191629885268c73115c7d6426583760992317c5c90acd18ae2e38b928037006c6d54629863a37ba309c4fd1fed17fe3c387a4877b) (ReplayFast.packedGroup 6 0x142e38d8b170a16236a399d06b15a51626399858883a715540e949219fea27e44f889a70f82279a399c4bf0e650d8661a8bef06c2329248fc55508ba0b2a2c8c59112d2160c4b545918b3a164453f490f9ffe1fac22c46d18da2160c2ce897a918b132446247d3869e0d4410887d291fb028460142cb86820b2a449c0a111251e6e31289fe8e671ccc2d3858f0f3523ee2e988d587623c8a343c6871e29234643e837b12bd23264e18ad10532299244bc62513f9224e08c8000910b17546c2487f80b604ca41ec5010a0e2c521bacfcd13d20dd44fe440f876a103a413c62514d5174631185d08fef428475b87e38bee11ba3dec8e912ce06144bb47338c4a1cca2c4c6250b12168c2c88ad88b1325fc2c4897a8f6716844c289870b222bfa2d0c5a70b42163c4ce4799876627323b9c2611b8e16fa3afc10d026201642b447339f9625ba38ccbad18be058c67046f582863b742b746f18c4a2a4a092c3ed02491b46567859112f11b3e019801f048517a601982b0836717a43f185e90365170684185c08d9b02e47ec8c208d0f14c4296c687021e14b2361c6190c091af6280850d1109049e09781268d232bb427e8ae68d031654312874e8ce3189445d4635821e069a306c62514051746312891a824f049c01a45b78c4618945694525821e04ca259c14f1bd1126e2e88b7c88ff14e431a44758e66247a060c3410532030212cc20104b10e5e2e98f2285970a647ad4257830a132c1cb41d7867a0a220d9c75f15f1030622e84cb030a1b3c292405f80be232c02f86251155017e02f853703ae1f6c3cc80c1201606cc6b982571532274443f8a110402045c1a586bb0d0606e4050860c84af189454689b913e61414117811706961af43b984b30c2906ce060900b03ae095c54c8a1114e2080408b88d50365095e060900b0f32075c3128a8d14be27cc282811709661b52060c79900be14dc0eb87db1012095c1d588111e463c741658a9915c642a410080c1184205fc32281b508b61bd434040c196062b8c57981a915ee132c22e837302fe1fdc06043738ce21492060c3ab197633ac84d803308ea2fa40608c7285970dcc29b88090352204441e83ab1e3a189454480a1059630840068f2b016e1bfc5f342cb952a2a3c5448a8d1526117428285830c2a1da4378847e84af1e6412b8a990596075c53888d515e627443ed85b7105e126c52645b783ae29c446a85b68c1b12ec57145b795e62bdc2658a7115322c044138a4c84af095c1b9c37b11f5095e02f8799107a1f6c3128a8d14be14141b9882f152a19142a982991526116c2c182570b6d0dce0eb87990c4a2a3452f8a8f030a0dcc34888c88967160c54943978e323dd21b9ca8d151e132c52f87db0bda171c54985bf146e154414983410da218320ebc8c903ae1ef402f87db0f320e5c5de8373112e22b42828a9913a2249435986bf096629c471c889311a22c021cbcbbd06e620ec1cb88ad0f6620f4797822f0d661afc25988fd1531075e46487bd0fb6017c29b880906e604b41d988310f32079c83b8b5703ae13e40bf883b0d850dce1bd837315311b0e45683970f321a4641e849b8d220d0454a855305321b341cc85dd0d961b0c31083b9093523f619f862505122a4a47dc2cb146d23264648a3691ab05fc0c28c2115ed234626590de9193189452648c78a6e3c547fd8c20918b06146c148c38c4207d41e148ad91922bca451c1f30299228606d80dd0bf6188244bca11112e1414505489b825a2d5a449caf7118a1414575469187761a447b2849a90ff21fc50840ad876a02b241bc3b3106d21fe11789d086ab0a141aa47f9834609a410889d28e67248c27e892081eb032c26240b581ea02d202fc05f0e65005e00b87f888ab005c22a40fb802e03ea435c0171c1d219600b8e928027005c0094007802e001a42fc0171c19216e00b8ef890af005c6b04125802e0492429c01720b9214600b8ee687fb005c1fe484b802e3952422c0171e95210e00b8e42907f005c76f420b802e082a3cbc0171df51c1600b8d9081c3005c07044b1802e12c201ac01700690a0e3a3873880bf1f6c141879715222a6402f890b097622ac54483e50a16046426f87010e622a4c2c18fe080bf12ec38289f31e0e2a3c2648a89153222ac28588fd15261c042a8858300bd20ee29d83af177a3c7401247978fb620ec3cb81350c4a1a4c25d900b080a19bc62c479790761e5c3ed82831e0e12ec31288cb14222c0457b866f0236154426484dd0df62414526483b8f2e1f6c14183ab03ce10143828625119619bc491820111960464579851b077a33a46328e7119321fde09e8a4c8e0b14ec5de8831077a00921bfccdd06fe1c1231ac5d92091108623282f705590a0e3fb82830e650bc637d83410c690a4673485291e521942141c7db072e1084297828310120bc43cc428390760e5c3cc8283067e0a44312883f15110a465718af31602248c2a8829085e320bc178483b90761f6c1cb8799177a0bc641e82f115122a6441fca8d06b62a4a178c62515e6293458184c707760bc241ec9b90c4a274241dc421105e1f6a418c3b31e3920be73486511e523082416c5511c2d0bc62a9829905e120ae47988ac87d714bc31483ea904f15441a0881f9cfa1a4236bc1850dad108621087f789761f6a3dec7bd12451ece508862513e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0210fc015043e089e3128a24843f188c2c482230c2a1da43968fa907b60054312853704462b0409e896309d102b631280150f3a162411186150ed21cb461b821d002a087c09187910452188c30a87690e5a3ea41ed8c37043a154c3a381d3015a272210fc2230c2a1da43968c370f2208ac87441d3956a20ac55340158c4a00520c0c5cf07563c8c20b40258756105a00ac4bf004a00541168bc50b12088c30a876f0e7613340c088ab116e1554125857f082a22c20c0c2230b1218543b486fd004a00541168bc5097e110c26681d3043e146c0c0837b06aa2af412e824b1a35087e4dc89bd0232137c1ef84bb1375074e2c482230c2a009400a84bf045a2f1422185cf0ed21b2479183ab03a6222c453834105320e640bf8185184222ca0e9c22d044600942e78589002a2f1425f8f230756133430a87670d7e074c0c0c22d075616240128015178a12fc26682230c2a1dbc39d84430ee218dc3b386bf0d3a1da436481810de2433c5338abd00e60d0409e839902f206ac0bd41818aaa093412590310afe178403384f700e6104c20a828f051a2984190821f044e0af41a08181073113de52f86ff06820d920e9c9b50682074c4df44cd8446185422185cf0ed21bf43648881128613344b9808912e9133679183ab12ce0d0414c839902fe30843de44438b9e242c474886f00e6110a20bc3551b5a41cc20b8cea863b0c743024417847a1492116c015004a162425f8625045a088c30a87690d6a105c24a89f30c2a1dbc39d87690d6a178c4ff855509ed08b611186250459110e37a8bae845b18543b386bf0ede1cec3b486fd0d6a110c116868713f108b644a84170b9e14dc78089ef045a178a221c4170d7e3a7c2f186d3099a110c45b860709ef092c20a857e899b0cf41b6813d1ecd125647c857a882f22044a8836d11d1005600a802506bf173c3cc42238bd6125200ac0250b9e35c45de84bf0c4a162446986150ece1afc3b486c90d6a0054111889513de2484116c9ff06820d7a111c33d11f226fc44581d386be271200ac6150ece1c1c35f876f0e761da435a88810f761efc4a88967128625ec4b78975203e088c1168555120a105420b84cd002900962c4802509ee1d9430a87690d92074c41f867d0c4a245453288c906820e640bf818518422b1233ec5890c2a1da433e83ab1b5a41cc4088dbd022a05fc312891513861fcc550483f83a6162427b80250c4a20fa477cddb04c2335a41fc5d307621d9430a87690dfa245445a8f23155e020c56282b58a5e20220e9c6250b1213dc3b286150ed21bf401282b50fba2abc41f8a651576074c567483f8fba2abc1d98dad20e636f408a81991ba22b123eec123025a3ae215ac2b5004913de312883f0b12125430a87690e5a30dc3ee84bb09ed1f7624a86150ed21cb461b88ef09761f72477c5191acd1f7602f88ef0fba08a44dd483f8c4a00941d88589092a18543b4872d186e08741a744f789ee08a44de882b137513de4b9882b12e112561bc8fde856b174c3cc40258c4a162446986150ed21ad424a802509ee22d2012c58911a618543b486b5092a178c37e872d186e0094343822b1d3e0ad4440468791ee225404489f6804b162446986150ed21cb47d483db0aa61ad424a85e30a6e20fc44a8687004920fe35a833d207112562c488d30c2a1da439686b5092a20fa477c9710fba25ba41fc83f12f2270c47c89fc907f30dc38cc92d05de08a44d244958b12234c30a87690e8e1bf435a872d0e3222d42ac84948e33174c1da8553186e3ea410e83db015a3c8c38c822b1d3e25cc08d88808e3327e44fa807d13ed125624a8aba8d8b18943118a468c17280c3628e9e8af73a7c445811711dd15167d68433175d13de4fe836d122913d674a883e899f0cf481f4443916e24a444a437b888642941bd4495955e27544fe444386f6053484f81f30e31005609e860b09ea13dc26784cb03de00542a240258b1218543b786e90ed21cb4312802507b63ea45488abb08862b3a012c5890c2a14dc3b486b50c4a12542a980250bc615ec4ff891706da22da2bdc76f0e761d9c4c1857b13e51256567891113f900962c486150a6e1da435a86250aa61254012805f130a27fc79789c4930b1dbc39d87690d921d9c4c189210af710544c2857a892b1cb424a49118aaa260a2f1c8b113f20db448844178aaa178420b857a849b15542f1824c930b177438386bf112a401c305418f8296063c0a649838ed21ad43b38f4f1209167e20a8d388843150421041b38366167a051c0e501450db61b68f7a803700c400d4181811a060212ac2550b7d25ae0308e0084fb00f413e441f893e107a390c1e90e4103ee04b80fa806f0ecc01b4969893a2d2a33bc5cd0ced18c6048863090af215c75544958c4a188c2ac8495106a1f6c56987dd154d1c56856814c815b02b438a8ac892c7427c648460d8c4618324b0c62513e91d76286875c8a17188c28546cd81ba1b3238dc6230e350fb61f68e3a92930f8c1f08a728ebb1404458407980f21f1a305c13d0c161d72422c3c1077e21123b5c76b15550fb61f6812710651a1e28c868706f50d5611a8354928b0d0486c44298d0e22ec1bd8ac086770b7419d437b86f610a2343d09f16ad0fd628c907107ea18a434383ed08e12496018847091b72c742ce898e8e37258c4bf8379148d) (q (ReplayFast.packedGroup 6 0x372418983c300661c9a3c8c6270bc51dc631389ca8edf189c554446988d217dc2de476b8cee014c0f5412787e6049a3b3c1f90c41169673c85a48e8f142c38d81d28e77189431186c5154e2b2c55a8ad9068213241f290e48e67188c41345319d7630820e9c1d30b6d14b6298812d0a591c1e1b88efd006639e237fc6230c4a22ec2828ac08de342b409d41d38c46189439981d2845b188c82c8625123622ec39986150ed21bf411646e98a5e182426d46d38b963612366c29911c909a667586bf04d11a9e1d386a704d11afe06d82b30d4d1af65818ae308ba2bda353c3a103f20e9a34ec4e308151a4628d8687884e0cc21caca87127e29744738b25072a2cda33fc8e1163e2cc454089370cfe2b5233ec54d03fa214a2f1c5e311cd19c627084850a4d18de7a486c28b4f108c2d380330b49118e26186568817133420541739e5630820b4ca81053227720adce350d9a356a0acc15919c6056c648416182b205840b98c7682a305440b4439996460e6453c42498492118a315c62b163e0f7c1f18b0c8c570f841f18b068c171f6414c88068c1314bc8014159994605646b345e394ba04f459745e1924e170653a8a4f16160c2c55445a7884a336421180df0b8116962e3862b0b79095e472887711ba237c45488e1119a095c448441b93c224f459e8b2d1646106c588417582e205d4671446388c63a821b1cb13167e2d0c1b18b2489ef0f94592416f82de2ebc6718157192105660ac8cf0854734bc69d8ca3198e0a8c6b7427184e21f421b0c4f702de2eba138cb4904e20d8220bc5a50b4e105a2d2c8eb0b1e23b22bfc4e320cd15ee4918ae315d2232c44989d0892b104c4d04331976a2edc5d9849480df01bc19844178b2624ea190c889082e2592161cc291a92341c5e18ca305861f341904575884e2ed22b8c4231eaa35f2222c6bd088905760ae8d1b02be31e20aec17502ba31f22afc55f0ae615d46af455f9a2e15c469044f78f5e10cc21f816f1ab912f625e88888643250419088788817016c20544df8b9e366a13ac27504e235742198d5483b703940758bfc82df076c0b744cf84ee2ed2266c031003e04ca25ec623110d12565db8bb8888b22242818992888722244c98965088604f464f4443932610544cf43579f5a050c1ab442989e6357a20bc13d1325104e4c5845d13290dee1bd8d5287330a644eb426f8aaa177c137438d9abe34842ba8d6c86f72eb42198d5886db16041b1c5510b490d561ff853d09d10c7655784fd15750b1e13c896a858b12f405742bd8a5e153a111c4fd1055087e777862083033ca4310417b87fe13a20bcc1790a0e140450b4179941613f4504417794de140453b4123907a1a42056cab90ed502262a990e2802b1894044888f002902263128089002a1d744558623097e22ea044c62501120054286850509f22a341fc8f208113189400a850d0a0a43bc039c4bf00bd005600a8a45002a01cc31288b880e71894039408380b2308a039c01500e629a41a0897d0b12088c30a87670d7e28a41b2824b15ad01ce00a822312fa01cc04185890c2a1da435a84951fea271c1d58dad1b7a3cac044818106662b7451483231905022600a822312fa01cc04185890c2a1da435a84951fea41cc6d68059043a1d9c35f872d15a2308c2af8cd70c120ee45148362810718940398589044618543b486b5002a24641b68ff50762020c5598bc515a2188c4798add03ce2a92041c5890c2a1da435a891906da3fd447d883480e718942c482230c2a1da435a801512fa01cc4e388f91fea20d41af808315a101e606887dc80e700544be8589044618543b786e90ed21ad40398079178a3fd203cc4cf11e22acc10e907507b60fe410f8a9480e70ed44be85890c2a1da435a872d15a201e47fa8073156623cc55285d91399020e2c486150ed21cb40398ab311e6126c5524079845623c2039c0790245005600a80730c4a227a039c625002a1b142c48015010602b4480817712be0e344d78073148206042e78a330532290c2aa86150ed21a9c37e87470b6a177451e808914760c7414c82c5058e08740508f0f147101ce114807282ef257c1c689af13ca045c1128fc9069502b631280ad010600544af838d0d8a0ecc2c4849b0a763e1451c87dd148220ac51d40ad8106005446986250b1202b44af89af13ca089436285cf1ae21b9451940ad8c4a257c4f280ad1481020e31280150d8a00542c48179010627941d889010ba62f1452085531e4628ec0bb8d851471020e362895f071a240408b817b1476185436a8769146635cc37e852f010628fa0bdc95f071a240408b85371ae61b545194179802a2ef436240ad845601ce1ee8c36802b01cc00a822680e7188c31282bd002a02b42c482230c2a1dc431b87690dfa1b2435a891b0c162724039822d156901ce4bf822306aa2a5c0398ac1027a05e40bd8115035641cc4a28a6a86ab146421440ad8b12005405682bd044618543b486b50c4a2f1430542bd8c460af400a8670857b189415e4321827a251a15ec0ad002a162411186150ed21ad415e86230b1225fc41189c911f2280c42b803104462b040a58f9a857b02b4147c3b5051b175c4e6424d846a0d3a10fc073088903463e380d107e6215a056c0150b6e005411386250c46087c2c482230c2a1da405680150dfa2ad448d822d8112) (ReplayFast.packedGroup 6 0xb1400c801d096e09242138fad009e06cc02f8257049e098484e8f3484af3eb484f844505861a7427f854d04ad007600c811521a6007438380b4803b0064097834f0c36186402782710a32060400e87431b2a116200ec019213e013c85e90d3069e186430d812f06660074138851903020b0c2e1826104d61bfc0cd4271803a42f4199909f00be3eb41388743094639e46ca8e670066139427f816f04ba0e9406242719f5a017c85e8333213e170c2de82610bf217dc7aa826b05623a0473384ff04af05bc062c5eb11010306062892e805700ac4d1404f803203044428539069a3c3c660804f0e120e62027c4bb009d030600c811521a609c413a85cf016a14bc20d85c120220e64829834d0afe0c0a05ac01515ea178440880c10f5e35943f6831f05e2333c7a48257053202d44844257981e095c69842f19a7a304c12bc45d04ad09d600e8f790a5e106c37890c70732414c26684510e0a15aa138c271105e1c1a138c5c9003209c429790110de2431c1cc834d0a3221fc17642718b920064660834d0fc63c8c26687f71f4a0c4a12bc93301422c2a0cdc3211316253435788ec830313046d240c1929a26544d088ed132625944b680c1131505ee5428b350dae2d0205aca83146a29f453a8a85049611740508d0f016a302a0a8cacd15aa26044e58a4915b62b0c5368ae1099608a441640c59636294459089910dae29e2015c6271301007600a87c68033006400e83510056031425d815082b742346104151905e056c2e040c58c360e6429380c502f612e428d40c5905e170425a8d5a80570d4430d835300320074015821102960e6427c81511e1203120a8c2110296408c08981510e362bd20a8d0bd045a32443c887f2822702e4419905a8057006400e83510c360e646108f2b0056031600a89c105e23ad40b2402b86a6006400e8c211e560d4430d8527047a08d478484db08da066c08985f9005612c41f5402b8c3e408c1998cc30172216476e8611018a2604015888912ca0eec0a8411383024282062c7b30e16187c38d8d3318c6324468f8baf0722353a015c96d121229d44db80a10f09006604a802b0032024c06280cf1d4a09741068da502ca1e0c138877e803b00741a8402fa1361f3200ec3530c36007401980310d9e069c7d5802f002a013c57a84bb0c32408c2b383fd0a360ef42bd8d671836105a017c01d06a61b3c30c824908d2392c7db862e803b0d4c00e802f009e044c25d80150cde095c8118373104624f2089c01515ea0d4c11e84bf0a360ef40a184270976408c203837b0af5013e00a9063072a26c43138a4915b629b456f89810682092c2c68e58805f00741a98cc30c3600bc027806f897e08440a5801515ea330c02f81b30286109c2218baf1a3e12ec82d8274809f005457a8353047a1c141aa8859010a408c273854d009e3cac0a687d11bee1844476404f822605940d2888910ee37dc037402f802a2bd41a98cc3066600bc3e390bd096e35040a186110ea500be382835510b219f200ec02f06a6186400e85750486013c02e8727096e1a46348805e8aeb0d4c7258d950c5d13a625b8e78803b007410c82350cfe170c6ca84b70a360ef402f80850ae90ffe468822c805f0d4c30d802f07fe090c02e84e887ff0d4c30d870510b213a41ff87070cfb1c543dd8112805f0d4c30d8619005e08640a581a70cfe16fc2fc861f0cfa139a0cec3c103391fb6542903b11ca24f41858b348727189c1c945e18bc223323d3ce030a8d0e4e5548ac314da2b3456f888f07262ada2a0c54110a63282337c83f156d158642b8ad48a8b29b43138a86860b2d0c5978a87164a2cfc52e8305098e1fb2182c93f150e1d8c52e8305166d13764d884dc89ff35742a28d5485e303342b04119872a13fc31388bd14922b6c5368ab71572046441e855105e1158674a85fb11850e6615e87a70d31046648e88bd02322ada0b4c405077a18ac28d8d37073205a47418560873f0e9c1cf83a08c5718ac33746f18a5e1bc4294486f950624ec59986e114b113de27b8b12905b0d04416485795020eec52b416982d22cf23f1c5c30b7a17e47a847c79022189c3e341618fee0f5c75b415982c2056233fc5bf0fc6170a27fcb2911c219fc27f8b1e8fe71fcc45e48538376308241fca5116362c8458f8a79107e417c3f6c3410fd902b64e58a4915b62aa453680ad159a247c56f483f94a22c8c4eb87c114f120f65618f77156d15862b08f4d0aa22d021cfc39f0c3e171241ac8510741209e74a885e8f270f945ff45c1905e106c3c982bc883714bc0668c210a4e249484643738fe608042e0841b1636275c5838a7920be11740c280a106e51c1e40187070ca1208e2e08927126e24c4484893309fe0e4a2e0c11900021ebc05085c09023272c48e8a4915522b0c5368acd01822b7a0adc53702b50db61b68ae08fe7272c48e8aa911262ada3e6c8a102990fd63138ada82b702e41fa815a8f8f2d145898a5d165e278c49f8b3701822a1a3deced30d81056e0ad864487d7146c1f547bba15a0692093c12720cd1e7649f8a8711ce1e7457043958ec622641ca436391320d8a1b6cad5111e2b6c554836d156d1ebe4e589b7112226cc47a830b13b51e7652e830b166d1c9e39385bd0b7e0c4e18986208e4f007c00e85f90bee0ac423785c28303186c0c085288627))) (q (ReplayFast.packedGroup 6 0x185c00c801b004a04641d5800d21ae0e7c1d0846b108a1d0c00d80190756009400682431b7e42f4199819d0422052436788ef02264304271851906ae017c09186110886209c1b0887d1101031600c801b0756404205bc0190756435c1d0861f0b7d009600d80190756009429981d0810b36ec10f4025810a005408c8239047a00643ab801b075636f4795823511de40442e78025066602dc1f683570c22066c4d1899f0b162622042c0190eae006c08c823d046a1ba201bc7a515c21e94062402b961a2cc422e8b3c803700ac00c83ab00360d3c8368037177a03ec0948c2307420efc4284037803600ac01b801908420eac36980150f8500de00c83ab00362734015834f043a00dc16b85cd05be0e9c00a817f20e604540968af51352021485e836d0f960d8a042c9a11316266c4c88793132900de00c83ab00362734015834f0d9e176c07d8129184639e41cf402b80320eac00d802b0a763e12015c0190756006c1a7906d04720ccc810803711de1d5c4e685c9002a03441d083bf00561844258808481a30acc6dd8fae803700641d5801b1b0e049c00c83ab01f61a9c09780d1043236b2097d0f10031049e00c801b07562212091c05f000a109427f41199b5a006207dd073003103461d580d119d50356155865081a31afc3fc402f95522b7c22e8acc803700641d58dad20e61a9c00d802f054a0b5c06883a307822142068c01920e636b402c83ab1e461492017c0191b5a0eac83986a70432016461182690bda35f46ca87e680370064839909f07561a9c0bd8dad003608e415582cd217a005457a8d411922347c19085e302ee3e2200dc0191b5a41cc1d586a700b2308c10c826900361f9c07d83ef021e0e8c30f84e91af9006e10c80590eae049c3f340198032006c01783b3106e15041a840b58bf217dc07040378766093200dc0b5003200bc29a8037101242f41d989cd01a2006c0a58015069e20dc1a88af505be04546488d4106da0d8c193832081a3006401783b30b9a315205acbc5006f00640178535076600dc03c817b06a202d428d84bf1d6a0ccc30880d115ea1d4c1908c8281a300bc00c83b306a202d403c851b02f63ad425f83330c2213e44e680150b9242f40e9887d024500de7958037029502b602a833a805f046400c8015005e02b424d80d1177a3aac10e8ecf1036045425f816881a300641af802e815b156403c402f81a202b485e80190232005457a83b3139a11fc017908b02a232446a08257064e178a068c0ad217a006408c801515ea00bc64883210bc604bc41b8392815b00641d988850032034408c8015178a02b406a83b302f62bd401786270bc62d0c7f38a5c824722044b9897112f2234441541198032046429d8830823300641d989cd0da617242e687dd217a0ccc3a38af502a21ea46a0401d88ba007206ac99f12ca25b44d08991132a12544a6855509920b2a062c32313950306149845b1d6d00767d18283069100660c081190032048c00a847f056a03044d4825f003a2f1406280d514b228d44838a4f14aa161c0c2900d21d903562a9826b01aa0d04128871315b61b2c43740d587ca154c5418a7b14fa092c2c380d5205218ec39584ed0e6d09461a0855504a21c4c36087170cf62b34462891c84d729d44938b0f15521b5c585425f802a26844cf896512da23b44c089950aaa0d040c2881e84bb0fd45a14257802a00aa0c0c01907620e5c09140c5818a2a02097c12f1501048e00c8bc5217a048c08c83b100560604124c22d14b9060657a802f1922178c0bd81771a3d05ee661834e82ef092c1fa412fa17a2cf459f8b3b14ae15843b2826e8247005408cc019076217348088123025e00641d886d3023205dc0bd90bd018203144d48305030208b63138a4883030d043b783e521c615441fa40c181822ada0bbc12302f61512091c17b030205dc00c83b10da6046439d812282f704bc00c85cd076218743698119097e017c202827710060dc42a4817b0661060609790bd097e06ca091c12f003217341d8861d0da604642db84bf00be1014091880306e21524267817b865e310473c4177825e164400c85cd0762187436981191c7e1ccc25f805f080a25242a48d770a0e05da097c0190472330208cc0190b9a2352062cb31133624dc59d8a570dae2b52037c4ef06c9013e2e487fe803b005452d8adf02f624f200cc04f0032007405a806f105e005406285c1096e04ba062c4bf09c609dc57a805f036613fa05ac531057901be037804f217a0ccc00e852f0032431c84f8399026604bc14284f900b2014c12e826b096e03140cd406f809e42f4199801d003214b461088c70e8604ec28c80db1c62377402f86f1090a138412f8611069a095a00ec04f003200741a686cf0fa63c8c05a85c700dd02d600c801d069a013c3e98f2300b2308c3678cc3213e18d419990bd016a146425b818121a6176c308819b023213a42e241198b5e42f430f86ff054502d602790bd0666006400e834d0d9e330c02c909f00be3eb421386110886005436984090e3613fa00ec04f00320074142825d023212ec027801d00320a1412e8119099a045486985a501690466199811904d6142c062c22d07fe0312097c4cd08163eb4348401d803a12ec0278019003a12dc0d98115066604bc00a8af502a21ebc3ce83251a8104be00c812f003a) (q (ReplayFast.packedGroup 6 0x347412b8d150206343407e8b9500c203dc6038101199a12840f18ea71c463b3468f42579b32345c24f81031a1a0bec07e8b9500c203dc60380390116040466680e301920b7c7538e2304da25ac347825706210b7e0808ccd04df078c68e425d999a2e54188816304af37c462842378ffa371a0f3c69b19a506e63138b2e836704a42ef8762816f02dc2fd4129802a2b7c52d83bb1509030682886b31b9a1b1c77280c11de1049e0f381271276003451682ef001a28b44ef82df15b6003451689df024e24ec12b834b0d721aec355868302522c3c56d862709762d0a094c0a1028a0f2c0dc4127801a28b40938a83075e14ec56d862716863e1459d812913be08bc12b8241046e06cc680423795b6189c25f8b42824f049c0f3cadb025208da093cadb046e267c0068a2d04ae049c59d84011c561ae435589df15b60ac481e8b4105261942093c9df001a28b419f825715b609744cf82b11e262d0435981270d8e0a4c6c08a5882532cac0068a2d14b20cf42e98129075a3c8c59082570e6a238a094c12915b62a0c1dd8a588253174c5de8129164214dc78081e7101228b20f3ca831276095c0f386b305de38ba0f3c6c71c5a05fc0c28c21166504a625f8b01177a24ec0068a2d04de2a0c1d685d304ae40440f38b33161e13241ef812914b109be08e84d504ae414435d8703165609bc80d425784ae267a177c11711c50b7e112899e85af03ac6fa42cd9ad610a464942cb920e047452842c59c660d641ae42c38a3e1c8208cc84f1c4e1fc2089d0bf022626641f889ac8227266c4cc89dc8017175c51582ab05da0464005811285171634191824b051623e2158c31f05610ad62ab805e85670c8c158c2250eed0a9673485cf1f6a11c425586208547019c04884970ca90a6611182ef13fa08944e1401b80360842042c53b05320ebc78e8084853308641588f531d9e17c42e3860484eb09d4218843f17050a1613b8a5314b2293420a89650b260ec45258d5c8507032c06483c284fb10e42d542798cc61b74279849d0f160ca213acce708722e02138c0df1ca108f611e842682d305a467e40d39a2e127468e402d81a600b42158021012e217442488390b3e182c431425f86ea097a10fc21f1a9909be58084fb164109ae2db90da843f3e9c1c0821e84d31d0c293425f9336289c1be8ad4842f085c3b942438486224212bcadb070e238a12ac8ed0b0e24ea128ce850ca1093649e811d1645091608e899084871b34454417b848605ec4a54243845208bc4ac423d9a8e179a095c12b07f641da11cc585046108de3138b42846b13ec8134231898e13ec51142278846306424942238aae1c6210fc38912ad04960928fe4842312ec10884b70295084602e82c1043e08446b3421f866600542e5805d0aae12dc75a8e49175e2df46a082411a02188c312827912fd08462ab8680833712cc648418180663fba02ec00d11a600340c085950b0601743128ad880bb06042cd805d0aae12e402f41818336084419e818100ba00542e5821f0c46189429c8f0120de08bc1448ad8843f08440c082230e66074c10f8226844706042e84211830218320cdc6c5030312ec02e412d845e1b9202ec557001a189402e859d0b361654111405d91a604b400081810c46330c02e86c512fe3a3c56c405d802a090410e85ed02a6091402c805d1536084419e82891562066c55e42119476066c51e4181802a00044f28623140620bc1208cc912a203544ff8cc30db2069c7c1412d91ee04b447b8001043a240419e8289122d04b61b7838510d901f6381807c800303ec10880010c4a2a82000c00d0c4a03ec108891513fa2aec00a83750002270c368812d0302087c45a400181f6084448a83750576028448a8cb7148227f455d88b5022e04f4000909f17cd04b6557831d025906060c08a64843f045c28286d48423006c3128211043e28e400689f504560cf41448aa28423189410f859d0462087c2ce800d0c46280c10884bf13e508c61158d00843f006c3b0821f0b2a166c07d862504471d3c25f896e843f189410f8343002a03ec311897f0b8e17b44ba822312e63c8c11884810d8508c647482ef128632dc47e421f8c4a00344a842118c4a27e44ff850107ba1bca0ebc0a108ba309a08dc11b06fd05de2ab817683a7189487741d1887e09f20d0c5fb09562afa0cec33d067e25720cdc4fd0259060633b81130ed6007c05c800f0e8211ba0bdc22b135505de1f0805e82d32e3c2198cfe82a308ac0eb414b8c4a43bc28087da82930034525413f897e254a097d0ad034104b608e8f930c2901be360806e825304747b79096824f17b485041238a9a338a08cc3ad05560952089c67700ae07aa07dccc1002903466c58636806f00dc3a940c58b9a138205bd0f30169006622c8018804b237c22e88cc803721f47ea40198d0e017a006c01900363c1c00c800d023208dc00d8231016e009415a852f027e18242938865217a03140999072818b00643ab8609006a14bc29384671ffe00541f68d5b00be2bd427f400d804a00641d587d3001a006400d83ab21961214322400d804a003400c83ab0fa5003600c801b033a009408c80b70756003461183a1077e432c41a85da816f009400d8019075603142e6838b01a208dc05b40d18ed6274a062c01b00320eac1c58019075600943e980c50b8e) (ReplayFast.packedGroup 6 0x135400a80a10266069c7848059000101360268e96814304d409980591b59016e01f821a80a7014c024802909aa34541e78d1b085e021c1408d1c80a7010c001805b00a6301c6c480a118f20434061c47f0f3d028602d80291a36012468a842f09e212dc456405b8006010c12d8c0700a7104402d8c7901a6014a02dc0291a36012468a842f0086021c6128b950cd218f436e832680a700a468d80491a2a10bc04384f11d221b8c38785150b12347a024c0291a36010c0438d991a2e3b6460380491a32365c5ca82f1057d01266cc8d170052346c6cb8b95086e00a46cb8b9507ae120c3f5809900863b646038d991a2e016c68d80870cd218f432186630e1e012426a840d1982014c086810f18f232c427885ac80a71c1409c40498052346c04382f10a2100f676c8c06807318f433186ef1a3900a6029803d009200a468a805b09c60f543bc90450a72175411340299a3a012406180030eea2e540148d210942020c68e854d199a078c02480c30006010c3ba8b95007a301c01c80e501160184043807710e2223444188ab0c7a028418f8729117e3434179833680532e54043866b0051030e15d800300861dd45ca803d180e00e402980870a9a1524252844d199a34740b681e319a23c040d68cb10846043c143403d8006010c3ba8b95010e362412d85d9018633d401e854d090e13846668d1d1a320b8416c80eb03c612640488d0d1a120bd416340c38006010c12d853905ce3622029c04900a634540218ed9180e138c02d8d1d0a9a33342a480870afe149409984831962431c68c81ad0a3e21ca029c54d199a34740018775172a03ac68b8087086600fc03b863d04f2427c63c404980861464022c00d0269010e0228d150086301c0e38ccd038232c40ee81a9010e01245ca80eb04dd01260218c0700a6000c74b8043180e014c0018d171d5a011468a83cf0c72346c0338043180e071c66681c11962077404680530352000c05980c305ba3d7467a8d091a3a0124109865b0dbe18b43a6810a8187021c68680ef040a1a2c70d8326808b010c60381c7199a070465881dd039a014c0d48003091a0754022809b9b2e2e52022cd17010e03ac102868b0d1a388c0228cf521720a7c21b8d0d1a361db427040458ef61f5416a8d0d1a12034c0614043808632c40e18167199a031c5ca80e5008a345402d853b0352021c001809b1a36138c22884e11a3a122c0f181d5080a081468b85571f0a159434584c51a3e1624127873f094e157c13e409b8352021c00181bb03aa345c21b86690136190a0eac53b088e12942ae8f85098906ee01c80e508f20294326809b9a3a1a34739404382ce33340638b95007203940228d15013614ec0d4808702fe16c40ea868b0d120ecc71186490cd202942168479066a010c68d4167808a34540d481bb1962059c7388c7882cf021c0f2854d1a3a346c37786650cea375428e851f1b2a3462063c0451b2e3452022c04501ca039c0b38b94808b011468d830518f218e40d48087172a153466680c705c90c160228d1b0352021c0018d1d0e9a2e542a68ccd03c609be10280c786461a2a022c003008a31e413780c71962021c21e86690c861a342d88e71199909be0228c790352000c0dd8ccd0e9a2e5413d8d1c818f1d345ca407f84de0812022c313008a06a4043832f0dc6193419380a51a2e11e423d8d191b3a14740638cb103ca01fa063cfff1b3a12940d480030376070c68e8ccd018e09ec18284c4865f06a40438daf0d1a16b41728cb103763332193c65b1a390c9633480e51d4505065ca808700f619a4308824f1c0a301a008c6dd0cc61064008814084af013412b4321810e0c82191ce2306431a5c68f431d9e7e086a18acda118f10c4e2778d1c86231dd45ca4305889e2e52177d0e70a250b7e3088888857f10dc0a7416b886a347a0aec43709e2053e72f86688053347c3088028810f053c6668087172a0afc0ae8d1b02d639c462842bf829e080e2a68ccc810f3ad400180871a36365c68a820318a2135c68e842d089e347c68b84ed0cb61b8c387860f0a1d080e0a781678d4633320a7c00304062e540b38c79029e1dd46284257800636920b3c203172a095c628816704db346c22b825d8006021a12bc203172a000c3a6420380e207fc0b18c51213e0c42085c10b18f1040e15b8cb081ef14747db40a3836237cc8344003820603dc07e8d0d180e2e5412e800304da1a7a001c0fd172a000c0718d990145038e5ca8d1701b310e468f40a39a2a020e21f8d1e8087110468f40038202333413786430d1a18fc324863d0ce6097407e8b950202333407b8c070206343407180cb000631440d880d91c7a080c0518cf505760f1c6848f510432344c1c78f27031232c2001c2df0c7e192412e82571a4203f45ca80f7180e040c68680e30106000c0218479057e388c5ca8061121e16ec68480d30bdd0afe08180fd0c22097444140438ea2010c15d82bf19ea0c5468440838c7e192407e8b9501ee301c0818d0d1a320c1468b82ef088e184468a847b1d96344402182bb057e155c67a80831a110c1616f8d1b0c7a1b7484382f189da3472177c4c30fb50b7e071810301ee301c0808ccd01fa097413782ef18a20b7c226861111050bbe321868d0362081216fcd1704ba032431e8d1d04f237c463c425d81fa0404064825c84af)))) (q (q (ReplayFast.packedGroup 6 0x301a05ec0391a32347424c802918a2004c0fb8cb103560b0a04dc00305f20bd417d8d131a12348404b8e7480e300f468a802918a234748348099172a01c46038a190052314408380391a321264043842d089e014468b40999b5e190c05d803d0642345201ec03d1b2e2e5468f84391b32345a01ec03d013634740f1802918a2021c01d80eb0c8100f60148c51035206c401e40758052314468d84d7007234640438c79020e2864603805b88f61e0202cc061087a03ac6ef805a809b0424658404981ce03ac603803f94322e5201cc0590132301c03a8ccd005231440d8804d1a2a011c0248087007211e401f8b951f320c9204cc48700ea33340248801007101d62a6804880b320040244051865213cc33686e71d210136024810b018d01260148051180e0124025804d00b23454244844b0219016603a81a9009a0f642548059196234740f4802918a204240288c071a36021c73d865d0ce6062c28e848708dd01d60288c070092012c0018074809b014460380490096000c0268075890e02c2026cd1d1a36345c27680d30052314402c8cb10212014460380870352010c68a84890e42147468f870d0abe235a024cd1d00b232c40288c071a36116c5ca804d01da34342438075015a345c21b80990352012204cc4ed005231440438ed90002345426b82ef0cb501660288c0708b6000c25184871a3a01640d48c31016232dc5ca804d003e03b407584711a1a33342e68ea880b303940288c071a3a121c68d80590f6207c46188ed9199a2e5413d8d1480b303940148f150006014460384871a36314443580591db2404c68a800109ae24ba02cc0e500a2301c68e84870946346c04c845b037a065c66681e3017a11c402c8b9501d6013202cc5af05e6012c078803505760a9c10781531a120a8446c8058817b00a46288087079a0f5c1ec8d151a2e135c21784ed017903960288c071a3a121c2518d1b005231440438fb91b3a11bc68a8d17079a135c217828080a3116c02880e51a39014602880a7889e0972028cd171a3600a4628808700a2345426b810318f2347432d86df0cbe029c7958cb08207345c0148c511a3a05546d8865a81cb2e54072804c80eb346c0148c51090e1e3c6ce8f150846111c2278d151a3e18bc5ca84d701da34340568cf50f12156c4c6404d809a3462029c02918a207cc0fb81031999013668d802918a22e54043804d096e120c8628d15087a135c460404d9a3600a46288b950076021c02680750c7a1b74331871f02aa31e40298d150cb6345c0b98d9c80a7128c68d8b9500520f5c6ca8f15021e365428e80990052314401d80870006019468f84471a2e034c276841f0a8634840f78e751a2501362518b950052000c09c8d951e2a04cc0328611049e111c0568d17180e014c0268cb08273346c0148c510076021c68a8795087a135c03b863d0c861b74387865b0a2e345c7ff83d9084e12fc68f862f0b46236a099c3d7021f12fc7f48186821b0f5c1038d9c8217112421140c7890600e410140c38abe347a059cdaf01470ca468e407f8a9a346a038c1df005231440738087014500fe24380c3180e192c32686490116039c333868d00e232c440e803e80e3021c2d8403f9a2e019c0148c51010e000c68e80d303c600fc3298dcf05e631e40fb886a8073345c2518003018e00e45ca8457098a34740298c07009602cc5de8c308073031c68b802918a2021c03880eb021618f4321868d00fe06a40d88c071db23e6468e8279007101fe043807e821703ac0148c510076345c04380d900ed031e68b81ff005231440438cb1021206ac0ee80c7172a00ec075810b0d161a24711867500ee062c0508f98821707fc68b80c7172a03ac0148c51196207740d580870409031e6588029000634742a4804d180e012c03480b0818700a46288479090e2ea46034059810e0c3c18d8d0d00b2344a028c3d700a2114c17140a18a3a365202cc0ef1cc1014e251800300a633342a681f1002e0bcc02c81ed18f204440a340599a36022c25180990052000c02c80e501d22e546868013109625a468a83d71b2a1fac2418f1521421ac202cc4ed093a019c32a87231c36147432d8d951a29014e045849d00ce00a462880870006078c07381b11bea0814179868b10d6199c0fb8c7909e6373a026c02918a20104045849d00ce021c08481e9035e012468d854d199a039c2d88cd11bea1a2415d82f30cea062c0c4851d071e0a5473c85e91a1101260148c510212127404384ed0e4214746ca8d150087196c8128e7a807f13cc01ccf2b18f100a60248029007e3c8401c8c79021a012468a80291a36010c6128b95087a016201fc0531a2e129401f8425008600a40248f21003e00e418a403f8006010c25b825b180e190c346803918f200a4043803f199a16c4658803918f204340fb90c9008600a4350403f83e6152c34c4039809234540148d1b0086021c026810f1962028412b8b95007e00e40a040a1809234540148d1b0876347a026c0491a2a00a468d8003009a10b421e90551729013668e804d196200a468d8087000613bc377866d1b5e1c44321851109aa0c4402cc043010e000c3348c071b12030c12d404d809200a4021804d04ca3aec83880a0809b34740148d1b09de014c68b80491a2a010c0438003199a01345ca803f00b60c74321870f0a22) (q (ReplayFast.packedGroup 6 0x5c1d4405988e6149a02bc5cf0ad1014e25d84bf00a6173c6608567054a061c791839b0ca101560c280c080a717b46be405184323b12011c0230005013647f893d126e241c86a88ec8097292c00a8113115e05a44c4404988b63a32023d09f031d00d67348026801f003c119823b21ea11b401a40438496000a020c931082a248a00fc033003e091a01fc5471eca1f0201ecf2b0a5100e601c8623007216dc525803d02f60904680403d932e00e619980370482044c5258cf8805306741a34023a11e0e32008cd4b1a9d000e01f80110006111c68a4003808e346c01f842d005231440118b95007600f466680391a32021c1e884d71a3e074467a80030c7e19a403d8141180e18440e48e6b0159000e0148c51008e346c26b808700462e5401c8d1907a200fc01d842d1a3e074467a803d199a000c36d865f07ce11e423d8c07202606a40de804d1cf500fe020803f1a2a008c0418b94808300440208425003e00a46288023172a00ec01e8ccd010e000c0218669180e014c0e58140808700e468c8043007e34541e8802918a2008c5ca803b0c7e1b6c15a83e8808700440208425003e00fc68a80391a32000c23c847b00b6301a020c4a5002100fe6cc80108047029c008c02918a2021c0118011007e365c68a8eb51a3613ac26b88ce807f345c5ca80d90052314401d80110352008c01c8d191a2e0f4c033803d199a0244043814f210e09fc60386e70cbe06f43238cb100f6319c08480ed0c5a047c6868221039633d402a876c802300f46668003002207cc1064023807a33342a68d1705e2346a008cd1718f241e401180110052314463c81070072346468b83d3092e019c01e8ccd0122010c843803f0cca1bac324845f08c214742d78d1d0a3e32c402481a9037a301c02080a501d202a43168d0d0576083c14b8f7f1a11012601e8ccd03e210b404081a2807f345c63c802918a2041c01f404380523144083808701661b8a011cc791a2e00e468c802918a2021c5ca803b0086038c0119086808741ec63c40118052314463c81070072346468b8497010e11e40218d1508f6301c0088f9900a23472011c6e30dce36bc32380231b9d00460148c51020e00e468c8497007a3334043804b186203cc6d481a91962346c0f2842f09e239ec008865c808731e468b8043180e34740f6803d199a01245ca8da31a3613c40148c51007234640438dcf0cda1b9c0b59086809300e468c8087008e057468d4047807a080a021cc790072346468b8497007a33340148c51010e3b640de8cb103ca010c6868d97172a00ec076807f086e13c403b80110c79010e76c80570eda072a01fc087014500f668e81e3007234640148c51010e00f468a80470086016401f842d08ae11345ca8d1701d601dc71182a2807f00f468a8d1d03c600e468c802918a2021c01f8075180d00fe02c803d007e345c0248c691f3100fe01f803900060182024c0430052314401e8d15008e34740f180391a32021c02482a31c36388c03b9087012a2e52030c427003e00c4252805300b6123c30e81c5050e3c04057405b894a014c0588db91399014e248816d1e3500fe02980391a3200f468a83d11a3a00a46288cb10a3e196433c86ed04e611ec1ef8c07056e00fa029c02918a200f468a80471a3a00e468c808700b632c408481ab0a3e014c090405b80b200f468a8d1d03c600e468c802918a2021c03a8c0700b603ac0778b951a1a012c3b684e105c201c202dc0870052314401c8d191a3a078c01e8d1500ea301c02c805b18f231a4030407588f61df2030c0590a92010c01c8d191a3a12640f18091010e2e5403082d70352149c7cb405b80b21524021802918a200f468a80470072346468e849903c602440438003020e12cc02d8e0b0352301c2798d17084e00c400f8287016211940574071838a18ca02cc0430072346401e8d151a3a12640f180910052314468d8059172a01c4658809700ea07dc08881ff2192153a04bc0391a32024401e8d151a3a12640f1804300b22e540148c5109ae0f44043842d089e0a0468b4071821206ac28f82b900a7198432c40439a3a000c0218053172a01c404a8c471a2d025668e84ed04d901c622784571a2e13b468d405381760bcc0148c51007a345402380391a32347424c8087013201c421680770c7a025468b8ec704f231e404d80531a3e343401080130abd0256216802918a2000c22684a51a36347c0aa802118f2014c0704071807a3454041803d1a2a347403882771a2d01c6043802918a2011c05d80770c7a0bcc01c8d190932000c2088ec704f231e404d8d0d00a6030c2538601016e017a029c0391a3207dc8488052808702ec01e8d1500862e540388083115901c60148c51007a345402380391a32347424c8087085a01dc31e86430dba1c3c7488d17089a3ccc68d40438072346401e8d1507a234740148c51010e010c216844f08ae345c3c38d1a808701c463c802918a2010c08281091d7e32c2021c07118f2026c6868d9f19ea02fc05d803d1a2a34740f180391a3200a462880870006010c68482ff0602084c6898d210c6239d4346809501262fbc102404380e231e404d8d0d05e600f468a8d1d007234640148c51010e025c05e8d21060e344c0fd87551a2e031c0218d1b18d2301c23d8d1f17523b5c2d440c7805231440d481b105a2) (ReplayFast.packedGroup 6 0x3cec1608ec080b7412c02d407584960dac001404386ee010a038c339103101ae28c812480cb161c18f822903cd016e44486251101007e00f897e801743cc005405186d60a2a025c37d056101162fe826a807b1ccc2a240358c1a28c2011c5c70b4d007e31289a280331f6c010805e801f11740c290430fca38bc0f086b90d661aec3a58dcd0d8e1a0c6c185231de206dc30384d109a60a6c14e809f013a16cc2508df88017003c00540138dca1cca003c007213a007a003c00d0292000c00f80070c52006415e852f0026036c0118137097e114422b844d0bf600f4317861f03fa064c02d8c63185a31845b08c5b00d6315a011c0c90a36308432280b903f21fac73480648027007c003862900323de4009802301c2130c07e817302ca184425e4023803e006400382bd0a5e17e400a8527007a1fac54d851b08ae059416f401f8c4230847948149001a14bc29387430b2e008c09380150306007c1488038803f05243108c211e5207e429785270e86001c3148019057a3de48508077002a146c09384b1062e008a00cc007057a14bc8638019003e0a447848035008a14640978c20806b14bc01a801f0a4e16e46c68019000e3c241338f791272004c32785f909620a44863807102621e8401c40358a5e007c1488621001a308479490a1030600e200fc019000e0af4297801f184219c401a862103f20e7409d4035800e007c29784af0a4e12143f58c21096e09a400682bd003218e48638ec300ea036c18c813b08ca146c09880510f42012a00fc0190a5e149c0068d471a09006600382bd0c7214bc783852718421ec400687430946070c338861d00321fac238803500f61c9400f8021098901ee297852709461ec47bc879701ea068200fc00d0c421c941e1830d062e05b400f804a806b04dc7f94019801a14bc14885c915de00e2003c00710a614bc00390c702b6001c006852f218e1a8c7bc89390a4e30843a1854d2182217c1df8621006a32bc05a83a10fd611dc30c86ad0ada0062018c00d208100463128ee8800f001c41780150a5e0034093801103ea01ec0188527004e1d0c1e183170292423c001407b80223de422a403183ea003441780150a5e149c61080270e863cac79482831e720f0c06f820d00f605245de82cd078a2762008c00d000e20bc7bc852f0c4217cc2fa85271842082c013908d00623bfa003c0111ef214bc00386210a4e308479581f1020202d40ca90bd058a0054124405b8d26017443a40078202001a00bc05d0b6d001e0fa8f79002e001c18d84ab078614ac106401783ea004400b852f001a149c6108f2900b6037c106807b00fe060c7d082e9030211c203fc00d0071016e6108f7900b6038200bcf79002e09c4421401781fe14bc310830f0a4e12ac00b40118a5e149c008862118423ca485081f500b601fc07c820d037e221437c847080ff00443108c211e52428400a8f2b0042153400489c080f706f427a40779efa02e202dc0df019a06644614011895600440808017802e3082008c52f0196036c008840f0419004625580cb184217e43a1800d06320c6c06d8021195e177422d807708e23dc4008807b074100460bf8015024e003401081490ad6005410e805b002215542d987630e921adc3138a051c5629b203dcdd9060501de5df888480eb3c2425d85fa80e3146c15e4069865a28d2033c0b51de5018659480d71325014e510889c80a314a405c8b771ff900967ac8fbd0de5008601280210a5e149a012c5cf1f6a12ec0298d048043019c006814900a212fc25d802100a6173c23980610a7635c47c283b50a9e03440128d3100d2090a012cf85076a173c012806980e205947958069039e40bc654856e80c3019c00684bb00a601ec012807700c2045c517406180a612ec25f806700f61af403a85cf00c214dc0109017084e153c0068051010201fc5ad82a904e901fe03d84bb00a6019c03b807f0049020602984bb097e019c35e80210a6e153c012800d00a2173c040875f066a10fc21c827502ae325a040c02100a612ec0338077004a052401782011889018602984bb00ce01ec03b8025001a12fc01081350d260204030851b00fe312a030c0610f8a05c47cb8c4d0a3e30ca040c067001a1a4c09a8053097601ec03b802500a200845ad807f840200ba03dc0510b9e12ec029847300f605245d5407b80ea173c25d805308e6019c0068149097e008466f807b119610fc21c8d511832355a03dc16302ae31743af8c8a80ef24f4499845d124d01d602885cf0976014c2398067001a052425f8021175e338c6b1802502ea058c6b38c6300e30cd42b34025804a2392033c0530029018646f8b1b0a122bda02dc0151fea04a470e8a8480b30cf411a40579d7a15a2028c4bf08c6365c80e402d859627b2010c0530b9e12ec2a5847300b2137c01681f500a2115418d80211ae20f0a010c3b900ae384c10e805300420ec46b985ff00b618941318119100d016e3fd87ad102a389c3f04021802a00843ec87b710c621040eb884e80a3173c26f802d00ae130c30282db1c3100b602b861b097e130c32b85cf00a612ec02c8051005a0b6c30283b1002a08dc1318611111225944b6898112b6265408b830a805b014425f84c3005a00341db402d80a608243108015005a216a028c0570c36130c25a80530b9e35c46b98e9500a2))) (q (q (ReplayFast.packedGroup 6 0x940148b3100262b34100801d022e05244ed822f06961aec3418627166e12ec3018b0a8053005c012c05d0c4a2b140108f42803b00344fd8625143d005e010808c80271a544894001802a00740008017001a00240098240803b017425d85b6802717b42e6839705a616fa008ca1920aa3b22005c09301563c340c8806680130044004800d00160084306400b80220024006879b00220024006860d097e00240088013001a002c053805f02f2225c4b08025193620aa009c00d139e163c0394011801a00245028013144e0084008401380120034502800b142a287409380a7004a284425f80108017002400e800d0da6002c0938013144e00c42f686510bca0b3c4d68a05015a256c525806480270084018400b8012003425d860c801300740538007001a0024014802d0042002c17b8041096e004c10e858905da0f6c02687690dfa1e3402ac6230139013630a862306d1004e3d986c506de004a020c4b70c25002e0068007014e00240168021001500b6014800900361cf400480a70052006c312802d148100be1c18978805300a4004801d014e01045008001043a00ba020c0290012029c0068625053200be312802f008228e451e835b14850106312836f067a407c14486bb154601f4054402f94822aec016c9d5116900a6004801d001a00842e480fb043a00a46b8802d0c461ccc1b485890dc900b600480210a1500a60048021014e001c006800b8ba2188c312850b0d8a04741b48f73159500260038009003a00a42e489a9024e029c006804f005e15c43178cc100ae0f6c0b0821d1c820a3c0058149005a1aec38184dd09b20474165847500821074476402f803a00a46608007085a0264004801d00521724006862f00ae0584720802f0016052400e80290b92273410e80a7001a00b435d8703009a02c453d404d8b9227340938055120e026c476400980520fdc0148539003a0034029851b00fe172466086f500ee0022017c2d31c8100a602684bb009a12fc003801d009a171c2f685bd0e861944130802f1352049c053805f0c56101420a8d291b8a35d42bb86fb120a00a40128a4e809b092405380b5005f001c4d4812700c2294a014ca5700b22ca200ec015003a001c4d480a7001a00a48758045002a049c05980070b02016c19e890521c6382435983e5045e1dc4026802f1621013600a800d0582013202dc015045900a60538007002a26a400e802900b6049c059800d00d2017c03783e30b0a438c19e903b0462294a037ca571652097c19e809680d312dc014405b801a12ec01a4029802a049c00e80a7001a00a450e8a27006a3fd411c84bf142100a600a8007024e007405989a9014e003402d8029168a2cfc52e8b2f166e0da458984f7067a117487b808b01121d6c290857300dd00a600a801d00d2295c014822b12c901a65de8015000e049c00e80b31352029c00689050d6601365259097126e0954026405b802a049c00e80b3000e26a40068113149600a448286b311e100a600a80a714a6292408d8052803b0074006802100d200d200ec00d00b6007404890eb110a001c4d48127001a00a452a89b3051e098c1d682cb1492292c1e48a348053155419e89050eb61acc39c8349096e00a44ec825313a100a613183ad1496023c01440918042003481d8ff513c202444d0401d803a2cb4053903b001a3fd405ad04b00a5007600389a9024e003405a89ed143e285400e895a816b1554003822d067a1d6c3ac87390e960d242098fa2805f155419e802e80b70034875805b045900be3ac86270e9600bc7d1405b90f6049c028805b014f029c0109061014e008483140a7800e003405381271352286c5288b1f01ae2642059c5510aaa2cf2058ccdd00a502be0a48d66815b27b4125895a81532af43128126814f1894041cab720c225cc51d8ab70292020c2e98021155e2ac402e879902a227da041c021156e003437b89f6801f020c007407b998601ea04fc3c9022e014a04cc099013e2cdc052c02100e5028e31280211589027e04f800d014e028c052862514c50296006821f067e18945628ac7051208ac4bb409f813e029c02f84b90139027e04f80a5014f008404e40a5813a005400685c7048235c400040a38c4a27ea04fc01501aa02763128aca8137092c10b80028133188c3138acc812f1cd4029409180d2049c2c6836b00ea165c130909d0f72060c6a781b31ad901a6093801f14ba01d42cb909d0c4100b6478802d00d1023e122895a8117022c046cf451599022e3c6847d0e01021e0a4857c80a722f431388e70976001c466800d00a6229419e862711ce008447088df11ba049c2658345097e232a041c0870c4a020a005c00b1425020e04380830c462082041c099010e023404880970f56008440b800d0fbe1fd4108880b01161f3c2ac880f010604fc486408b8116023c1648e6d1e5d026604387f506f21efa04bc0870352008402e8816812b008400f4087812a20a404387b5011a022c04b871d0d0a06d410087a2810f14ec04c86a50d8e1d140438805075e026c43380211e3a215477588608137189c414409981321f5c414808b011e3bdc433802110aa3e743e4409990522ef43138866812f02340488903108d021e6768086812b001c4264087801a1fba041c007102502062e68eb080ff228c2a7407b84c2333c1754077826a) (ReplayFast.packedGroup 6 0x66313803100e6014431380468007001c011803d00360024001800d00920eb40038027002600b479184cb08ba175c00085530052189c023833d003201ca014c03f12560192001c00d0006001c014862700d500a600680490006008401d4023803a00242e68056803b001c01e40198aaa3c7c7d14017800e00e200ac007004d004e03b80148023000c2e5802e8017189c02140038582002400680490056052429d8003078200041d7814d001613942a68053026e004c07e801080270594038811502ee008c030400b802e007400c4003895a18848668293005600040018553001a012400385dd0b6a1d24005817f002600a401983090c4e132c033403380c2255402e4029808e016c87b801480170ebc1d14003800e00ac15d83af0352006c2e680290556002c85e807b0292193c0018d33183a0bf410a832b1b6e2eba015c3af0519008e02e802d09963a7c35990df00e5005e00b83f9097e42f200bc073002e008c03f8095000100660a48d97175e00ac6b380191b323572015c1491b2e2ebc09184e300a6058c631401d80c6014c0a4801d1ce2324428c8e3b1ace114c0af8bae803b014c0a48063096e02047958df10056033c06e8d69197e147c6b1806d00660072040c16f0c72056200cc437003101fe2c9801880fb105400c40798a3a0692009c1990025017e0a481d880b305241594057875a3c8a024c007006a0106313804c8043045c0294007800e12ec024805b00420004020801b0aa6004c004805d00c214dc02c404189760084000807900e61544500800d0092001c009805f00ba035402d805700c2132c020833d129e06141dd8f9080f3012400380130042000400684bb00be017484a84cb00c208bc03990df00a61acc60a4049800e004c0108001009217742f680730036117476887490e5e1bcc05240498092171c03c40498042000403e801b097e006403980490b7901f62d78079800e004c00d845d097e01cc01080011d1a006202cc4cb001a017c4a790650d9642542ac8d7300ae1b84020402780b2189c02d40018002009a03bc0010371014e000805280e70004093406f80020a1201bc001006d01ae000818c80d30004412406780022cba032c00115c101860008a4e80bf000450a405d80022c2202dc001155101660008b1280af00044934055800224fa026c0011409011e0008a48808b00044f140438002272a020c00114e900fe0008a5c8077000448e403180022602017c001055a3bd4013401b8002006c56f40238b0a006200dc001001a3fd47b1801b127a296c0118b23049a425c35d8703000e004c7f58f470002008401383e50061008e000800d1fea296c7b18023000e14dc0098b2d0996189c5a280211ae6009c4f090650166049a011c001001a3fd4542801b127a001c04f80128037000456f800100360004011802f006312ec588402f8002008c0178a85001a3fd40a4803113c2009c1178e2b0d721cc425f81270de60062018c001177a4132017c53b005e35cc011402f805e00040038013165a132c4f08adf001a3fd401381270166419452d402f8002006c56f40238002413200dc0211e8d0006004801b097e00240068001005e00e2000c02300010096130859721990006012800110d20022017c869003500ae6108012804f014c0068a27004e24dc56a8a57165204f412c85030032189c25f8b3e804f1f0c006800700622a04017904f004e2ca4015853b075e014c3b28a57008e0d9a018c031008a2cfc52b8b2915aa0eec4ee8053001a289c01f8547167a1b04364825080632ef43e1402f95aa189c59f85c71ae100a600581ea802b2b0c4588015005e2aea00ac025029208440188a9d002a020c447882a802b0054014402f81f625d451e80a91986010a014c029001a27e2014cac3005205240178ac1177a20ec05489bf14c2160c096402f8c462b0a00ac015007600bc4fc403b805214fc1d98f1d21dd00be286801910d200bc4ba40318b2a12fc560402f957608ac0a480a915860a2419e8a3c805b001c0094029800200840e940258012006e01481430062006c00a802d005e00940a480190b4200ec31784e3015d00ee29b84d51536139c5d78c63007642b476c854d029a338c0ed87e9033500c6012814a805f00bc00d8015005a00a4006803107e6100c11f801b0052172410c80070cfd00c600d862f002900be0408014805b203400d402981f6006a012c02100371894004802500ba005400d889b0766031403c401b8032009402e859b002a28040a4875d003618543b4872d0d6a00b41f08028805b28e44fa8f2f137500a61118562804b1894520800d13fa0cf400c8025138600bc55d40258002008e5008014802f162c00c40138026067c00b40138026009400b80090a7e005478e83af0bda156404c842d0292008c014865104c2021400185790c4a004c01280090ab240b2014c0250146005a012c055002d0076095806a802f005c0098bbd0119005e0068a1f004a29f400b8b3113b608bc00e8b0b01320f8401482af0b0a049a014c00d1a99009600980171662026459380530a0620ec046401d803a29f4046800d0292004c16089db143e02640108b31045e38ac35c87311e4a049a00ec01308423bd459840138026009402940138132052400980090a6e007408b8025159a08040148b270a0602346b9817c8053)) (q (ReplayFast.packedGroup 4 0x600180150582001c009800b0002003400180490012001c25b8005029209dc03980110c4e001c02a800d001e00b2008c33f0aa200ec01684cb030a396c66285dd0ece01e2005c007007a00260a480030022002425b853d000e00340398005047a002c03e8d5c802f20340044011802235c2005c0070025000e003800b00ce005c022802d001a00d4001806506d2014c00c801b003a0a4c01f85470d821ad479789350002087417690a11d6e17dc07b401d8016001c0328003007e1ef42a3401980ca012c00f4017800e002c00b8a0100360a3c000855300ca00b42658003001a00d419f80530f4e00fa00bc00b000e00341b48065005a000c01a8055001f01ac1e4400b8016005c001801b001e00040068627009a0064018400f800e009c147802d001a000c00d8a4b0092189c034803b0042003a00cc59900bd002e00b800b0036000c00c8059004500660068040802f003402480170032000c19f8009003a008e3138030803b01cc0438001009e21a403a806e803317347918008802f000c1c780150b9200b4660862f01421f8a00ac00d002d000e001801d002a008c0a48007001a00640228035003e08940128055028a1aa435b806b0695009600c8073000e007c0068035007e009403a4019801a189c02686270032010a011c007006d) (ReplayFast.packedGroup 0 0x6005c0038003096e01cc000807d0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24028 : (runProg 6 (evenMask 217) (s24028,get4 s24028 0) p24028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h96 h104 h111 h112 h116 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u92 := (R (R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96) u124 124)
  have good : Claims4 f s24028 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4408,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,(R Z5348 u96 96),Z770,Z770⟩,⟨Z1756,Z6940,Z1756,Z1756⟩,(R u104 Z2914 104)⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4755 u76 76) u84 84) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z986,(R Z5575 u124 124),Z986,Z986⟩,⟨(R (R Z1949 u46 46) u54 54),Z7232,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3455⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4953 u91 91) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1145 7),(R (R Z5700 u115 115) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R (R Z7529 u92 92) u116 116),Z2250,Z2250⟩,Z3712⟩,⟨⟨Z602,(R (R (R Z5125 u84 84) u96 96) u124 124),Z602,Z602⟩,⟨Z1407,Z6785,Z1407,Z1407⟩,Z2667,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4459 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z866,(R Z5403 u115 115),Z866,Z866⟩,⟨Z1791,Z7002,Z1791,Z1791⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z267,(R (R Z4801 u76 76) u91 91),Z267,Z267⟩,⟨Z1046,(R Z5602 u96 96),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z7282,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3521⟩,⟨⟨Z462,(R Z4993 u107 107),Z462,Z462⟩,⟨Z1194,(R (R Z5781 u115 115) u124 124),Z1194,Z1194⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7596 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3752⟩,⟨⟨Z646,(R (R Z5188 u84 84) u124 124),Z646,Z646⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z6829 u92 92),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2683,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4548 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R (R Z5437 u91 91) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1838,Z7069,Z1838,Z1838⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R Z4839 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5622 u96 96) u107 107),Z1082,Z1082⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7370,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3574⟩,⟨⟨Z515,(R (R Z5058 u84 84) u91 91),Z515,Z515⟩,⟨(R u57 Z1248 57),(R (R Z5864 u115 115) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2394 126),(R (R Z7695 u92 92) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3799⟩,⟨⟨Z683,(R Z5239 u96 96),Z683,Z683⟩,⟨(R u127 Z1595 127),(R Z6878 u111 111),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2769 u125 125),(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5512 u96 96) u107 107),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1894,(R (R Z7134 u92 92) u111 111),Z1894,Z1894⟩,Z3415⟩,⟨⟨(R u71 Z333 71),(R (R Z4892 u76 76) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,(R (R Z5650 u96 96) u124 124),Z1116,Z1116⟩,⟨Z2173,(R Z7449 u92 92),Z2173,Z2173⟩,Z3645⟩,⟨⟨Z556,(R (R Z5096 u84 84) u91 91),Z556,Z556⟩,⟨(R Z1363 u59 59),(R Z6738 u92 92),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7755 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3840⟩,⟨⟨(R u7 Z713 7),(R Z5308 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z6898 u111 111),Z1724,Z1724⟩,Z2837,(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4422 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z788 112),Z5353,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1761,Z6962,Z1761,Z1761⟩,(R u57 Z2946 57)⟩,⟨⟨Z194,(R (R (R Z4766 u76 76) u84 84) u124 124),Z194,Z194⟩,⟨Z990,(R Z5587 u96 96),Z990,Z990⟩,⟨Z1957,(R Z7250 u92 92),Z1957,Z1957⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R Z4977 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5723 u107 107) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,(R Z7568 u92 92),Z2257,Z2257⟩,Z3719⟩,⟨⟨Z620,(R (R Z5136 u84 84) u124 124),Z620,Z620⟩,⟨Z1412,Z6793,Z1412,Z1412⟩,Z2671,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4463 u96 96) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z5408 u115 115),Z877,Z877⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7032 u116 116),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3317⟩,⟨⟨Z272,(R (R Z4824 u76 76) u124 124),Z272,Z272⟩,⟨Z1056,(R (R Z5606 u96 96) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z7297 u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3530⟩,⟨⟨Z483,Z5015,Z483,Z483⟩,⟨Z1203,(R (R Z5805 u107 107) u124 124),Z1203,Z1203⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7605,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3763⟩,⟨⟨Z652,Z5204,Z652,Z652⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6841 u92 92),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2689,Z4060⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4616 u107 107) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R (R (R Z5441 u91 91) u96 96) u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1846,Z7076,Z1846,Z1846⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z4846 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5628 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z7404,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3591⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5068 u84 84) u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6715,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7728 u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3805⟩,⟨⟨Z692,(R Z5244 u96 96),Z692,Z692⟩,⟨(R u64 Z1616 64),Z6885,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u126 Z2803 126),(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4724 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z5517 u96 96),Z974,Z974⟩,⟨Z1909,(R (R Z7170 u111 111) u116 116),Z1909,Z1909⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z4908 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R Z5670 u124 124),Z1123,Z1123⟩,⟨(R (R Z2187 u105 105) u122 122),Z7464,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3656⟩,⟨⟨Z560,(R Z5109 u84 84),Z560,Z560⟩,⟨Z1395,(R Z6746 u116 116),Z1395,Z1395⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z7766 u92 92) u111 111) u116 116),(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5321 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z6911,Z1735,Z1735⟩,(R Z2850 u63 63),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4436 u96 96) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5361 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,(R u64 Z3089 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4782 u76 76) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z996,(R Z5592 u96 96),Z996,Z996⟩,⟨(R u104 Z1966 104),(R (R Z7255 u92 92) u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R Z4982 u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5748 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u48 48),(R Z7586 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3732⟩,⟨⟨Z628,(R (R Z5155 u84 84) u124 124),Z628,Z628⟩,⟨Z1461,(R Z6804 u116 116),Z1461,Z1461⟩,Z2675,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4484,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5415 u124 124),Z895,Z895⟩,⟨Z1821,Z7049,Z1821,Z1821⟩,Z3323⟩,⟨⟨Z295,(R (R (R Z4829 u76 76) u96 96) u107 107),Z295,Z295⟩,⟨Z1070,(R (R Z5612 u96 96) u115 115),Z1070,Z1070⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z7322 u92 92),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3550⟩,⟨⟨(R Z487 u76 76),(R (R Z5027 u107 107) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5826 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u126 Z2380 126),(R Z7646 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3780⟩,⟨⟨Z663,(R (R Z5213 u91 91) u107 107),Z663,Z663⟩,⟨(R u126 Z1544 126),Z6849,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2735,Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4676 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5471 u91 91) u124 124),Z940,Z940⟩,⟨(R u104 Z1855 104),(R Z7097 u92 92),(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R Z4862 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5639 u96 96),Z1105,Z1105⟩,⟨(R u57 Z2100 57),(R Z7421 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3596⟩,⟨⟨Z548,(R (R Z5075 u84 84) u96 96),Z548,Z548⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z6719,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u57 Z2509 57),(R Z7742 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z700,(R Z5256 u124 124),Z700,Z700⟩,⟨(R u1 Z1666 1),Z6889,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2812 126),(R Z4204 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4739 u76 76),Z141,Z141⟩,⟨Z978,(R Z5530 u124 124),Z978,Z978⟩,⟨Z1920,Z7195,Z1920,Z1920⟩,Z3437⟩,⟨⟨(R u71 Z361 71),Z4927,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,(R Z5677 u107 107),Z1127,Z1127⟩,⟨Z2198,(R Z7484 u116 116),Z2198,Z2198⟩,Z3672⟩,⟨⟨Z564,(R (R Z5116 u84 84) u96 96),Z564,Z564⟩,⟨Z1399,Z6756,Z1399,Z1399⟩,⟨Z2619,Z7799,Z2619,Z2619⟩,Z3863⟩,⟨⟨(R u71 Z733 71),(R Z5331 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6920,Z1743,Z1743⟩,Z2855,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4448 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z5376,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z6994 u92 92),Z1787,Z1787⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4790 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z5596 u96 96) u124 124),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z7268,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3506⟩,⟨⟨Z453,(R Z4987 u96 96),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5759 u107 107) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2279 112),(R Z7591 u92 92),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3738⟩,⟨⟨Z635,(R Z5180 u84 84),Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6816 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2679,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4508 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z5432 u91 91) u96 96),Z908,Z908⟩,⟨Z1828,(R Z7058 u92 92),Z1828,Z1828⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R (R Z4834 u76 76) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R (R Z5617 u96 96) u107 107),Z1075,Z1075⟩,⟨(R u104 Z2068 104),Z7337,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3568⟩,⟨⟨Z491,(R Z5047 u115 115),Z491,Z491⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5854 u115 115),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7671 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3786⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5235 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,(R Z6861 u116 116),Z1553,Z1553⟩,Z2748,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4700 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5501 u91 91) u115 115) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1868 u116 116),(R Z7129 u92 92),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3388⟩,⟨⟨(R u71 Z329 71),(R (R Z4872 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,(R (R Z5644 u96 96) u115 115),Z1110,Z1110⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7442 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3620⟩,⟨⟨Z552,(R Z5085 u84 84),Z552,Z552⟩,⟨Z1346,Z6732,Z1346,Z1346⟩,⟨Z2563,(R Z7750 u92 92),Z2563,Z2563⟩,Z3833⟩,⟨⟨Z704,(R (R Z5283 u107 107) u124 124),Z704,Z704⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2818 126),(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z4751 u76 76) u84 84),Z164,Z164⟩,⟨Z982,(R Z5549 u124 124),Z982,Z982⟩,⟨Z1924,(R Z7217 u92 92),Z1924,Z1924⟩,Z3449⟩,⟨⟨(R u71 Z365 71),Z4942,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5693 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z7512 u92 92),Z2242,Z2242⟩,Z3679⟩,⟨⟨Z570,(R (R Z5121 u84 84) u96 96),Z570,Z570⟩,⟨Z1403,Z6772,Z1403,Z1403⟩,⟨Z2632,(R (R Z7815 u111 111) u116 116),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u71 Z745 71),(R (R Z5343 u96 96) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,Z6933,Z1752,Z1752⟩,(R u127 Z2866 127),(R (R Z4364 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4414 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R Z5349 u96 96),Z779,Z779⟩,⟨Z1758,(R Z6949 u92 92),Z1758,Z1758⟩,(R u104 Z2920 104)⟩,⟨⟨(R Z190 u84 84),(R (R Z4756 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z987,(R (R Z5579 u115 115) u124 124),Z987,Z987⟩,⟨(R u104 Z1951 104),(R Z7238 u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3456⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4956 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1146 7),(R Z5703 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R Z7530 u92 92),Z2251,Z2251⟩,Z3713⟩,⟨⟨Z605,(R Z5132 u84 84),Z605,Z605⟩,⟨Z1409,Z6786,Z1409,Z1409⟩,Z2668,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4460 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z5404,Z869,Z869⟩,⟨(R Z1813 u107 107),Z7009,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z268,(R (R (R Z4804 u76 76) u91 91) u107 107),Z268,Z268⟩,⟨Z1049,(R (R Z5603 u96 96) u115 115),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7288 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3524⟩,⟨⟨Z472,(R Z5000 u124 124),Z472,Z472⟩,⟨Z1195,(R Z5784 u124 124),Z1195,Z1195⟩,⟨(R (R Z2319 u46 46) u61 61),Z7598,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3754⟩,⟨⟨Z647,(R (R Z5190 u84 84) u124 124),Z647,Z647⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z6837 u116 116),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2684,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4582 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5438 u91 91) u96 96) u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u40 40),Z7070,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3355⟩,⟨⟨(R u7 Z317 7),(R (R Z4840 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1088,Z1088⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7377,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3575⟩,⟨⟨Z518,(R (R Z5060 u84 84) u96 96),Z518,Z518⟩,⟨Z1288,(R (R Z5866 u115 115) u124 124),Z1288,Z1288⟩,⟨(R Z2423 u48 48),(R Z7696 u92 92),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3800⟩,⟨⟨Z684,(R Z5241 u96 96),Z684,Z684⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6879 u116 116),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R (R Z2770 u113 113) u125 125),(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5513 u96 96),Z971,Z971⟩,⟨Z1903,(R (R Z7135 u92 92) u116 116),Z1903,Z1903⟩,Z3422⟩,⟨⟨Z334,(R (R (R Z4896 u76 76) u115 115) u124 124),Z334,Z334⟩,⟨Z1118,(R Z5661 u124 124),Z1118,Z1118⟩,⟨Z2177,(R (R Z7451 u92 92) u116 116),Z2177,Z2177⟩,Z3647⟩,⟨⟨Z557,(R (R Z5099 u84 84) u91 91),Z557,Z557⟩,⟨(R Z1364 u59 59),Z6739,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7757 u92 92) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3841⟩,⟨⟨(R u7 Z714 7),(R Z5310 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z6899 u116 116),Z1726,Z1726⟩,Z2838,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4427 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z799 112),(R Z5354 u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1762,Z6965,Z1762,Z1762⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4771 u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z992,(R Z5588 u96 96),Z992,Z992⟩,⟨(R u104 Z1962 104),(R Z7251 u92 92),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R Z4979 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5730 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z7569,Z2258,Z2258⟩,Z3725⟩,⟨⟨Z621,(R (R Z5146 u84 84) u124 124),Z621,Z621⟩,⟨Z1413,Z6794,Z1413,Z1413⟩,Z2672,(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4464 u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z5409 u115 115),Z879,Z879⟩,⟨(R (R Z1817 u107 107) u115 115),Z7038,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3318⟩,⟨⟨Z287,(R (R Z4826 u76 76) u96 96),Z287,Z287⟩,⟨Z1058,(R (R Z5608 u96 96) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z7300,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3531⟩,⟨⟨Z484,(R Z5016 u115 115),Z484,Z484⟩,⟨Z1205,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1205,Z1205⟩,⟨(R (R Z2345 u111 111) u125 125),Z7612,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3775⟩,⟨⟨Z653,Z5205,Z653,Z653⟩,⟨(R u126 Z1533 126),(R Z6842 u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2690,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4636,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5451 u91 91),Z926,Z926⟩,⟨Z1848,Z7078,Z1848,Z1848⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R Z4847 u76 76) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5629 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z7412,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3593⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5070 u84 84),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6716,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7734 u92 92),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3806⟩,⟨⟨Z693,(R (R Z5245 u96 96) u124 124),Z693,Z693⟩,⟨(R u64 Z1626 64),Z6886,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u126 Z2806 126),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4735 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,(R Z5518 u96 96),Z975,Z975⟩,⟨Z1911,Z7181,Z1911,Z1911⟩,Z3428⟩,⟨⟨(R u7 Z339 7),(R (R Z4916 u84 84) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,(R Z5672 u107 107),Z1124,Z1124⟩,⟨(R Z2188 u122 122),(R Z7466 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3663⟩,⟨⟨Z561,(R (R Z5110 u84 84) u115 115),Z561,Z561⟩,⟨Z1396,Z6749,Z1396,Z1396⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R Z7767 u92 92) u111 111),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3860⟩,⟨⟨(R u7 Z722 7),(R Z5324 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,(R Z6915 u116 116),Z1736,Z1736⟩,(R Z2851 u63 63),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4439 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5369,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z6982 u92 92),Z1768,Z1768⟩,Z3091⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4784 u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5593 u96 96) u115 115),Z1023,Z1023⟩,⟨Z1975,(R Z7256 u92 92),Z1975,Z1975⟩,Z3501⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4983 u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1169 71),(R Z5750 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2266,(R Z7588 u92 92),Z2266,Z2266⟩,Z3733⟩,⟨⟨Z629,(R (R (R Z5163 u84 84) u107 107) u124 124),Z629,Z629⟩,⟨Z1464,Z6807,Z1464,Z1464⟩,Z2676,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4496 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5418 u91 91) u96 96),Z897,Z897⟩,⟨Z1822,Z7053,Z1822,Z1822⟩,Z3326⟩,⟨⟨Z296,(R (R Z4830 u76 76) u96 96),Z296,Z296⟩,⟨Z1072,(R Z5613 u96 96),Z1072,Z1072⟩,⟨(R u104 Z2062 104),Z7323,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3563⟩,⟨⟨(R Z488 u76 76),(R Z5034 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5830 u115 115) u124 124),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u126 Z2382 126),(R (R Z7650 u92 92) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3782⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5220 u91 91) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z6856,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2740 u54 54) u61 61),Z4092⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4686 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R (R Z5479 u91 91) u107 107) u124 124),Z941,Z941⟩,⟨(R u104 Z1857 104),(R Z7105 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R Z4865 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5640 u96 96),Z1107,Z1107⟩,⟨(R u57 Z2102 57),Z7427,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3609⟩,⟨⟨Z549,(R Z5076 u84 84),Z549,Z549⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z6720,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u57 Z2512 57),(R Z7744 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z701,(R Z5263 u115 115),Z701,Z701⟩,⟨(R u1 Z1672 1),Z6890,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2813 126),Z4224⟩⟩,⟨⟨⟨Z161,(R Z4743 u76 76),Z161,Z161⟩,⟨Z979,Z5532,Z979,Z979⟩,⟨Z1921,Z7196,Z1921,Z1921⟩,Z3441⟩,⟨⟨(R u71 Z362 71),Z4933,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5678 u107 107) u124 124),Z1129,Z1129⟩,⟨Z2207,Z7490,Z2207,Z2207⟩,Z3674⟩,⟨⟨Z565,(R (R Z5117 u84 84) u96 96),Z565,Z565⟩,⟨Z1400,Z6760,Z1400,Z1400⟩,⟨Z2620,(R Z7801 u116 116),Z2620,Z2620⟩,Z3864⟩,⟨⟨(R u71 Z736 71),(R Z5340 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z6922 u92 92),Z1746,Z1746⟩,(R u127 Z2859 127),(R (R Z4318 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4451 u96 96) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5380 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6997 u92 92),Z1788,Z1788⟩,(R u126 Z3209 126)⟩,⟨⟨Z247,(R Z4793 u76 76),Z247,Z247⟩,⟨Z1038,(R Z5598 u96 96),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z7270 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3509⟩,⟨⟨Z456,(R Z4988 u96 96),Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z5766 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7593 u92 92),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3739⟩,⟨⟨Z638,(R (R Z5181 u84 84) u124 124),Z638,Z638⟩,⟨Z1475,Z6818,Z1475,Z1475⟩,Z2680,(R (R Z4030 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R (R Z5433 u91 91) u96 96),Z909,Z909⟩,⟨Z1832,Z7061,Z1832,Z1832⟩,Z3341⟩,⟨⟨(R u7 Z305 7),(R (R Z4835 u76 76) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5619 u96 96) u107 107),Z1076,Z1076⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7355 u92 92),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3569⟩,⟨⟨(R Z492 u76 76),(R (R Z5049 u115 115) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5855 u115 115) u124 124),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7683 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3789⟩,⟨⟨Z679,(R Z5236 u96 96),Z679,Z679⟩,⟨Z1554,Z6865,Z1554,Z1554⟩,Z2761,(R (R Z4137 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4703 u115 115) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5504 u91 91) u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1871,(R Z7130 u92 92),Z1871,Z1871⟩,Z3390⟩,⟨⟨(R u71 Z330 71),(R (R Z4873 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1113,Z1113⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7444 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3633⟩,⟨⟨Z553,(R (R Z5086 u84 84) u124 124),Z553,Z553⟩,⟨Z1347,Z6733,Z1347,Z1347⟩,⟨Z2576,(R (R Z7751 u92 92) u111 111),Z2576,Z2576⟩,Z3835⟩,⟨⟨Z705,(R Z5290 u124 124),Z705,Z705⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,Z2821,(R Z4254 u91 91)⟩⟩,⟨⟨⟨Z165,(R (R Z4752 u76 76) u84 84),Z165,Z165⟩,⟨Z983,(R (R Z5557 u107 107) u124 124),Z983,Z983⟩,⟨Z1931,Z7218,Z1931,Z1931⟩,Z3451⟩,⟨⟨(R u71 Z366 71),Z4946,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5695,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z7520 u116 116),Z2244,Z2244⟩,Z3707⟩,⟨⟨Z571,(R (R (R Z5122 u84 84) u96 96) u115 115),Z571,Z571⟩,⟨Z1404,Z6780,Z1404,Z1404⟩,⟨(R Z2634 u59 59),(R Z7827 u111 111),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R Z5344 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z6934,Z1753,Z1753⟩,(R Z2874 u115 115),(R Z4372 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4415 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),(R (R Z5350 u96 96) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1759,Z6960,Z1759,Z1759⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z988,(R Z5582 u124 124),Z988,Z988⟩,⟨(R u104 Z1953 104),(R Z7248 u92 92),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3458⟩,⟨⟨Z387,(R Z4962 u91 91),Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5705 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R Z7550 u116 116),Z2252,Z2252⟩,Z3715⟩,⟨⟨Z609,(R (R Z5133 u84 84) u115 115),Z609,Z609⟩,⟨Z1410,Z6789,Z1410,Z1410⟩,Z2669,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4461 u96 96) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z5405,Z875,Z875⟩,⟨(R Z1814 u115 115),(R Z7020 u116 116),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z269,(R (R (R Z4811 u76 76) u91 91) u124 124),Z269,Z269⟩,⟨Z1051,(R Z5604 u96 96),Z1051,Z1051⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7294,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3527⟩,⟨⟨Z473,Z5008,Z473,Z473⟩,⟨Z1197,(R Z5786 u124 124),Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),Z7599,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z649,(R Z5195 u96 96),Z649,Z649⟩,⟨(R Z1497 u125 125),(R Z6839 u92 92),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2685,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4614 u107 107) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u84 84),(R (R Z5439 u91 91) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1844 u40 40),(R Z7072 u92 92),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3357⟩,⟨⟨(R u71 Z318 71),(R Z4841 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5626 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2079 104),(R Z7381 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3579⟩,⟨⟨Z519,(R Z5062 u84 84),Z519,Z519⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5869 u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7712,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3801⟩,⟨⟨Z686,(R (R Z5242 u96 96) u115 115),Z686,Z686⟩,⟨Z1611,(R (R Z6881 u111 111) u116 116),Z1611,Z1611⟩,(R (R Z2771 u113 113) u125 125),(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4722 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,(R Z5515 u96 96),Z972,Z972⟩,⟨Z1905,Z7148,Z1905,Z1905⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R (R Z4899 u76 76) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5663 u107 107),Z1119,Z1119⟩,⟨(R (R Z2183 u105 105) u122 122),Z7454,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3649⟩,⟨⟨Z558,(R (R (R Z5100 u84 84) u91 91) u124 124),Z558,Z558⟩,⟨(R Z1365 u59 59),Z6744,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2605,(R (R Z7763 u92 92) u111 111),Z2605,Z2605⟩,Z3854⟩,⟨⟨(R u7 Z716 7),(R (R Z5314 u91 91) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,(R Z2847 u63 63),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4428 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5357,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1763,(R Z6969 u116 116),Z1763,Z1763⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z994,(R (R Z5589 u96 96) u107 107),Z994,Z994⟩,⟨(R u104 Z1963 104),(R Z7253 u92 92),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3472⟩,⟨⟨(R u65 Z415 65),(R Z4980 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5741 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R Z7578 u92 92),Z2262,Z2262⟩,Z3727⟩,⟨⟨Z625,(R Z5151 u84 84),Z625,Z625⟩,⟨Z1414,Z6795,Z1414,Z1414⟩,Z2673,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,(R (R Z5410 u115 115) u124 124),Z881,Z881⟩,⟨Z1818,(R Z7043 u92 92),Z1818,Z1818⟩,Z3319⟩,⟨⟨Z293,(R (R Z4827 u76 76) u96 96),Z293,Z293⟩,⟨Z1060,(R Z5609 u96 96),Z1060,Z1060⟩,⟨(R u71 Z2022 71),Z7301,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3545⟩,⟨⟨Z485,Z5017,Z485,Z485⟩,⟨Z1207,(R (R Z5812 u107 107) u124 124),Z1207,Z1207⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7616 u116 116),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3776⟩,⟨⟨Z654,(R Z5206 u124 124),Z654,Z654⟩,⟨(R u126 Z1535 126),(R Z6844 u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2691,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4643 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5452 u91 91) u124 124),Z935,Z935⟩,⟨(R u104 Z1849 104),(R Z7079 u111 111),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R (R Z4857 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R (R Z5630 u96 96) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z7413 u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3594⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5071 u84 84) u124 124),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1331,Z6717,Z1331,Z1331⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7737 u92 92),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3818⟩,⟨⟨Z695,(R Z5249 u107 107),Z695,Z695⟩,⟨Z1659,Z6887,Z1659,Z1659⟩,(R u126 Z2807 126),Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4736 u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R (R Z5519 u96 96) u124 124),Z976,Z976⟩,⟨Z1914,(R Z7192 u92 92),Z1914,Z1914⟩,Z3430⟩,⟨⟨(R u7 Z340 7),(R (R Z4919 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,(R Z5674 u107 107),Z1125,Z1125⟩,⟨Z2194,Z7468,Z2194,Z2194⟩,Z3670⟩,⟨⟨Z562,(R (R Z5113 u84 84) u124 124),Z562,Z562⟩,⟨Z1397,(R Z6754 u92 92),Z1397,Z1397⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7768 u92 92) u116 116),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3861⟩,⟨⟨(R u7 Z723 7),(R (R Z5325 u91 91) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z6917,Z1740,Z1740⟩,(R u127 Z2853 127),(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4440 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5371 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6985,Z1773,Z1773⟩,(R (R Z3095 u58 58) u59 59)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4786 u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5594 u96 96),Z1025,Z1025⟩,⟨Z1977,(R Z7263 u116 116),Z1977,Z1977⟩,Z3503⟩,⟨⟨Z440,(R Z4985 u96 96),Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5755 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u48 48),(R Z7589 u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3735⟩,⟨⟨Z631,(R (R Z5170 u84 84) u124 124),Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6808 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2677,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z5429 u91 91) u124 124),Z899,Z899⟩,⟨Z1826,Z7055,Z1826,Z1826⟩,Z3327⟩,⟨⟨Z297,(R (R Z4832 u76 76) u96 96),Z297,Z297⟩,⟨Z1073,(R Z5614 u96 96),Z1073,Z1073⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7325,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3564⟩,⟨⟨(R Z489 u76 76),Z5043,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1231 u84 84),(R Z5833 u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2384 126),(R Z7651 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3783⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5222 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z6859,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2741 u54 54) u61 61),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4687 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R (R Z5486 u91 91) u124 124),Z942,Z942⟩,⟨Z1859,(R Z7126 u116 116),Z1859,Z1859⟩,Z3385⟩,⟨⟨(R u71 Z327 71),(R (R Z4866 u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5641 u96 96) u124 124),Z1108,Z1108⟩,⟨Z2136,Z7428,Z2136,Z2136⟩,Z3611⟩,⟨⟨Z550,(R (R Z5079 u84 84) u107 107),Z550,Z550⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z6729 u116 116),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u57 Z2518 57),(R (R Z7746 u92 92) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩,⟨⟨Z702,(R Z5266 u124 124),Z702,Z702⟩,⟨(R u65 Z1689 65),(R Z6891 u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2815 126),Z4240⟩⟩,⟨⟨⟨Z162,(R Z4745 u76 76),Z162,Z162⟩,⟨Z980,(R Z5540 u124 124),Z980,Z980⟩,⟨Z1922,Z7198,Z1922,Z1922⟩,Z3443⟩,⟨⟨(R u71 Z363 71),(R Z4935 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5684,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u59 59),(R Z7491 u92 92),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3675⟩,⟨⟨Z566,(R (R (R Z5118 u84 84) u96 96) u107 107),Z566,Z566⟩,⟨Z1401,(R Z6762 u116 116),Z1401,Z1401⟩,⟨Z2623,Z7802,Z2623,Z2623⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5341 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z6925,Z1749,Z1749⟩,(R u127 Z2860 127),(R (R Z4319 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4452 u96 96) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5388 u107 107) u124 124),Z864,Z864⟩,⟨Z1789,(R (R Z6999 u92 92) u116 116),Z1789,Z1789⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z262,(R (R Z4797 u76 76) u124 124),Z262,Z262⟩,⟨Z1041,(R (R Z5599 u96 96) u107 107),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z7275 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3512⟩,⟨⟨Z459,(R (R Z4989 u96 96) u124 124),Z459,Z459⟩,⟨Z1182,Z5776,Z1182,Z1182⟩,⟨Z2295,(R (R Z7594 u92 92) u111 111),Z2295,Z2295⟩,Z3741⟩,⟨⟨Z641,(R (R Z5184 u84 84) u115 115),Z641,Z641⟩,⟨Z1476,Z6822,Z1476,Z1476⟩,Z2681,(R (R Z4032 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R (R Z5434 u91 91) u96 96) u107 107),Z910,Z910⟩,⟨Z1833,Z7062,Z1833,Z1833⟩,Z3351⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R (R Z5620 u96 96) u107 107) u115 115),Z1077,Z1077⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7358 u92 92),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3570⟩,⟨⟨Z503,(R Z5052 u124 124),Z503,Z503⟩,⟨(R u57 Z1239 57),(R Z5858 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),(R Z7691 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3792⟩,⟨⟨Z680,(R Z5237 u96 96),Z680,Z680⟩,⟨Z1574,(R Z6866 u111 111),Z1574,Z1574⟩,(R (R Z2766 u113 113) u125 125),(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4704 u115 115) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5506 u91 91) u124 124),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1879,(R Z7131 u92 92),Z1879,Z1879⟩,Z3412⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5647 u96 96),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7445 u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3642⟩,⟨⟨Z554,(R (R Z5088 u84 84) u91 91),Z554,Z554⟩,⟨Z1349,Z6735,Z1349,Z1349⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7752 u92 92) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u7 Z707 7),(R Z5301 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,Z6895,Z1714,Z1714⟩,Z2825,(R Z4262 u96 96)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4753 u76 76) u84 84) u91 91),Z166,Z166⟩,⟨Z984,(R Z5564 u124 124),Z984,Z984⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7223,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3452⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4948,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1141 7),(R Z5696 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z7523 u92 92),Z2245,Z2245⟩,Z3708⟩,⟨⟨Z572,(R (R Z5123 u84 84) u96 96),Z572,Z572⟩,⟨Z1405,Z6782,Z1405,Z1405⟩,⟨(R Z2635 u59 59),(R Z7828 u116 116),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3931⟩,⟨⟨(R Z754 u111 111),(R Z5346 u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1754,(R Z6936 u92 92),Z1754,Z1754⟩,Z2878,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4416 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u48 48),Z5352,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1760,(R Z6961 u92 92),Z1760,Z1760⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4765 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z989,(R Z5584 u124 124),Z989,Z989⟩,⟨(R u104 Z1954 104),(R Z7249 u92 92),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R (R Z4964 u91 91) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5715 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z7562 u116 116),Z2256,Z2256⟩,Z3716⟩,⟨⟨Z618,(R Z5135 u84 84),Z618,Z618⟩,⟨Z1411,(R Z6791 u116 116),Z1411,Z1411⟩,Z2670,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4462 u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,(R Z5406 u124 124),Z876,Z876⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7025 u116 116),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z270,(R (R Z4813 u76 76) u96 96),Z270,Z270⟩,⟨Z1053,(R Z5605 u96 96),Z1053,Z1053⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7295,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3528⟩,⟨⟨Z476,(R Z5010 u124 124),Z476,Z476⟩,⟨Z1200,(R (R Z5794 u107 107) u124 124),Z1200,Z1200⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7603 u116 116),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3757⟩,⟨⟨Z650,(R Z5199 u107 107),Z650,Z650⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6840 u92 92),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2686,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4615 u107 107) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R (R Z5440 u91 91) u96 96),Z915,Z915⟩,⟨(R u104 Z1845 104),Z7075,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3359⟩,⟨⟨(R u71 Z319 71),(R Z4845 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5627 u96 96) u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z7393 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3589⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5064 u84 84) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6713,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7716 u116 116),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3803⟩,⟨⟨Z689,(R Z5243 u96 96),Z689,Z689⟩,⟨Z1614,Z6884,Z1614,Z1614⟩,(R u126 Z2800 126),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4723 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5516 u96 96) u115 115),Z973,Z973⟩,⟨Z1908,(R Z7155 u111 111),Z1908,Z1908⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z4901 u76 76) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5666,Z1121,Z1121⟩,⟨(R (R Z2185 u105 105) u122 122),Z7461,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3651⟩,⟨⟨Z559,(R (R Z5102 u84 84) u96 96),Z559,Z559⟩,⟨(R Z1366 u59 59),(R Z6745 u111 111),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R Z7764 u92 92) u116 116),(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,Z3858⟩,⟨⟨(R u7 Z719 7),(R (R Z5318 u91 91) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z6907 u92 92),Z1734,Z1734⟩,Z2848,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4431 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5358 u115 115),Z811,Z811⟩,⟨Z1764,(R Z6972 u92 92),Z1764,Z1764⟩,(R u64 Z3088 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4775 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z995,(R Z5590 u96 96),Z995,Z995⟩,⟨(R u104 Z1965 104),(R (R Z7254 u92 92) u111 111),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R Z4981 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R Z5745 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2263 u48 48),Z7582,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3729⟩,⟨⟨Z626,(R Z5154 u84 84),Z626,Z626⟩,⟨Z1447,(R Z6796 u92 92),Z1447,Z1447⟩,Z2674,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4480 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5413 u124 124),Z882,Z882⟩,⟨Z1820,Z7044,Z1820,Z1820⟩,Z3322⟩,⟨⟨Z294,(R (R Z4828 u76 76) u96 96),Z294,Z294⟩,⟨Z1067,(R Z5611 u96 96),Z1067,Z1067⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7313,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3547⟩,⟨⟨Z486,(R Z5019 u124 124),Z486,Z486⟩,⟨Z1224,(R (R Z5814 u107 107) u124 124),Z1224,Z1224⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7628 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3778⟩,⟨⟨Z657,(R (R Z5209 u91 91) u96 96),Z657,Z657⟩,⟨(R u126 Z1536 126),(R (R Z6846 u92 92) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2719,Z4076⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4644 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R (R Z5462 u91 91) u124 124),Z938,Z938⟩,⟨(R u104 Z1851 104),Z7096,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R (R Z4859 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1104,(R (R Z5638 u96 96) u115 115),Z1104,Z1104⟩,⟨(R u57 Z2099 57),Z7416,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3595⟩,⟨⟨Z547,(R (R Z5073 u84 84) u91 91),Z547,Z547⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z6718,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R Z7739 u92 92) u116 116),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3821⟩,⟨⟨Z699,Z5255,Z699,Z699⟩,⟨(R u1 Z1663 1),Z6888,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2809 126),(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4738 u76 76) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z5522,Z977,Z977⟩,⟨Z1919,Z7194,Z1919,Z1919⟩,Z3433⟩,⟨⟨(R u7 Z342 7),(R Z4924 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1126,(R Z5676 u107 107),Z1126,Z1126⟩,⟨Z2196,(R Z7472 u116 116),Z2196,Z2196⟩,Z3671⟩,⟨⟨Z563,(R (R Z5115 u84 84) u96 96),Z563,Z563⟩,⟨Z1398,Z6755,Z1398,Z1398⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7792 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3862⟩,⟨⟨(R u7 Z725 7),(R Z5327 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z6919,Z1741,Z1741⟩,Z2854,(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4447 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5373 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z6990 u116 116),Z1782,Z1782⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4787 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R Z5595 u96 96),Z1030,Z1030⟩,⟨(R u7 Z1990 7),Z7265,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3505⟩,⟨⟨Z452,(R (R Z4986 u96 96) u115 115),Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5758 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2268 u48 48),(R Z7590 u92 92),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3737⟩,⟨⟨Z632,(R (R Z5178 u84 84) u115 115),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z6809,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2678,(R Z4020 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4506 u124 124),Z35,Z35⟩,⟨Z907,(R (R Z5431 u91 91) u96 96),Z907,Z907⟩,⟨Z1827,Z7056,Z1827,Z1827⟩,Z3337⟩,⟨⟨Z298,(R (R (R Z4833 u76 76) u96 96) u115 115),Z298,Z298⟩,⟨Z1074,(R (R Z5615 u96 96) u124 124),Z1074,Z1074⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7336,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3566⟩,⟨⟨(R Z490 u76 76),(R Z5045 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1232 u96 96),(R Z5835 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7663,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5233 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),(R Z6860 u111 111),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R (R Z2744 u54 54) u61 61),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4688 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5497 u91 91) u124 124),Z943,Z943⟩,⟨(R u104 Z1862 104),(R Z7128 u92 92),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z3386⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1109,(R (R Z5643 u96 96) u115 115),Z1109,Z1109⟩,⟨Z2151,Z7437,Z2151,Z2151⟩,Z3613⟩,⟨⟨Z551,(R Z5080 u84 84),Z551,Z551⟩,⟨(R (R Z1340 u92 92) u122 122),Z6731,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2560,(R Z7748 u92 92),Z2560,Z2560⟩,Z3830⟩,⟨⟨Z703,(R Z5275 u124 124),Z703,Z703⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2816 126),(R Z4247 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z4749 u76 76) u124 124),Z163,Z163⟩,⟨Z981,(R Z5542 u107 107),Z981,Z981⟩,⟨Z1923,(R Z7200 u116 116),Z1923,Z1923⟩,Z3445⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4939 u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1135 7),(R Z5685 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2214 u59 59),(R Z7499 u116 116),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3677⟩,⟨⟨Z569,(R (R Z5119 u84 84) u96 96),Z569,Z569⟩,⟨Z1402,Z6764,Z1402,Z1402⟩,⟨Z2626,(R Z7813 u116 116),Z2626,Z2626⟩,Z3868⟩,⟨⟨(R u71 Z742 71),(R Z5342 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z6926,Z1750,Z1750⟩,(R u127 Z2865 127),(R (R Z4362 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4456 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,(R Z5395 u124 124),Z865,Z865⟩,⟨Z1790,(R Z7000 u92 92),Z1790,Z1790⟩,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z265,(R (R (R Z4800 u76 76) u91 91) u96 96),Z265,Z265⟩,⟨Z1044,(R Z5600 u96 96),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z7276 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517⟩,⟨⟨Z461,Z4992,Z461,Z461⟩,⟨Z1193,(R Z5777 u124 124),Z1193,Z1193⟩,⟨Z2310,(R (R Z7595 u92 92) u116 116),Z2310,Z2310⟩,Z3750⟩,⟨⟨Z644,(R (R (R Z5185 u84 84) u115 115) u124 124),Z644,Z644⟩,⟨Z1487,Z6823,Z1487,Z1487⟩,Z2682,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4546 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R (R Z5435 u91 91) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1834,Z7064,Z1834,Z1834⟩,Z3352⟩,⟨⟨(R u7 Z312 7),(R Z4838 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1079,(R (R Z5621 u96 96) u107 107),Z1079,Z1079⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z7360 u92 92) u116 116),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3572⟩,⟨⟨Z514,(R Z5054 u124 124),Z514,Z514⟩,⟨(R u57 Z1242 57),(R Z5860 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R Z7693 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3795⟩,⟨⟨Z681,(R (R Z5238 u96 96) u107 107),Z681,Z681⟩,⟨(R u127 Z1594 127),(R Z6867 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2767 u113 113) u125 125),(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4714 u124 124),Z88,Z88⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5509 u96 96),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1893,(R Z7133 u92 92),Z1893,Z1893⟩,Z3413⟩,⟨⟨(R u71 Z332 71),(R (R Z4881 u76 76) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,(R (R Z5648 u96 96) u124 124),Z1115,Z1115⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7447 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3644⟩,⟨⟨Z555,(R (R (R Z5089 u84 84) u91 91) u96 96),Z555,Z555⟩,⟨Z1358,Z6737,Z1358,Z1358⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7753 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3839⟩,⟨⟨(R u7 Z710 7),(R (R Z5305 u115 115) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z6897,Z1723,Z1723⟩,Z2826,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4754 u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z985,(R Z5572 u115 115),Z985,Z985⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7225 u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3454⟩,⟨⟨(R u71 Z368 71),(R Z4950 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5699 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,(R Z7524 u92 92),Z2246,Z2246⟩,Z3710⟩,⟨⟨Z599,(R (R Z5124 u84 84) u96 96),Z599,Z599⟩,⟨Z1406,(R Z6783 u92 92),Z1406,Z1406⟩,⟨(R Z2637 u59 59),(R (R Z7830 u111 111) u116 116),(R Z2637 u59 59),(R Z2637 u59 59)⟩,(R Z3976 u76 76)⟩,⟨⟨Z758,(R (R Z5347 u96 96) u115 115),Z758,Z758⟩,⟨Z1755,Z6939,Z1755,Z1755⟩,Z2885,Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24028 ok24028)
